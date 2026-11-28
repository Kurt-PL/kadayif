# runtime/kwide.kr 생성: 128·256비트 정수의 포화·확장 연산과 부동소수점 변환
out=[]
P=out.append
P('// 128·256비트 정수 (§5.3.2)의 포화 연산(§6.5.2), 확장 연산(§6.5.3), 부동소수점')
P('// 변환(§6.9.3, §6.9.4). pipeline이 ui16·si16·ui32·si32를 쓰는 번역 단위에 더한다.')
P('// tools/genwide.py의 출력이다: 손으로 고치지 말고 생성기를 고칠 것.')
P('')
P('fn kw_mul8(a: ui8, b: ui8) -> ui16 { let .{ l, h } = a *@ b; return ((h as ui16) << 64) | (l as ui16); }')
for C,H,HN in [(16,'ui8',8),(32,'ui16',16)]:
    U=f'ui{C}'; S=f'si{C}'; W=8*C; half=W//2
    mulh = 'kw_mul8' if C==16 else 'kw_mul16w'
    # unsigned widening multiply → (lo, hi)
    if C==16:
        part=lambda x,y: f'kw_mul8({x}, {y})'
    else:
        part=lambda x,y: f'kw_mul16w({x}, {y})'
    P(f'''fn kw_wmul_u{C}(a: {U}, b: {U}) -> .{{{U}, {U}}} {{
    let a0 = a as {H};
    let a1 = (a >> {half}) as {H};
    let b0 = b as {H};
    let b1 = (b >> {half}) as {H};
    let mut lo = {part('a0','b0')};
    let mut hi = {part('a1','b1')};
    let m1 = {part('a0','b1')};
    let m2 = {part('a1','b0')};
    let t1 = lo + (m1 << {half});
    hi = hi + (m1 >> {half}) + (if t1 < lo then 1~{U} else 0);
    lo = t1;
    let t2 = lo + (m2 << {half});
    hi = hi + (m2 >> {half}) + (if t2 < lo then 1~{U} else 0);
    lo = t2;
    return .{{ lo, hi }};
}}''')
    if C==16:
        P(f'''fn kw_mul16w(a: ui16, b: ui16) -> ui32 {{
    let .{{ l, h }} = kw_wmul_u16(a, b);
    return ((h as ui32) << 128) | (l as ui32);
}}''')
    P(f'''fn kw_wmul_s{C}(a: {S}, b: {S}) -> .{{{S}, {S}}} {{
    let .{{ lo, hi }} = kw_wmul_u{C}(a as {U}, b as {U});
    let mut h = hi;
    if a < 0 {{ h = h - (b as {U}); }}
    if b < 0 {{ h = h - (a as {U}); }}
    return .{{ lo as {S}, h as {S} }};
}}
fn kw_wadd_u{C}(a: {U}, b: {U}) -> .{{{U}, {U}}} {{
    let lo = a + b;
    return .{{ lo, if lo < a then 1~{U} else 0 }};
}}
fn kw_wadd_s{C}(a: {S}, b: {S}) -> .{{{S}, {S}}} {{
    let lo = (a as {U}) + (b as {U});
    let c = if lo < (a as {U}) then 1~{S} else 0;
    return .{{ lo as {S}, (a >> {W-1}) + (b >> {W-1}) + c }};
}}
fn kw_max_s{C}() -> {S} {{ return ((1~{U} << {W-1}) - 1) as {S}; }}
fn kw_min_s{C}() -> {S} {{ return (1~{U} << {W-1}) as {S}; }}
fn kw_sadd_u{C}(a: {U}, b: {U}) -> {U} {{ let s = a + b; return if s < a then !0~{U} else s; }}
fn kw_ssub_u{C}(a: {U}, b: {U}) -> {U} {{ return if b > a then 0~{U} else a - b; }}
fn kw_smul_u{C}(a: {U}, b: {U}) -> {U} {{
    let .{{ lo, hi }} = kw_wmul_u{C}(a, b);
    return if hi != 0 then !0~{U} else lo;
}}
fn kw_sdiv_u{C}(a: {U}, b: {U}) -> {U} {{ return if b == 0 then 0~{U} else a / b; }}
fn kw_sadd_s{C}(a: {S}, b: {S}) -> {S} {{
    let s = ((a as {U}) + (b as {U})) as {S};
    if (a ^ b) >= 0 and (s ^ a) < 0 {{
        return if a >= 0 then kw_max_s{C}() else kw_min_s{C}();
    }}
    return s;
}}
fn kw_ssub_s{C}(a: {S}, b: {S}) -> {S} {{
    let s = ((a as {U}) - (b as {U})) as {S};
    if (a ^ b) < 0 and (s ^ a) < 0 {{
        return if a >= 0 then kw_max_s{C}() else kw_min_s{C}();
    }}
    return s;
}}
fn kw_smul_s{C}(a: {S}, b: {S}) -> {S} {{
    let .{{ lo, hi }} = kw_wmul_s{C}(a, b);
    if hi != (lo >> {W-1}) {{
        return if hi < 0 then kw_min_s{C}() else kw_max_s{C}();
    }}
    return lo;
}}
fn kw_sdiv_s{C}(a: {S}, b: {S}) -> {S} {{
    if b == 0 {{ return 0; }}
    if a == kw_min_s{C}() and b == -1 {{ return kw_max_s{C}(); }}
    return a / b;
}}''')
# conversions on 256-bit magnitudes
P('''// 정수 → 부동소수점 (§6.9.3): 크기 mag, 부호 neg를 지수 te, 유효숫자 ts 비트의
// 형식으로 한 번만 반올림 (RNE). 결과는 그 형식의 비트.
fn kw_to_float(mag: ui32, neg: ui1, te4: ui4, ts4: ui4) -> ui8 {
    let te = te4 as ui8;
    let ts = ts4 as ui8;
    let sign = (neg as ui8) << (te + ts);
    if mag == 0 { return sign; }
    let mut l: ui32 = 0;
    let mut x = mag;
    while x != 0 { x = x >> 1; l = l + 1; }
    let bias = ((1~ui8 << (te - 1)) - 1) as ui32;
    let t1 = (ts as ui32) + 1;
    let mut e = l - 1;
    let mut m: ui32 = 0;
    if l <= t1 {
        m = mag << (t1 - l);
    } else {
        let sh = l - t1;
        m = mag >> sh;
        let rem = mag & ((1~ui32 << sh) - 1);
        let half = 1~ui32 << (sh - 1);
        if rem > half or (rem == half and (m & 1) == 1) { m = m + 1; }
        if m == (1~ui32 << t1) { m = m >> 1; e = e + 1; }
    }
    if e > bias {
        return sign | (((1~ui8 << te) - 1) << ts);
    }
    return sign | (((e + bias) as ui8) << ts) | ((m as ui8) - (1~ui8 << ts));
}
// 부동소수점 → 정수 (§6.9.4): 0 쪽으로 자르고, 넘치면 포화, NaN은 0.
// 결과는 bits 비트 정수의 2의 보수 비트 (ui32 아래쪽).
fn kw_from_float(f: ui8, te4: ui4, ts4: ui4, bits4: ui4, signed: ui1) -> ui32 {
    let te = te4 as ui8;
    let ts = ts4 as ui8;
    let bits = bits4 as ui32;
    let neg = ((f >> (te + ts)) & 1) as ui1;
    let ef = ((f >> ts) & ((1~ui8 << te) - 1)) as ui32;
    let frac = (f & ((1~ui8 << ts) - 1)) as ui32;
    let emax = ((1~ui8 << te) - 1) as ui32;
    let bias = ((1~ui8 << (te - 1)) - 1) as ui32;
    let t = ts as ui32;
    let maxu: ui32 = if signed == 1 then (1~ui32 << (bits - 1)) - 1
                     else if bits == 256 then !0~ui32 else (1~ui32 << bits) - 1;
    let minmag: ui32 = if signed == 1 then 1~ui32 << (bits - 1) else 0;
    if ef == emax {
        if frac != 0 { return 0; }
        return if neg == 1 then 0~ui32 - minmag else maxu;
    }
    if ef < bias { return 0; }   // |f| < 1, 부정규 포함
    let e = ef - bias;
    let m = frac | (1~ui32 << t);
    let mut mag: ui32 = 0;
    let mut over: ui1 = 0;
    if e >= t {
        if e - t >= 256 or (m << (e - t)) >> (e - t) != m { over = 1; }
        else { mag = m << (e - t); }
    } else {
        mag = m >> (t - e);
    }
    if neg == 1 {
        if over == 1 or mag > minmag { return 0~ui32 - minmag; }
        return 0~ui32 - mag;
    }
    if over == 1 or mag > maxu { return maxu; }
    return mag;
}
fn kw_u16_to_f(v: ui16, te: ui4, ts: ui4) -> ui8 { return kw_to_float(v as ui32, 0, te, ts); }
fn kw_s16_to_f(v: si16, te: ui4, ts: ui4) -> ui8 {
    return if v < 0 then kw_to_float(0~ui32 - ((v as si32) as ui32), 1, te, ts)
           else kw_to_float(v as ui32, 0, te, ts);
}
fn kw_u32_to_f(v: ui32, te: ui4, ts: ui4) -> ui8 { return kw_to_float(v, 0, te, ts); }
fn kw_s32_to_f(v: si32, te: ui4, ts: ui4) -> ui8 {
    return if v < 0 then kw_to_float(0~ui32 - (v as ui32), 1, te, ts)
           else kw_to_float(v as ui32, 0, te, ts);
}
fn kw_f_to_16(f: ui8, te: ui4, ts: ui4, signed: ui1) -> ui16 { return kw_from_float(f, te, ts, 128, signed) as ui16; }
fn kw_f_to_32(f: ui8, te: ui4, ts: ui4, signed: ui1) -> ui32 { return kw_from_float(f, te, ts, 256, signed); }''')
import os; open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'runtime', 'kwide.kr'),'w').write('\n'.join(out)+'\n')
