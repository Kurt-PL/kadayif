# Kadayif 구현 정의 문서

KPLSS 0.1이 구현 정의(implementation defined)로 남겨 문서화를 요구하는 선택과, KCSS가 구현에 맡긴 선택을 적습니다. 구현이 늘면 함께 늘어납니다.

## 환경

| 항목 | 선택 |
| --- | --- |
| 프로그램 기계 환경 (`-T`) | `aarch64-apple`: AArch64, Apple arm64 호출 규약, Mach-O |
| 셀 폭 | 8비트 |
| 주소 폭, 참조 폭 | 64비트 |
| 소스 인코딩 (§3.1) | UTF-8. 줄 끝은 LF 또는 CR LF. 글자(letter)와 숫자(digit)는 기본 소스 문자 집합의 것만 |
| 리터럴 인코딩 (§3.1) | UTF-8, 문자 값 8비트. `\xH`는 16진 두 자리 |

## 번역

| 항목 | 선택 |
| --- | --- |
| 외부 이름이 없는 정의의 이름 (§4.2.2) | `kf_` + 식별자. Mach-O에서는 앞에 `_`가 붙는다 |
| 외부 이름의 표현 (§4.2.2) | Mach-O 관례대로 `_` + 이름 |
| 호출 인터페이스 (§10.10.1) | `native` 하나. Apple arm64 호출 규약을 뜻한다 |
| 번역 한계 (§2.8.1) | 식 하나가 동시에 쓰는 임시 레지스터 7개 |
| 자동 객체 배치 (§2.2.7) | 매개변수, 그다음 `let`과 집합체 임시값을 나온 순서대로 쌓는다. 영역을 재사용하지 않는다. 집합체 자리는 8바이트 단위로 잡는다 |
| `unwritten`의 값 (§6.2.7) | 정하지 않는다. `unwritten`을 저장하는 자리(초기화, 대입, 구성식의 필드)는 쓰지 않고, 저장되지 않는 `unwritten`은 한 번도 쓰지 않은 임시 자리에서 읽은 값을 낸다 |
| wild construction의 값 (§6.2.4) | 어느 변형도 갖지 않은 가장 작은 비음수 판별자 값 |
| `repr(native)` (§5.11) | Kurt standard alignment와 같은 배치. 다른 `repr` 식별자는 없다 |
| 집합체의 호출 규약 (§10.10.1) | `native`는 AAPCS64(Apple)의 복합 타입 규칙을 따른다: 16바이트 이하는 범용 레지스터 1–2개, 모자라면 전부 스택. 넘으면 호출자가 만든 복사본의 주소. 반환은 x0/x1, 16바이트를 넘으면 x8이 가리키는 곳 |

## 진단 (KCSS §10)

형식은 `severity - message at path on line:col`입니다. KPLSS의 advisory diagnostic은 `warning`으로 냅니다. 아직 구현하지 않은 요소는 `error - unimplemented: …`로 해당 KPLSS 절을 밝힙니다.

## 환경 변수 (KCSS §8)

| 변수 | 뜻 |
| --- | --- |
| `KURT_KEEP_OBJECT` | 디버깅용. 경로를 주면 링크 전 오브젝트를 Mach-O `.o`로 그 경로에 쓴다 |

## 링크 (KPLSS §10.5, §10.10, KCSS §4.9)

| 항목 | 선택 |
| --- | --- |
| 링크 방식 기본값 (`-B`) | `dynamic` |
| 시스템 기본 라이브러리 위치 | `SDKROOT`가 있으면 `$SDKROOT/usr/lib`, 없으면 Command Line Tools 또는 Xcode SDK의 `usr/lib`. 그다음 `/usr/local/lib` |
| KCSS §4.9의 "libname.so" | macOS 관례대로 `libname.dylib`(Mach-O), 그다음 `libname.tbd`(텍스트 스텁)로 읽는다 |
| 링크할 수 있는 라이브러리 | 동적 라이브러리만. `name.dl`, `name.sl`, `libname.a`를 먼저 찾으면 미구현 오류로 멈춘다 |
| libSystem | 다른 라이브러리와 같다. `-l System`으로 요청해야 싣는다. 아무 라이브러리도 싣지 않은 실행 파일도 dyld가 실행하고 종료한다 |
| 외부 심볼 해석 | `#extern` 서브루틴은 실을 라이브러리를 순서대로 보아 처음 내보내는 것에 바인딩한다(2단계 네임스페이스, chained fixups). 어디에도 없으면 링크가 실패한다. 다른 라이브러리를 다시 내보내는 dylib처럼 내보내기를 다 알 수 없는 라이브러리는 다른 데서 찾지 못한 심볼의 마지막 후보가 된다 |
| opaque code의 배치 | arm64 Mach-O `MH_EXECUTE`, PIE. 세그먼트는 `__PAGEZERO`, `__TEXT`(`__text`, `__stubs`, `__const`), `__DATA_CONST`(`__got`), `__LINKEDIT` |
| 진입점 | `extern fn main`(`LC_MAIN`) |
| 코드 서명 | ad-hoc, linker-signed, SHA-256, 4KiB 페이지 |

## 임시 사항

- chain rules(§8.1.1, §8.1.2, §8.3)는 규격의 선택(choice)을 그대로 따라 판정합니다. 한 생성 지점이 반복마다 만드는 참조는 이번 방문, 직전 방문, 그 이전 방문 전부로 나누어 다룹니다. 앞의 둘은 정확합니다. 마지막 것은 여러 방문을 합친 것이어서, 판정이 그것에 걸리는데 방문들이 파생 사슬을 이루지 않으면 미구현 오류로 멈춥니다. 그 밖에 다음 경우에도 미구현 오류로 멈춥니다: 선택이 너무 많은 서브루틴, 여섯 층보다 깊은 매개변수 층. 공유 참조 자리가 exclusive 자리와 같은 객체를 가리킬 수 있는 경우는 매개변수에서 바로 닿는 exclusive 자리의 referent와 그 필드까지만 따집니다.
- 타입 표기도 초기식도 없는 `let`(§5.12)에서, 타입을 정하는 대입보다 검사 순서상 앞서 그 바인딩을 쓰거나, 그 바인딩의 group에 속한 바인딩을 가리키는 대입이 오면 미구현 오류로 멈춥니다.
- 어셈블러와 링커 모두 kadayif가 직접 합니다. 시스템 도구는 시험 스크립트(`test/asmcheck.sh`)의 대조용으로만 씁니다.
- `-T`는 `aarch64-apple`만 받습니다. AMD64와 ELF는 모듈 자리만 있습니다.
- 패턴(§4.11)은 리터럴(정수), 식별자, `?`, 복합(구조체·변형·verdict), 익명 구조체, 범위, 바인딩(`@`), or-pattern을 다룹니다. slice, 문자열, `wild`, 문자·부동소수점 리터럴 패턴과 초기식 없이 패턴으로 하는 지연 초기화는 미구현 오류로 멈춥니다. 바인딩은 맞추는 동안 바로 자리에 복사합니다. 맞지 않은 갈래의 복사는 그 바인딩이 쓰이지 않으므로 관찰되지 않습니다.
- `static`(§4.5)의 초기식은 상수로 접히는 식만 번역 시점에 평가합니다: 정수·문자 리터럴, 그 산술과 정수 사이 캐스트, 구성식, 익명 구조체 구성, 그리고 참조로서 문자열 리터럴(slice 참조로 decay하는 것 포함)과 static 바인딩 전체를 가리키는 `&`·`%`. 그 밖의 초기식(static의 필드를 가리키는 참조 등), `extern static`, `?`로 선언한 `static`은 미구현 오류로 멈춥니다. 다중 대입 static은 `__DATA,__data`에, 주소를 담는 단일 대입 static은 `__DATA_CONST,__const`에, 나머지 단일 대입 static은 `__TEXT,__const`에 둡니다. 담긴 주소는 로더가 rebase합니다.
- `&[T; N]`은 대응하는 slice 참조로 decay하고(§8.2.5), slice 참조는 `.ptr`과 `.len`을 줍니다. slice 색인과 배열 구성은 아직 미구현입니다.
- `impl`(§9.1)은 inherent `impl` 블록의 implanted subroutine과 메서드를 다룹니다. 메서드 호출, qualified method invocation `(e impl P).m()`, `Type::name`과 `Type[args]::name` 경로, 자동 참조(§6.3.6), `selftype`이 됩니다. `impl(...)` 매개변수는 대상이 제네릭 타입의 인스턴스일 때만 받습니다. 그 밖의 제네릭 `impl`(예: `impl(T) T`), 제네릭 protocol `impl`, 구현된 상수, bracketed self 매개변수, `(T impl P)::item` 경로는 미구현 오류로 멈춥니다. 외부 이름이 없는 implanted subroutine의 이름은 `km_<타입>_<이름>`입니다.
- 제네릭(§4.10)은 타입 매개변수를 갖는 서브루틴과 struct·enum·contract를 다룹니다. 본문은 열린 타입으로 한 번 검사하고, 코드는 쓰이는 인스턴스마다 `kg_<이름>__<인자>`로 만듭니다. 생략한 인자는 호출의 인자와 구성식의 필드, 기대 타입에서 정합니다. 내장 bound는 `integer`, `numeric`, `primitive`, `copyable`을 다룹니다. 열린 타입의 정수 리터럴은 모든 자격 있는 해석에 들어가는 값(`primitive`면 0–255, 그 밖에는 0–127)만 받습니다. 의존 매개변수, `variadic`·`atomic`·`transact` bound는 미구현 오류로 멈춥니다. 제네릭 서브루틴의 chain rules는 참조일 수 있는 타입 매개변수가 참조의 referent로만 나올 때만 판정하고(그 타입의 값을 적재해야만 안쪽 참조에 닿으므로 해석과 무관하다), 그런 타입의 값을 다루면 미구현 오류로 멈춥니다.
- protocol(§9.3–§9.6): 정적 디스패치에 더해 `&dyn P`를 통한 동적 디스패치를 합니다. protocol의 항목은 `selftype`을 첫 타입 매개변수로 갖는 제네릭으로 다루고, 호출은 코드를 만들 때 그 타입의 `impl … as P`가 준 서브루틴(`kp_<타입>_<protocol>_<이름>`)이나 기본 본문의 인스턴스로 바뀝니다. `&T`는 같은 tribe와 수식자의 `&dyn P`로 decay하고, 타입 디스크립터(`l_ktd_<타입>`)와 protocol 디스크립터(`l_kpd_<타입>_<protocol>`)를 `__DATA_CONST,__const`에 두어 로더가 rebase합니다. 디스크립터의 zone 2는 lowered signature(§4.10.2)로 부르는 진입점(`kth_<타입>_<항목>`)을 가리키고, 그 진입점이 실제 서브루틴을 부릅니다. 소멸 진입점은 아무것도 하지 않는 `kd_noop`입니다(소멸자는 아직 미구현). 미구현으로 멈추는 것: 제네릭 인스턴스의 타입 디스크립터, dyn을 통해 부르는 메서드의 복합 타입 인자·결과와 다섯 개를 넘는 인자, 제네릭 protocol, protocol의 구현된 상수.
