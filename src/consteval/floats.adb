package body Floats is

   use Ada.Strings.Unbounded;

   function Pow2 (K : Natural) return Big_Integer is
     (To_Big_Integer (2) ** K);

   --  2^(N-1) <= X < 2^N인 N (X = 0이면 0)
   function Bit_Length (X : Big_Integer) return Natural is
      Hi : Natural := 1;
      Lo : Natural := 0;
   begin
      if X <= 0 then
         return 0;
      end if;
      while Pow2 (Hi) <= X loop
         Lo := Hi;
         Hi := Hi * 2;
      end loop;
      --  2^Lo <= X < 2^Hi
      while Hi - Lo > 1 loop
         declare
            Mid : constant Natural := (Lo + Hi) / 2;
         begin
            if Pow2 (Mid) <= X then
               Lo := Mid;
            else
               Hi := Mid;
            end if;
         end;
      end loop;
      return Hi;
   end Bit_Length;

   function Round (Negative : Boolean; N, D : Big_Integer;
                   Exp_Bits, Sig_Bits : Natural) return Big_Integer
   is
      Sign : constant Big_Integer :=
        (if Negative then Pow2 (Exp_Bits + Sig_Bits) else 0);
      Bias : constant Integer := 2 ** (Exp_Bits - 1) - 1;
      Emin : constant Integer := 1 - Bias;
      Emax : constant Integer := Bias;
      Inf  : constant Big_Integer := (Pow2 (Exp_Bits) - 1) * Pow2 (Sig_Bits);
      E2   : Integer;
      Shift : Integer;
      Num, Den, Q, R : Big_Integer;
   begin
      if N = 0 then
         return Sign;
      end if;
      --  2^E2 <= N / D < 2^(E2 + 1)
      E2 := Bit_Length (N) - Bit_Length (D);
      if (if E2 >= 0 then N < D * Pow2 (E2) else N * Pow2 (-E2) < D) then
         E2 := E2 - 1;
      end if;
      if E2 > Emax + 1 then
         return Sign + Inf;
      end if;
      Shift := Sig_Bits - Integer'Max (E2, Emin);
      if Shift >= 0 then
         Num := N * Pow2 (Shift);
         Den := D;
      else
         Num := N;
         Den := D * Pow2 (-Shift);
      end if;
      Q := Num / Den;
      R := Num - Q * Den;
      if 2 * R > Den or else (2 * R = Den and then Q mod 2 = 1) then
         Q := Q + 1;
      end if;
      if E2 < Emin then
         --  비정규: Q = 2^S로 올라가면 그대로 가장 작은 정규 수의 비트다
         return Sign + Q;
      end if;
      if Q = Pow2 (Sig_Bits + 1) then
         Q := Q / 2;
         E2 := E2 + 1;
      end if;
      if E2 > Emax then
         return Sign + Inf;
      end if;
      return Sign + To_Big_Integer (E2 + Bias) * Pow2 (Sig_Bits)
        + (Q - Pow2 (Sig_Bits));
   end Round;

   function Integer_Bits (V : Big_Integer; Exp_Bits, Sig_Bits : Natural)
                          return Big_Integer is
     (Round (V < 0, abs V, 1, Exp_Bits, Sig_Bits));

   function Digit (C : Character) return Natural is
     (case C is
        when '0' .. '9' => Character'Pos (C) - Character'Pos ('0'),
        when 'a' .. 'f' => Character'Pos (C) - Character'Pos ('a') + 10,
        when 'A' .. 'F' => Character'Pos (C) - Character'Pos ('A') + 10,
        when others => 99);

   procedure Literal
     (Text : String; Exp_Bits, Sig_Bits : Natural;
      Bits : out Big_Integer;
      Why  : out Unbounded_String)
   is
      S    : Unbounded_String;
      Exp_All : constant Big_Integer :=
        (Pow2 (Exp_Bits) - 1) * Pow2 (Sig_Bits);
      --  지수가 이보다 크면 값은 0이나 무한대로 정해진다
      Huge : constant := 200_000;
   begin
      Why := Null_Unbounded_String;
      Bits := 0;
      for C of Text loop
         if C /= '_' then
            Append (S, C);
         end if;
      end loop;
      declare
         T : constant String := To_String (S);
         I : Positive := T'First;

         function Int_At (Base : Natural; Lo, Hi : Positive)
                          return Big_Integer is
            V : Big_Integer := 0;
         begin
            for J in Lo .. Hi loop
               V := V * To_Big_Integer (Base)
                 + To_Big_Integer (Digit (T (J)));
            end loop;
            return V;
         end Int_At;

         --  [sign] digits의 정수 값
         function Exponent_At (Lo : Positive) return Integer is
            Neg : constant Boolean := T (Lo) = '-';
            J   : constant Positive :=
              (if T (Lo) in '+' | '-' then Lo + 1 else Lo);
            V   : Big_Integer := Int_At (10, J, T'Last);
         begin
            if V > To_Big_Integer (Huge) then
               V := To_Big_Integer (Huge);
            end if;
            return (if Neg then -To_Integer (V) else To_Integer (V));
         end Exponent_At;
      begin
         if T = "0inf" then
            Bits := Exp_All;
            return;
         elsif T'Length >= 5 and then T (T'First .. T'First + 3) = "0nan" then
            declare
               Quiet   : constant Boolean := T (T'First + 4) = 'q';
               Residue : Big_Integer := (if Quiet then 0 else 1);
               Lo      : constant Positive := T'First + 6;
            begin
               if T'Length > 5 then
                  --  'residue: dec, 0b, 0q, 0o, 0x
                  if T'Length > 7 and then T (Lo) = '0'
                    and then T (Lo + 1) in 'b' | 'q' | 'o' | 'x'
                  then
                     Residue := Int_At
                       ((case T (Lo + 1) is
                           when 'b' => 2, when 'q' => 4, when 'o' => 8,
                           when others => 16), Lo + 2, T'Last);
                  else
                     Residue := Int_At (10, Lo, T'Last);
                  end if;
               end if;
               if not Quiet and then Residue = 0 then
                  Why := To_Unbounded_String
                    ("the residue of a 0nans literal shall not be zero");
               elsif Residue >= Pow2 (Sig_Bits - 1) then
                  Why := To_Unbounded_String
                    ("the residue does not fit in the residue of the type");
               end if;
               Bits := Exp_All + (if Quiet then Pow2 (Sig_Bits - 1) else 0)
                 + Residue;
               return;
            end;
         elsif T'Length > 2 and then T (T'First + 1) in 'x' | 'X' then
            --  16진: 유효숫자는 16진 유리수, p 지수는 2의 거듭제곱
            declare
               P_At : Natural := 0;
               Dot  : Natural := 0;
               M    : Big_Integer := 0;
               Frac : Natural := 0;
               P    : Integer := 0;
            begin
               I := T'First + 2;
               for J in I .. T'Last loop
                  if T (J) in 'p' | 'P' then
                     P_At := J;
                     exit;
                  end if;
               end loop;
               for J in I .. (if P_At = 0 then T'Last else P_At - 1) loop
                  if T (J) = '.' then
                     Dot := J;
                  else
                     M := M * 16 + To_Big_Integer (Digit (T (J)));
                     if Dot /= 0 then
                        Frac := Frac + 1;
                     end if;
                  end if;
               end loop;
               if P_At /= 0 then
                  P := Exponent_At (P_At + 1);
               end if;
               P := P - 4 * Frac;
               Bits := (if P >= 0
                        then Round (False, M * Pow2 (P), 1, Exp_Bits, Sig_Bits)
                        else Round (False, M, Pow2 (-P), Exp_Bits, Sig_Bits));
               return;
            end;
         else
            declare
               E_At : Natural := 0;
               M    : Big_Integer := 0;
               Frac : Natural := 0;
               Dot  : Boolean := False;
               E    : Integer := 0;
            begin
               for J in T'Range loop
                  if T (J) in 'e' | 'E' then
                     E_At := J;
                     exit;
                  end if;
               end loop;
               for J in T'First .. (if E_At = 0 then T'Last else E_At - 1) loop
                  if T (J) = '.' then
                     Dot := True;
                  else
                     M := M * 10 + To_Big_Integer (Digit (T (J)));
                     if Dot then
                        Frac := Frac + 1;
                     end if;
                  end if;
               end loop;
               if E_At /= 0 then
                  E := Exponent_At (E_At + 1);
               end if;
               E := E - Frac;
               --  형식의 범위 밖이면 큰 수를 만들지 않는다
               declare
                  Bias   : constant Natural := 2 ** (Exp_Bits - 1) - 1;
                  Count  : constant Natural := Length (S);
                  Limit  : constant Natural :=
                    (Bias + Sig_Bits) * 31 / 100 + 5;
               begin
                  if M = 0 then
                     Bits := 0;
                     return;
                  elsif E + Count > Limit then
                     Bits := Exp_All;
                     return;
                  elsif E + Count < -Limit then
                     Bits := 0;
                     return;
                  end if;
               end;
               Bits := (if E >= 0
                        then Round (False, M * To_Big_Integer (10) ** E, 1,
                                    Exp_Bits, Sig_Bits)
                        else Round (False, M, To_Big_Integer (10) ** (-E),
                                    Exp_Bits, Sig_Bits));
            end;
         end if;
      end;
   end Literal;

end Floats;
