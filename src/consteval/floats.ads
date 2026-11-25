--  부동소수점 수의 값과 비트 (§3.5.2, §5.4)
--
--  리터럴과 정수 값을 ISO/IEC 60559:2020의 round-ties-to-even 변환으로
--  지수 Exp_Bits, 유효숫자 Sig_Bits 형식의 비트열로 만든다. 큰 정수로
--  유리수를 그대로 다루므로 정확하다.
with Ada.Numerics.Big_Numbers.Big_Integers;
with Ada.Strings.Unbounded;

package Floats is

   use Ada.Numerics.Big_Numbers.Big_Integers;

   --  부호와 N / D (D > 0)를 반올림한 비트
   function Round (Negative : Boolean; N, D : Big_Integer;
                   Exp_Bits, Sig_Bits : Natural) return Big_Integer;

   function Integer_Bits (V : Big_Integer; Exp_Bits, Sig_Bits : Natural)
                          return Big_Integer;

   --  리터럴 철자(밑줄 포함, 접미 없이)의 비트. 제약을 어기면 Why에
   --  까닭을 둔다 (비어 있으면 성공).
   procedure Literal
     (Text : String; Exp_Bits, Sig_Bits : Natural;
      Bits : out Big_Integer;
      Why  : out Ada.Strings.Unbounded.Unbounded_String);

end Floats;
