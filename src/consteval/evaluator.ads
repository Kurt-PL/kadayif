--  번역 시점 평가 (§6.11)
--
--  지금은 상수로 접히는 식만 평가한다: 정수·문자 리터럴, 그 단항·이항
--  산술과 정수 사이 캐스트, 구성식과 익명 구조체 구성. 결과는 타입의
--  KSA 레이아웃대로 놓은 셀이다. 그 밖의 식은 평가하지 못한다고 알린다.
with Ada.Containers.Vectors;
with Ada.Strings.Unbounded;
with AST;
with Interfaces;
with Types;

package Evaluator is

   package Byte_Vectors is new Ada.Containers.Vectors
     (Natural, Interfaces.Unsigned_8, Interfaces."=");

   procedure Evaluate
     (N     : AST.Node_Id;
      T     : Types.Type_Id;
      Cells : out Byte_Vectors.Vector;
      Ok    : out Boolean;
      Why   : out Ada.Strings.Unbounded.Unbounded_String);

end Evaluator;
