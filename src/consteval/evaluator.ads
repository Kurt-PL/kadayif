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

   --  결과 안에 놓을 주소 (§4.5): 문자열 리터럴이 만드는 permanent object나
   --  static 바인딩이 다스리는 permanent object
   --  To_Descriptor: T'bound(X)가 내는 디스크립터 (§6.13.2), Node는 그 식
   type Address_Kind is (To_String, To_Static, To_Subroutine, To_Descriptor);
   type Address is record
      Offset : Natural;          --  결과 안의 셀 오프셋
      Kind   : Address_Kind;
      Node   : AST.Node_Id;      --  To_String: 리터럴
      Sym    : Natural;          --  To_Static: static의 심볼
   end record;
   package Address_Vectors is new Ada.Containers.Vectors (Positive, Address);

   --  평가가 trap()을 부르면 Ok는 거짓, Why는 "trap" (번역 실패, §7.10.2)
   procedure Evaluate
     (N     : AST.Node_Id;
      T     : Types.Type_Id;
      Cells : out Byte_Vectors.Vector;
      Addrs : out Address_Vectors.Vector;
      Ok    : out Boolean;
      Why   : out Ada.Strings.Unbounded.Unbounded_String);

   procedure Evaluate
     (N     : AST.Node_Id;
      T     : Types.Type_Id;
      Cells : out Byte_Vectors.Vector;
      Ok    : out Boolean;
      Why   : out Ada.Strings.Unbounded.Unbounded_String);

end Evaluator;
