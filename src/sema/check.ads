--  의미 분석 (§10.2의 3, 4단계)
--
--  Collect가 선언을 모으고, Analyse가 서브루틴 본문을 검사한다.
--  검사하면서 노드마다 Ty와 Sym을 채운다.
with Ada.Numerics.Big_Numbers.Big_Integers;
with AST;
with Symbols;
with Types;

package Check is

   procedure Collect (Unit : AST.Node_Id);
   procedure Analyse (Unit : AST.Node_Id);

   --  의미 분석을 마친 N_Int_Lit·N_Char_Lit의 값
   function Int_Value (N : AST.Node_Id)
     return Ada.Numerics.Big_Numbers.Big_Integers.Big_Integer;

   --  N의 값이 decay한 타입 (§8.2.3), 아니면 0
   function Decayed (N : AST.Node_Id) return Natural;

   --  제네릭 서브루틴을 부르는 호출의 타입 인자 (아니면 빈 벡터)
   function Instance_Args (N : AST.Node_Id) return Types.Type_Vectors.Vector;

   --  protocol 항목인가, 그리고 타입 T에 대해 impl 블록이 준 서브루틴
   --  (없으면 No_Symbol: 기본 본문을 쓴다)
   function Is_Protocol_Method (S : Symbols.Symbol_Id) return Boolean;
   function Impl_Method (S : Symbols.Symbol_Id; T : Types.Type_Id)
                         return Symbols.Symbol_Id;

   --  디스크립터를 만들려고 (§9.5.3): 항목이 속한 protocol, protocol의
   --  bound의 protocol들(선언 순서), 항목들(선언 순서)
   function Owner_Of (S : Symbols.Symbol_Id) return Natural;
   function Supers_Of (P : Natural) return Types.Type_Vectors.Vector;
   function Items_Of (P : Natural) return Types.Type_Vectors.Vector;

   --  N이 서브루틴 본문 끝까지 실행이 이어지지 못하게 하는가 (§2.4)
   function Diverges (N : AST.Node_Id) return Boolean;

end Check;
