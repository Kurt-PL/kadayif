with Ada.Containers.Vectors;
--  의미 분석 (§10.2의 3, 4단계)
--
--  Collect가 선언을 모으고, Analyse가 서브루틴 본문을 검사한다.
--  검사하면서 노드마다 Ty와 Sym을 채운다.
with Ada.Numerics.Big_Numbers.Big_Integers;
with AST;
with Evaluator;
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

   --  타입 매개변수의 bound 원소 차례 (§4.10.2 zone 3): protocol은 심볼,
   --  내장 bound는 음수 (-1 integer, -2 numeric, -3 primitive, -4 copyable,
   --  -5 atomic, -6 transact, -7 variadic)
   type Bound_Codes is array (Positive range <>) of Integer;
   function Bound_Elements (P : Types.Type_Id) return Bound_Codes;

   --  binary128 연산의 런타임 단위 (pipeline이 정한다)와 그 서브루틴
   Runtime_Units : AST.Id_Vectors.Vector;

   --  T'bound(X) (§6.13.2): X의 bound 원소 코드(위와 같고 type이면 0)와
   --  의미 분석이 정한 만족 여부
   type Bound_Result is record
      Code : Integer := 0;
      Pass : Boolean := False;
   end record;
   function Bound_Query (N : AST.Node_Id) return Bound_Result;

   --  protocol 본문의 기본 implanted constant로 평가해 둔 것 (§9.1)
   function Is_Default_Const (N : AST.Node_Id) return Boolean;

   --  닫힌 타입 T에 대한 레이아웃 질의 N의 값 (§6.13.1)
   function Intrinsic_Value (N : AST.Node_Id; T : Types.Type_Id)
                             return Natural;
   function Runtime_Fn (Name : String) return Symbols.Symbol_Id;

   --  서브루틴 선언 N에 subject bound가 있는가 (§9.4.2)
   function Has_Subjects (N : AST.Node_Id) return Boolean;

   --  서브루틴 선언 N의 subject bound들, 선언 차례 (§9.4.2, zone 3의 3층)
   type Subject_Pair is record
      T : Types.Type_Id;
      P : Natural;
   end record;
   package Subject_Pair_Vectors is new Ada.Containers.Vectors
     (Positive, Subject_Pair);
   function Subjects_Of (N : AST.Node_Id) return Subject_Pair_Vectors.Vector;

   --  값으로 쓴 제네릭 서브루틴인가 (lowered 진입점이 필요하다)
   function Is_Lowered_Value (S : Symbols.Symbol_Id) return Boolean;

   --  제네릭 protocol (§9.3): 항목 S의 protocol 선언의 매개변수와 S가 속한
   --  인스턴스의 인자, 그리고 인자 Args의 인스턴스에서 같은 항목
   function Proto_Gens (S : Symbols.Symbol_Id)
                        return Types.Type_Vectors.Vector;
   function Proto_Args (S : Symbols.Symbol_Id)
                        return Types.Type_Vectors.Vector;
   function Instance_Item (S : Symbols.Symbol_Id;
                           Args : Types.Type_Vectors.Vector)
                           return Symbols.Symbol_Id;
   function Is_Open_Protocol (P : Natural) return Boolean;

   --  protocol (인스턴스) P의 인자에서 Params를 Args로 바꾼 인스턴스
   function Substitute_Protocol
     (P : Natural; Params, Args : Types.Type_Vectors.Vector) return Natural;

   --  Impl_Method가 제네릭 impl 블록의 것이면 그 impl(…) 매개변수의 인자
   function Impl_Args (S : Symbols.Symbol_Id; T : Types.Type_Id)
                       return Types.Type_Vectors.Vector;

   --  디스크립터를 만들려고 (§9.5.3): 항목이 속한 protocol, protocol의
   --  bound의 protocol들(선언 순서), 항목들(선언 순서)
   function Owner_Of (S : Symbols.Symbol_Id) return Natural;
   function Supers_Of (P : Natural) return Types.Type_Vectors.Vector;
   function Items_Of (P : Natural) return Types.Type_Vectors.Vector;
   --  protocol 본문의 implanted constant, 선언 차례 (zone 3, §9.5.3)
   function Consts_Of (P : Natural) return Types.Type_Vectors.Vector;

   --  protocol의 implanted constant (§9.3)와 (T impl P)::c의 열린 T
   function Has_Consts (P : Natural) return Boolean;
   function Is_Proto_Const (S : Symbols.Symbol_Id) return Boolean;
   function Qual_Self (N : AST.Node_Id) return Types.Type_Id;

   --  부동소수점 타입을 받은 리터럴(부동소수점·정수)의 비트 (§3.5)
   function Literal_Bits (N : AST.Node_Id)
     return Ada.Numerics.Big_Numbers.Big_Integers.Big_Integer;

   --  부동소수점 리터럴의 전순서 키 (§5.4.3)
   function Float_Key (N : AST.Node_Id)
     return Ada.Numerics.Big_Numbers.Big_Integers.Big_Integer;

   --  N이 서브루틴 본문 끝까지 실행이 이어지지 못하게 하는가 (§2.4)
   function Diverges (N : AST.Node_Id) return Boolean;

   --  trap 처리기 (§7.10.1), 없으면 No_Node
   function Trap_Handler return AST.Node_Id;

   --  번역 시점 평가 (§6.11). 상수로 접히지 않아 실행해서 평가할 뿌리:
   --  초기식을 가진 static·const 선언(N_Static)과 const 블록. 서로 읽는
   --  순서대로 (읽히는 쪽이 먼저).
   function Roots return AST.Id_Vectors.Vector;
   --  뿌리의 식과 타입
   function Root_Expr (N : AST.Node_Id) return AST.Node_Id;
   function Root_Type (N : AST.Node_Id) return Types.Type_Id;
   function Is_Root (N : AST.Node_Id) return Boolean;
   --  평가한 값 (KSA 레이아웃의 셀)
   procedure Set_Value
     (N : AST.Node_Id; Cells : Evaluator.Byte_Vectors.Vector);
   function Value_Of (N : AST.Node_Id) return Evaluator.Byte_Vectors.Vector;

end Check;
