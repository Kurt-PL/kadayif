--  타입 표현과 인터닝 (§5)
--
--  구조가 같은 타입은 같은 Type_Id를 받는다. 타입 동일성 비교가
--  곧 Type_Id 비교다.
with Ada.Containers.Vectors;
with Idents;

package Types is

   type Type_Id is new Natural;
   No_Type : constant Type_Id := 0;

   type Type_Kind is
     (Ty_Error,    --  이미 진단한 오류. 연쇄 진단을 막는다.
      Ty_Void,
      Ty_Never,    --  -> ! 와 발산하는 식
      Ty_Int,
      Ty_Float,    --  부동소수점 수 (§5.4): 지수와 유효숫자 필드의 폭
      Ty_Ref,      --  얇은 참조
      Ty_Slice,    --  slice 참조 (넓은 참조)
      Ty_Array,
      Ty_Verdict,
      Ty_Fn,
      Ty_Composite, --  선언된 struct, enum, contract
      Ty_Anon,      --  익명 구조체: 필드 타입은 Params
      Ty_Param,     --  타입 매개변수 (§4.10): 의미 분석에서 구별되는 열린 타입
      Ty_Dyn,       --  protocol 타입 dyn P (§9.6): Index는 protocol의 심볼
      Ty_Hole,      --  주석 안의 '?' (§5.12): 초기식이 채운다
      Ty_Value);    --  의존 인자 (§4.10): 타입 Target의 값 Value

   type Tribe is (Shared, Exclusive, Unmanaged);

   type Modifiers is record
      Volatile, Mut, Atomic : Boolean := False;
   end record;

   package Type_Vectors is new Ada.Containers.Vectors (Positive, Type_Id);

   --  §8.1.2 routes. 끝점은 매개변수의 층 하나(Deeper면 그보다 깊은 층
   --  전부도), static, 또는 return이다. Param은 0부터 센다.
   type Route_End_Kind is (End_Layer, End_Static, End_Return);
   type Route_End is record
      Kind   : Route_End_Kind := End_Return;
      Param  : Natural := 0;
      Layer  : Natural := 0;
      Deeper : Boolean := False;
   end record;
   package Route_End_Vectors is new Ada.Containers.Vectors
     (Positive, Route_End);
   type Route is record
      Sources : Route_End_Vectors.Vector;
      Target  : Route_End;
   end record;
   package Route_Vectors is new Ada.Containers.Vectors (Positive, Route);

   type Type_Rec is record
      Kind   : Type_Kind := Ty_Error;

      --  Ty_Int: 셀 수(ui1 → 1)와 부호. Addr면 uaddr/saddr.
      Signed : Boolean := False;
      Cells  : Natural := 0;
      Addr   : Boolean := False;

      --  Ty_Float: 지수 필드와 유효숫자 필드의 비트 수 (Cells도 쓴다)
      Exp_Bits, Sig_Bits : Natural := 0;

      --  Ty_Ref, Ty_Slice, Ty_Array
      Ref_Tribe : Tribe := Shared;
      Mods      : Modifiers;
      Target    : Type_Id := No_Type;  --  가리키는 타입 또는 원소 타입
      Length    : Natural := 0;        --  배열 길이
      --  Ty_Array: 길이가 의존 매개변수면 그 매개변수 (Length는 0)
      Length_Param : Type_Id := No_Type;
      --  Ty_Value: 값 (Target이 그 타입)
      Value     : Long_Long_Integer := 0;

      --  Ty_Verdict
      Pass, Fail : Type_Id := No_Type;

      --  Ty_Composite: Composites의 색인
      Composite : Natural := 0;

      --  Ty_Param: 선언(AST.Node_Id)과 그 안의 순번, 내장 bound
      Owner      : Natural := 0;
      Index      : Natural := 0;
      Param_Name : Idents.Ident := Idents.No_Ident;
      Bound_Integer, Bound_Numeric, Bound_Primitive, Bound_Copyable : Boolean
        := False;
      Bound_Atomic, Bound_Transact, Bound_Variadic : Boolean := False;
      --  의존 매개변수 (§4.10): 값의 타입은 Target
      Dependence : Boolean := False;
      --  protocol bound: protocol 선언의 심볼 번호들
      Protocols  : Type_Vectors.Vector;

      --  Ty_Fn, Ty_Anon
      Params    : Type_Vectors.Vector;
      Ret       : Type_Id := No_Type;
      Variadic  : Boolean := False;
      Airside   : Boolean := False;
      Invocation : Idents.Ident := Idents.No_Ident;  --  호출 인터페이스
      --  routes 절이 없으면 기본 routes: 모든 층과 static이 return으로
      Default_Routes : Boolean := True;
      Routes         : Route_Vectors.Vector;
      --  Ty_Fn: 제네릭 서브루틴의 타입 매개변수 (Ty_Param들)
      Generics       : Type_Vectors.Vector;
      --  Ty_Fn: subject bound (§9.4.2), 주체와 protocol 심볼 번호를 번갈아
      Subjects       : Type_Vectors.Vector;
   end record;

   ---------------------------------------------------------------------
   --  선언된 복합 타입 (§4.6–§4.8, §7.2)

   type Composite_Kind is (Struct_Type, Enum_Type, Contract_Type);
   type Form_Kind is (Unit_Form, Unnamed_Form, Named_Form);

   type Field_Info is record
      Name    : Idents.Ident := Idents.No_Ident;
      Ty      : Type_Id := No_Type;
      Pub     : Boolean := False;
      Airside : Boolean := False;
      Mut     : Boolean := False;
      Pad     : Boolean := False;   --  ? 필드
      Default : Natural := 0;       --  기본값 식 (AST.Node_Id)
      Offset  : Natural := 0;       --  KSA가 채운다: 구조체 안의 오프셋
   end record;
   package Field_Vectors is new Ada.Containers.Vectors (Positive, Field_Info);

   type Variant_Info is record
      Name      : Idents.Ident := Idents.No_Ident;
      Form      : Form_Kind := Unit_Form;
      Fields    : Field_Vectors.Vector;
      Value     : Long_Long_Integer := 0;  --  판별자 값
      Wild      : Boolean := False;
      Canonical : Boolean := False;        --  wild(V)
      Size      : Natural := 0;            --  KSA가 채운다
      Align     : Natural := 0;
   end record;
   package Variant_Vectors is new Ada.Containers.Vectors
     (Positive, Variant_Info);

   type Layout_State is (Not_Laid_Out, Laying_Out, Laid_Out);

   type Composite_Info is record
      Name      : Idents.Ident := Idents.No_Ident;
      Kind      : Composite_Kind := Struct_Type;
      Form      : Form_Kind := Unit_Form;     --  구조체의 형태
      Fields    : Field_Vectors.Vector;       --  구조체의 필드
      Variants  : Variant_Vectors.Vector;
      Disc      : Type_Id := No_Type;         --  판별자 타입 (void일 수 있다)
      Copyable  : Boolean := False;           --  with copyable
      Destruct  : Natural := 0;               --  with destruct: N_Fn 노드
      Variadic_State : Boolean := False;      --  with variadic (§5.11.5)
      Inverted  : Boolean := False;           --  contract!
      Inv       : Type_Id := No_Type;         --  with inv -> T
      Pack      : Natural := 0;               --  repr(pack(N)), 0이면 없음
      Min_Align : Natural := 0;               --  align(N), 0이면 없음
      Decl      : Natural := 0;               --  AST.Node_Id
      State     : Layout_State := Not_Laid_Out;
      Size      : Natural := 0;
      Align     : Natural := 0;
      Payload_Offset : Natural := 0;          --  변형 필드들이 시작하는 곳
      --  제네릭 선언(틀)이면 그 타입 매개변수, 인스턴스면 틀과 인자
      Generics  : Type_Vectors.Vector;
      Template  : Natural := 0;
      Args      : Type_Vectors.Vector;
   end record;
   package Composite_Vectors is new Ada.Containers.Vectors
     (Positive, Composite_Info);

   Composites : Composite_Vectors.Vector;

   --  새 복합 타입을 등록하고 그 타입을 돌려준다
   function New_Composite (Info : Composite_Info) return Type_Id;

   --  타입 매개변수를 인자로 바꾼다 (§4.10)
   function Substitute (T : Type_Id; Params, Args : Type_Vectors.Vector)
                        return Type_Id;

   --  제네릭 복합 타입 틀의 인스턴스. 같은 인자면 같은 타입이다.
   function Instantiate (Template : Type_Id; Args : Type_Vectors.Vector)
                         return Type_Id;

   --  복합 타입의 인스턴스면 그 틀, 아니면 T
   function Template_Of (T : Type_Id) return Type_Id;

   --  열린 타입인가: 타입 매개변수가 나타난다
   function Is_Open (T : Type_Id) return Boolean;

   --  '?'와 길이가 '?'인 배열 (§5.7, §5.12)
   Hole_Length : constant Natural := Natural'Last;
   function Hole return Type_Id;
   function Is_Partial (T : Type_Id) return Boolean;
   --  부분 타입 P를 T가 채우는가
   function Fills (P, T : Type_Id) return Boolean;

   --  protocol 타입 dyn P (P는 protocol 선언의 심볼)
   function Dyn_Type (Protocol : Natural; Name : Idents.Ident) return Type_Id;

   --  dyn P를 가리키는 참조인가: 넓은 참조다 (§9.6)
   function Is_Dyn_Ref (T : Type_Id) return Boolean;

   --  타입 매개변수를 만든다
   function Type_Param (Owner, Index : Natural; Name : Idents.Ident;
                        Bound_Integer, Bound_Numeric, Bound_Primitive,
                        Bound_Copyable : Boolean;
                        Protocols : Type_Vectors.Vector :=
                          Type_Vectors.Empty_Vector;
                        Bound_Atomic, Bound_Transact, Bound_Variadic :
                          Boolean := False) return Type_Id;
   function Info (T : Type_Id) return Composite_Info;

   --  Info (T).Fields (I)처럼 임시값 안을 바로 색인하면 임시값이 참조보다
   --  먼저 정리되므로, 이 함수들로 복사해 꺼낸다
   function Field (T : Type_Id; Index : Positive) return Field_Info;
   function Variant (T : Type_Id; Index : Positive) return Variant_Info;
   procedure Set_Info (T : Type_Id; Info : Composite_Info);

   --  틀이 정의되기 전에 만든 인스턴스를 그 정의로 다시 채운다
   procedure Refresh_Instances (Template : Type_Id);

   --  타입 매개변수의 bound를 바꾼다 (같음은 Owner와 Index로만 따진다)
   procedure Set_Param (T : Type_Id; R : Type_Rec)
     with Pre => Get (T).Kind = Ty_Param and then R.Kind = Ty_Param;

   function Anon (Fields : Type_Vectors.Vector) return Type_Id;

   --  contract 타입인가: verdict, 또는 contract 선언이 들인 타입
   function Is_Contract (T : Type_Id) return Boolean;
   --  variant 타입인가: contract 타입이거나 enum
   function Is_Variant (T : Type_Id) return Boolean;

   --  서브루틴 타입 Fn이 From(층 하나 또는 static)을 To(층 하나, static,
   --  또는 return)로 보내는가 (§8.1.2 routes)
   function Routes_To (Fn : Type_Id; From, To : Route_End) return Boolean;

   --  §8.7 copyable
   function Is_Copyable (T : Type_Id) return Boolean;

   function Make (R : Type_Rec) return Type_Id;
   function Get (T : Type_Id) return Type_Rec;
   function Kind (T : Type_Id) return Type_Kind;

   function Image (T : Type_Id) return String;

   --  내장 타입
   function Error_Type return Type_Id;
   function Void return Type_Id;
   function Never return Type_Id;
   function Uaddr return Type_Id;
   function Saddr return Type_Id;
   function Int (Signed : Boolean; Cells : Positive) return Type_Id;
   function Verdict (Pass, Fail : Type_Id) return Type_Id;
   --  verdict[void, void]: 비교와 논리 연산의 결과
   function Bool return Type_Id;
   function Ref (Of_Type : Type_Id; T : Tribe; M : Modifiers := (others => <>))
                 return Type_Id;
   function Array_Of (Elem : Type_Id; Length : Natural) return Type_Id;
   --  [T; N]에서 N이 의존 매개변수
   function Array_Of_Param (Elem, Param : Type_Id) return Type_Id;

   --  의존 매개변수와 의존 인자 (§4.10)
   function Dep_Param (Owner, Index : Natural; Name : Idents.Ident;
                       Of_Type : Type_Id) return Type_Id;
   function Value_Of (Of_Type : Type_Id; V : Long_Long_Integer)
                      return Type_Id;
   function Is_Dep (T : Type_Id) return Boolean;

   --  Own에 없는 타입 매개변수가 나오는가
   function Is_Open_Except (T : Type_Id; Own : Type_Vectors.Vector)
                            return Boolean;

   --  ui1, si4, uaddr, void 같은 내장 타입 이름. 아니면 No_Type.
   function Builtin (Name : String) return Type_Id;

   function Is_Int (T : Type_Id) return Boolean is (Kind (T) = Ty_Int);
   function Is_Float (T : Type_Id) return Boolean is (Kind (T) = Ty_Float);
   function Float_Type (Exp_Bits, Sig_Bits : Natural) return Type_Id;
   function Is_Signed (T : Type_Id) return Boolean is
     (Kind (T) = Ty_Int and then Get (T).Signed);

end Types;
