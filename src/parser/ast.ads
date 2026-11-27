--  구문 트리
--
--  c1974의 tnode처럼 모든 노드가 같은 모양이다. 종류별로 A, B, C와
--  List가 무엇을 가리키는지는 Node_Kind 옆 주석에 적는다. Ty와 Sym은
--  의미 분석이 채운다.
with Ada.Containers.Ordered_Maps;
with Ada.Containers.Vectors;
with Ada.Strings.Unbounded;
with Idents;
with Source_Map;
with Tokens;

package AST is

   type Node_Id is new Natural;
   No_Node : constant Node_Id := 0;

   type List_Id is record
      First : Natural := 0;
      Count : Natural := 0;
   end record;
   Empty_List : constant List_Id := (0, 0);

   type Node_Kind is
     (N_None,

      --  항목
      N_Unit,        --  List: 항목
      N_Fn,          --  Name, List: N_Param, A: 반환 타입(없으면 void),
                     --  B: 본문(N_Block, 원형이면 없음),
                     --  C: N_Routes(없으면 기본 routes),
                     --  Name2: 호출 인터페이스 식별자
      N_Routes,      --  List: N_Route
      N_Route,       --  List: 원천(N_Route_Path), A: 대상(N_Route_Path)
      N_Route_Path,  --  F_Static / F_Return, 아니면 Name(식별자),
                     --  F_Self(self), Text(위치)로 매개변수, Sym: '*' 수,
                     --  F_Ellipsis면 더 깊은 층도
      N_Param,       --  Name(익명 원형 매개변수면 없음), A: 타입
      N_Extern,         --  Name, List: 항목
      N_Struct,      --  Name, List: N_Field_Decl, C: N_With,
                     --  F_Unit / F_Named로 형태
      N_Enum,        --  Name, List: N_Variant, C: N_With
      N_Contract,    --  Name, List: N_Variant 둘, C: N_With,
                     --  F_Inverted면 contract!
      N_Variant,     --  Name, List: N_Field_Decl, F_Unit / F_Named,
                     --  A: 판별자 값(N_Int_Lit), F_Wild면 wild
      N_Field_Decl,  --  Name(이름 없는 필드면 없음), A: 타입,
                     --  B: 기본값 식, F_Pub/F_Airside/F_Mut, F_Pad면 ?
      N_With,        --  List: N_With_Item
      N_With_Item,   --  Name: 항목 이름(copyable, discrim, inv, repr,
                     --  align …), A: 타입 또는 정수 리터럴

      --  타입
      N_Path,        --  List: N_Segment (single_path)
      N_Segment,     --  Name
      N_Ref_Type,    --  Op: 부족(& $ %), A: 가리키는 타입
      N_Slice_Type,  --  Op: 부족, A: 원소 타입
      N_Array_Type,  --  A: 원소 타입, B: 길이 식
      N_Never_Type,  --  -> !
      N_Infer_Type,  --  ?
      N_Dyn_Type,    --  dyn P (§9.6): A: protocol 경로
      N_Anon_Type,   --  List: 필드 타입

      --  impl_block (§9.1): A: 대상 타입, B: as 절의 protocol 경로,
      --  P: impl(...)의 매개변수(N_Generic), List: N_Fn
      N_Impl,

      --  (e impl P): qualified method invocation의 받는 쪽 (§6.3.3).
      --  A: 식, B: protocol 경로
      N_Qualified,

      --  protocol_decl (§9.3): Name, A: bound(N_Gen_Param), List: N_Fn
      --  (본문이 없으면 원형)
      N_Protocol,

      --  generic_clause (§4.10): List: N_Gen_Param. N_Gen_Param은 Name,
      --  List: N_Bound. N_Bound는 Name(내장 bound) 또는 A(경로).
      --  제네릭 선언은 그 절을 P에 둔다.
      N_Generic,
      N_Gen_Param,
      N_Bound,

      --  static_decl (§4.5): Name(? 이면 없음), F_Mut, F_Pub, F_Extern,
      --  A: 타입, B: 초기식
      N_Static,

      --  문
      N_Let,         --  Name(식별자 패턴) 또는 P(그 밖의 패턴), A: 타입,
                     --  B: 초기식, C: else 블록, D: else의 ident_pat

      --  패턴 (§4.11). F_Bind면 let이 다스린다.
      N_Pat_Lit,       --  A: 리터럴
      N_Pat_Ident,     --  Name, F_Mut
      N_Pat_Ignore,    --  ?
      N_Pat_Wild,      --  Name(있으면)
      N_Pat_Composite, --  A: N_Path, List: 패턴 또는 N_Pat_Field,
      --  (N_Pat_Composite) F_Braces, F_Named, F_Ellipsis
      N_Pat_Field,     --  Name: 필드, Name2: 바인딩 이름, F_Mut, P: @ 뒤,
      --  (N_Pat_Field) Index: 필드 번호 (검사가 채운다), Sym: 바인딩
      N_Pat_Anon,      --  List: 패턴
      N_Pat_Range,     --  A, B: 리터럴 패턴, F_Closed면 ..=
      N_Pat_Bind,      --  Name, F_Mut, P: @ 뒤
      N_Pat_Or,        --  A, B
      N_Pat_Slice,     --  List: 원소 패턴과 N_Pat_Rest (§7.4.2)
      N_Pat_Rest,      --  ...
      N_Pat_String,    --  Text: 셀 값 열 (문자열 리터럴 패턴)
      N_Match,         --  A: 맞출 식, List: N_Alt
      N_Alt,           --  P: 패턴, A: filter clause, B: 식

      --  식
      N_Name,        --  A: N_Path
      N_Int_Lit,     --  Text: 철자, A: 접미 타입
      N_Float_Lit,   --  Text: 철자, A: 접미 타입
      N_Char_Lit,    --  Text: 셀 값 열
      N_String_Lit,  --  Text: 셀 값 열
      N_Unary,       --  Op, A
      N_Binary,      --  Op, A, B (산술·비트·비교·논리)
      N_Assign,      --  Op(= 또는 복합 대입), A, B
      N_Cast,        --  A: 식, B: 타입, F_Reinterpret
      N_Call,        --  A: 피호출 식, List: 인자
      N_Field,       --  A: 식, Name 또는 Text(정수 필드)
      N_Construct,   --  A: N_Path, List: 식 또는 N_Field_Init,
                     --  F_Braces면 중괄호가 있다
      N_Field_Init,  --  Name, A: 식
      N_Anon,        --  List: 식 (익명 구조체 구성)
      N_Array_Con,   --  List: 원소 식 (§6.2.5)
      N_Repeat,      --  A: 초기식, B: 길이 (§6.2.5)
      N_Wild_Construct, --  A: N_Path
      N_Unwritten,   --  unwritten (§6.2.7)
      N_Block,       --  List: 블록 항목, Name: 레이블
      N_Airside,     --  A: N_Block
      N_If,          --  A: 조건, B: 참 갈래, C: 거짓 갈래, P: 패턴(F_Let)
                     --  또는 -> 뒤의 ident_pat, D: else의 ident_pat
      N_While,       --  A: 조건, B: 본문, Name: 레이블, P: 패턴(F_Let)
                     --  또는 -> 뒤의 ident_pat
      N_Loop,        --  A: 본문, Name: 레이블
      N_Return,      --  A: 값
      N_Break,       --  A: 값, Name: 레이블
      N_Continue,    --  Name: 레이블
      N_Express,     --  A: 값, Name: 레이블 (§7.8)
      N_Const_Block, --  A: 블록 (§6.11)
      N_Eval_Cond,   --  Op: K_Xlat 또는 K_Arbit, B: 앞 갈래, C: else 갈래
      N_Fence,       --  Op: K_Volatile 또는 K_Guard, Sym: 성질 (1 rl, 2 rs,
                     --  4 wl, 8 ws; 0이면 넷 다) (§8.4.2)
      N_Cas,         --  A: 대상, B: 기대값, C: 새 값 (§8.6)
      N_Extract,     --  contract A else[.D] C (§7.2.3)
      N_Propagate,   --  A? (§6.3.4)
      N_Trap,        --  trap: 구현이 주는 fn() -> ! (§7.10)
      N_Type_Alias,  --  Name, P: generic_clause, A: 타입 (§4.9)
      N_Module,      --  Name, F_Pub (§10.7): 항목은 단위로 끌어올린다
      N_Use,         --  F_Pub, List: N_Use_Entry (§4.13.2)
      N_Use_Entry,   --  A: 경로, Name: as 이름, F_Ellipsis면 '*'
      N_Add,         --  F_Pub, List: N_Add_Entry (§10.4)
      N_Add_Entry,   --  Text: 원천 경로, Name: as 이름, Name2: 접두,
                     --  Sym: 가져온 단위 (N_Unit)
      N_Path_Decl,   --  Text: 원천 경로, Name (§10.6)
      N_Qual_Segment, --  경로 단계 (T impl P): A: 타입, B: protocol 경로
      N_Value_Arg,   --  제네릭 인자 자리의 식 (의존 인자, §4.10): A
      N_Intrinsic,   --  타입 질의 (§6.13): A 타입, Name size/align/offset/
                     --  bound, Op 기계 (T_EOF, K_Xlat, K_Arbit, T_Ident=prog);
                     --  offset: Name2 변형, Text 필드 (이름 또는 번호);
                     --  bound: B 경로 또는 Name2 기본 bound/type
      N_Instruct,    --  instruct 블록 (§6.12): Text 명령 텍스트, List 제약
      N_Instruct_Item); --  Name: in/out/io/clobber, Text: 대상, A: 식,
                        --  B: 받는 바인딩

   subtype Type_Node is Node_Kind range N_Path .. N_Anon_Type;

   type Flag is
     (F_Pub, F_Extern, F_Airside, F_Variadic, F_Mut,
      F_Volatile, F_Atomic, F_Xlat, F_Reinterpret,
      F_Unit, F_Named, F_Pad, F_Wild, F_Inverted, F_Braces,
      F_Static, F_Return, F_Self, F_Ellipsis, F_Bind, F_Closed, F_Let,
      F_Transparent,
      F_Target,      --  express나 값 있는 break가 겨누는 구성 (§7.7, §7.8)
      F_Paren,       --  괄호로 감쌌다: (e.f)(x)는 메서드 호출이 아니다
      F_Const,       --  N_Static: const 선언 (§4.4)
      F_Local,       --  블록 안에 나온 항목 (§4.1)
      F_Inline,      --  #inline (§4.15)
      F_No_Inline,   --  #no_inline
      F_Symbol,      --  #symbol: 외부 이름은 Symbol_Text (§4.16)
      F_Cellbits,    --  N_Int_Lit: cellbits가 만든 값, 기본 타입 uaddr
      F_Bracketed,   --  N_Param: &[self] 같은 bracketed self (§9.2)
      F_Index);      --  N_Intrinsic: offset의 필드를 번호로 썼다
   type Flag_Set is array (Flag) of Boolean with Pack;
   No_Flags : constant Flag_Set := [others => False];

   type Node is record
      Kind  : Node_Kind := N_None;
      Pos   : Source_Map.Source_Pos;
      Op    : Tokens.Token_Kind := Tokens.T_EOF;
      A     : Node_Id := No_Node;
      B     : Node_Id := No_Node;
      C     : Node_Id := No_Node;
      P     : Node_Id := No_Node;  --  패턴
      D     : Node_Id := No_Node;  --  else의 ident_pat
      List  : List_Id;
      Name  : Idents.Ident := Idents.No_Ident;
      Name2 : Idents.Ident := Idents.No_Ident;
      Text  : Ada.Strings.Unbounded.Unbounded_String;
      Flags : Flag_Set := No_Flags;
      Ty    : Natural := 0;  --  Types.Type_Id
      Sym   : Natural := 0;  --  Symbols.Symbol_Id
      Index : Natural := 0;  --  N_Pat_Field: 필드 번호 (검사가 채운다)
      --  #symbol의 외부 이름 (§4.16)
      Symbol_Text : Ada.Strings.Unbounded.Unbounded_String;
   end record;

   package Node_Vectors is new Ada.Containers.Vectors (Positive, Node);
   package Id_Vectors is new Ada.Containers.Vectors (Positive, Node_Id);

   Nodes : Node_Vectors.Vector;

   --  서브루틴의 with 절 (§4.12): N_Fn → N_With
   package Node_Maps is new Ada.Containers.Ordered_Maps (Node_Id, Node_Id);
   Fn_Withs : Node_Maps.Map;

   --  블록 안의 항목 (§4.1): 단위 수준으로 끌어올리되 이름은 그 블록에서만
   --  보인다. Chain은 항목을 둘러싼 블록들 (바깥쪽부터).
   Local_Items  : Id_Vectors.Vector;
   Open_Blocks  : Id_Vectors.Vector;
   type Chain_Entry is record
      Item  : Node_Id;
      Chain : Id_Vectors.Vector;
   end record;
   package Chain_Vectors is new Ada.Containers.Vectors (Positive, Chain_Entry);
   Chains : Chain_Vectors.Vector;
   function Chain_Of (Item : Node_Id) return Id_Vectors.Vector;

   --  항목을 선언하는 이름공간 (§10.7): 원천 단위(N_Unit)나 N_Module
   Open_Namespaces : Id_Vectors.Vector;
   type Owner_Entry is record
      Item, Space : Node_Id;
   end record;
   package Owner_Vectors is new Ada.Containers.Vectors (Positive, Owner_Entry);
   Owners : Owner_Vectors.Vector;
   function Namespace_Of (Item : Node_Id) return Node_Id;

   function Add (N : Node) return Node_Id;

   function Make_List (Items : Id_Vectors.Vector) return List_Id;
   function Item (L : List_Id; Index : Positive) return Node_Id;

   function Kind (N : Node_Id) return Node_Kind is
     (if N = No_Node then N_None else Nodes (Positive (N)).Kind);

end AST;
