with Host_Asm;
with Ada.Containers.Ordered_Maps;
with Ada.Containers.Ordered_Sets;
with Ada.Containers.Vectors;
with Ada.Numerics.Big_Numbers.Big_Integers;
with Ada.Strings.Fixed;
with Ada.Strings.Unbounded;
with Check;
with Diagnostics;
with ELF;
with Idents;
with Interfaces;
with Evaluator;
with KSA;
with Listing;
with MachO;
with Source_Map;
with Symbols;
with Targets;
with Tokens;
with Types;

package body Emit is

   use AST;
   use Ada.Strings.Unbounded;
   use Instruction_Set;
   use Symbols;
   use Tokens;
   use Types;
   use type Interfaces.Unsigned_64;

   function Img (N : Integer) return String is
     (Ada.Strings.Fixed.Trim (N'Image, Ada.Strings.Left));

   function Get (N : Node_Id) return Node is (Nodes (Positive (N)));
   --  제네릭 인스턴스를 만드는 동안의 치환 (§4.10)
   Cur_Params, Cur_Args : Types.Type_Vectors.Vector;

   --  lowered 본문을 내는 중 (§4.10.2): 타입 매개변수의 값은 크기를 실행
   --  중에 디스크립터에서 얻는 집합체다
   Poly_Mode : Boolean := False;

   function Sub (T : Type_Id) return Type_Id is
     (Types.Substitute (T, Cur_Params, Cur_Args));

   function Raw_Type (N : Node_Id) return Type_Id is
     (Sub (Type_Id (Get (N).Ty)));

   --  &T가 &dyn P로 (§9.6), &[T; N]이 &[T]로 (§8.2.5) decay하는 식: 그
   --  값은 넓은 참조다
   Raw_Node : Node_Id := No_Node;

   function Is_Dyn_Decay (N : Node_Id) return Boolean is
     (Check.Decayed (N) /= 0
      and then ((Types.Is_Dyn_Ref (Type_Id (Check.Decayed (N)))
                 and then not Types.Is_Dyn_Ref (Raw_Type (N)))
                or else (Kind (Type_Id (Check.Decayed (N))) = Ty_Slice
                         and then Kind (Raw_Type (N)) = Ty_Ref)));

   function Type_Of (N : Node_Id) return Type_Id is
     (if N /= Raw_Node and then Is_Dyn_Decay (N)
      then Type_Id (Check.Decayed (N)) else Raw_Type (N));

   --  번역 한계나 미구현 요소를 만나면 생성을 멈춘다
   Stop : exception;

   procedure Unimplemented (N : Node_Id; What : String) with No_Return;

   procedure Unimplemented (N : Node_Id; What : String) is
   begin
      Diagnostics.Unimplemented
        ((if N = No_Node then Source_Map.No_Pos else Get (N).Pos), What);
      raise Stop;
   end Unimplemented;

   ---------------------------------------------------------------------
   --  값의 분류
   --
   --  스칼라는 Temp 하나에 표준형으로 담는다. 집합체는 그 값이 있는
   --  메모리의 주소를 Temp에 담는다. 판별자만 있는 variant(페이로드가
   --  모두 크기 0)는 판별자를 스칼라로 다룬다.

   type Class is (Nothing, Scalar_Class, Aggregate_Class);

   function Scalar_Variant (T : Type_Id) return Boolean is
     (Is_Variant (T) and then Is_Int (KSA.Disc_Type (T))
      and then KSA.Size (T) = KSA.Size (KSA.Disc_Type (T)));

   function Class_Of (T : Type_Id) return Class is
     (case Kind (T) is
        when Ty_Param =>
          (if Poly_Mode and then not Types.Get (T).Dependence
           then Aggregate_Class else Nothing),
        when Ty_Void | Ty_Never | Ty_Error | Ty_Dyn | Ty_Hole | Ty_Value =>
          Nothing,
        when Ty_Ref =>
          (if Types.Is_Dyn_Ref (T) then Aggregate_Class else Scalar_Class),
        when Ty_Int =>
          (if Types.Get (T).Cells > 8 then Aggregate_Class else Scalar_Class),
        when Ty_Float =>
          (if Types.Get (T).Cells > 8 then Aggregate_Class else Scalar_Class),
        when Ty_Fn => Scalar_Class,
        when Ty_Verdict | Ty_Composite =>
          (if Scalar_Variant (T) then Scalar_Class else Aggregate_Class),
        when Ty_Anon | Ty_Array | Ty_Slice => Aggregate_Class);

   function Is_Aggregate (T : Type_Id) return Boolean is
     (Class_Of (T) = Aggregate_Class);

   --  T의 값을 소멸하는 데 할 일이 있는가: with destruct이거나 그런
   --  구성 객체를 둔다 (§8.8.1)
   function Needs_Destroy (T : Type_Id) return Boolean is
   begin
      case Kind (T) is
         when Ty_Composite =>
            if Info (T).Destruct /= 0 then
               return True;
            end if;
            for F of Info (T).Fields loop
               if Needs_Destroy (F.Ty) then
                  return True;
               end if;
            end loop;
            for V of Info (T).Variants loop
               for F of V.Fields loop
                  if Needs_Destroy (F.Ty) then
                     return True;
                  end if;
               end loop;
            end loop;
            return False;
         when Ty_Anon =>
            return (for some P of Types.Get (T).Params => Needs_Destroy (P));
         when Ty_Verdict =>
            return Needs_Destroy (Types.Get (T).Pass)
              or else Needs_Destroy (Types.Get (T).Fail);
         when Ty_Array =>
            return Needs_Destroy (Types.Get (T).Target);
         when Ty_Param =>
            --  lowered 본문: 디스크립터의 소멸 진입점이 정한다
            return Poly_Mode and then not Types.Get (T).Dependence
              and then not Types.Is_Copyable (T);
         when others =>
            return False;
      end case;
   end Needs_Destroy;

   --  객체 식: 바인딩, 필드, 역참조 (투영은 값이다)
   function Object_Expr (N : Node_Id) return Boolean is
     (case Get (N).Kind is
        when N_Name  => True,
        when N_Field => Get (N).Sym /= 0,
        when N_Unary => Get (N).Op = P_Star,
        when others  => False);

   function Shape (N : Node_Id; T : Type_Id) return Scalar is
      R : constant Type_Rec := Types.Get (T);
   begin
      case R.Kind is
         when Ty_Int =>
            if R.Cells > 8 then
               Unimplemented (N, "integers wider than 64 bits on aarch64"
                              & " (§5.3.2)");
            end if;
            return (R.Cells, R.Signed);
         when Ty_Float =>
            if R.Cells > 8 then
               Unimplemented (N, "floating radix point numbers wider than 64"
                              & " bits on aarch64 (§5.4)");
            end if;
            return (R.Cells, False);
         when Ty_Ref | Ty_Fn =>
            return Word;
         when Ty_Verdict | Ty_Composite =>
            if Scalar_Variant (T) then
               return Shape (N, KSA.Disc_Type (T));
            end if;
         when others =>
            null;
      end case;
      Unimplemented (N, "scalar values of type '" & Image (T) & "'");
   end Shape;

   --  contract의 한쪽 변형: 색인과 판별자 값과 페이로드 (§5.6, §7.2)
   function Side_Variant (T : Type_Id; Success : Boolean) return Positive is
   begin
      if Kind (T) = Ty_Verdict then
         return (if Success then 1 else 2);
      end if;
      declare
         C : constant Composite_Info := Info (T);
      begin
         for I in C.Variants.First_Index .. C.Variants.Last_Index loop
            if (C.Variants (I).Wild = C.Inverted) = Success then
               return I;
            end if;
         end loop;
      end;
      return 1;
   end Side_Variant;

   function Variant_Value (T : Type_Id; Index : Positive)
                           return Long_Long_Integer is
     (if Kind (T) = Ty_Verdict then (if Index = 1 then 1 else 0)
      else Types.Variant (T, Index).Value);

   function Payload_Type (T : Type_Id; Index : Positive) return Type_Id is
     (if Kind (T) = Ty_Verdict
      then (if Index = 1 then Types.Get (T).Pass else Types.Get (T).Fail)
      else Types.Variant (T, Index).Fields.First_Element.Ty);

   function Bits (V : Long_Long_Integer) return Interfaces.Unsigned_64 is
     (if V >= 0 then Interfaces.Unsigned_64 (V)
      else Interfaces.Unsigned_64'Last - Interfaces.Unsigned_64 (-(V + 1)));

   ---------------------------------------------------------------------
   --  생성 상태

   type Loop_Labels is record
      Node               : Node_Id;
      Continue_L, Exit_L : Label;
      Depth              : Natural;   --  들어올 때 Live의 길이
      Slot               : Natural := 0;   --  공급한 값을 둘 자리
      Sp                 : Natural := 0;   --  들어올 때 밀어 둔 스택 셀 수
   end record;
   package Loop_Vectors is new Ada.Containers.Vectors (Positive, Loop_Labels);
   package Nat_Vectors is new Ada.Containers.Vectors (Positive, Natural);
   package Slot_Maps is new Ada.Containers.Ordered_Maps (Node_Id, Natural);
   package Nat_Maps is new Ada.Containers.Ordered_Maps (Natural, Natural);
   package Node_Sets is new Ada.Containers.Ordered_Sets (Node_Id);

   Loops        : Loop_Vectors.Vector;
   Frame_Top    : Natural := 0;
   String_Count : Natural := 1;
   Node_Temps   : Slot_Maps.Map;  --  집합체를 만드는 식의 임시 자리
   Arg_Copies   : Slot_Maps.Map;  --  주소로 넘기는 집합체 인자의 복사본
   Scrut_Slots  : Slot_Maps.Map;  --  패턴에 맞출 값(또는 그 주소)의 자리
   Dyn_Temps    : Slot_Maps.Map;  --  dyn으로 decay한 넓은 참조의 자리
   Dyn_Slots    : Slot_Maps.Map;  --  dyn 호출: 넓은 참조, self, 결과 (8씩)
   Result_Slot  : Natural := 0;   --  x8로 받은 반환 자리의 주소를 둘 곳
   --  lowered 본문: 결과는 zone 1의 자리로 (그 주소를 둔 곳)
   Lowered_Body_Mode : Boolean := False;
   Out_Slot          : Natural := 0;
   Flag_Slots   : Nat_Maps.Map;   --  심볼 → 초기화 플래그의 자리
   Live         : Nat_Vectors.Vector;  --  범위 안의 플래그 있는 심볼
   Params_Live  : Nat_Vectors.Vector;  --  플래그 있는 매개변수
   Consumed     : Node_Sets.Set;  --  옮겨 가는 문맥이 허락한 식
   Drop_Temps   : Slot_Maps.Map;  --  버리는 스칼라 값을 소멸할 자리
   --  소멸자가 있는 임시값을 맞추는 구성 (§8.7): 그 값을 담는 숨은 바인딩
   Scrut_Syms   : Slot_Maps.Map;
   --  넓은 정수의 복합 대입 가운데 따로 계산하는 것: 대입 → 그 이항식
   Compound_Bins : Slot_Maps.Map;
   Ret_Slot     : Natural := 0;   --  소멸하는 동안 반환값을 둘 곳
   Raw_Target   : Node_Id := No_Node;
   Callee_Slots : Slot_Maps.Map;  --  포인터를 거친 호출의 피호출 값
   --  express·값 있는 break가 겨누는 구성의 값
   Value_Slots  : Slot_Maps.Map;
   --  문을 담은 구성을 값으로 평가할 때 살아 있는 임시값을 내려 둘 곳
   Spill_Slots  : Slot_Maps.Map;
   Destroy_Types : Types.Type_Vectors.Vector;
   --  부동소수점 나머지 보조 루틴이 필요한 타입 (§6.5.4)
   Frem_Types    : Types.Type_Vectors.Vector;
   --  다형 수 연산 보조 루틴이 필요한 연산 (Token_Kind'Pos)
   package Int_Vectors is new Ada.Containers.Vectors (Positive, Natural);
   Poly_Ops      : Int_Vectors.Vector;

   function Allocate_Slot (Size, Align : Natural) return Natural is
   begin
      Frame_Top := KSA.Round_Up (Frame_Top + Size, Natural'Max (1, Align));
      return Frame_Top;
   end Allocate_Slot;

   --  집합체 자리는 8바이트 단위로 잡아 워드 단위 적재·저장을 허락한다
   --  lowered 본문의 열린 타입 객체: 자리에는 실행 중에 잡은 저장소의
   --  주소를 둔다 (자리 → 타입)
   package Open_Slot_Maps is new Ada.Containers.Ordered_Maps
     (Natural, Type_Id);
   Open_Slots : Open_Slot_Maps.Map;

   --  크기를 실행 중에야 아는 타입 (열린 타입 가운데 참조·서브루틴
   --  포인터가 아닌 것)
   function Dynamic_Size (T : Type_Id) return Boolean is
     (Poly_Mode and then Types.Is_Open (T)
      and then Kind (T) not in Ty_Ref | Ty_Slice | Ty_Fn);

   function Object_Slot (T : Type_Id) return Natural is
   begin
      if Dynamic_Size (T) then
         declare
            S : constant Natural := Allocate_Slot (8, 8);
         begin
            Open_Slots.Include (S, T);
            return S;
         end;
      elsif Is_Aggregate (T) then
         return Allocate_Slot (KSA.Round_Up (KSA.Size (T), 8),
                               Natural'Max (8, KSA.Align (T)));
      end if;
      return Allocate_Slot (KSA.Size (T), KSA.Align (T));
   end Object_Slot;

   ---------------------------------------------------------------------

   procedure Generate
     (Unit       : AST.Node_Id;
      M          : in out Instruction_Set.ISA'Class;
      Convention : Calling.Convention'Class;
      Obj        : in out Sections.Object;
      OK         : out Boolean;
      Helper     : Boolean := False)
   is
      use type Targets.Format_Kind;

      Mach_O : constant Boolean := M.Format = Targets.Format_MachO;

      function Asm_Symbol (Name : String) return String is
        (if Mach_O then MachO.Symbol (Name) else ELF.Symbol (Name));

      function Data_Label (Name : String) return String is
        (if Mach_O then MachO.Private_Symbol (Name)
         else ELF.Private_Symbol (Name));

      --  외부 이름이 없는 정의는 kf_<이름> (아직 내지 않은 것도 같은 이름)
      function Link_Symbol (S : Symbol_Id) return String is
        (Asm_Symbol
           (if Length (Symbols.Get (S).Link_Name) = 0
            then "kf_" & Idents.Image (Symbols.Get (S).Name)
            else To_String (Symbols.Get (S).Link_Name)));

      procedure Check_Temp (N : Node_Id; R : Temp) is
      begin
         if Natural (R) >= M.Max_Temps then
            Diagnostics.Error
              (Get (N).Pos, "translation limit: expression needs more than"
               & M.Max_Temps'Image & " registers");
            raise Stop;
         end if;
      end Check_Temp;

      --  객체 자리의 주소: lowered 본문의 열린 타입 객체면 자리에 둔 주소
      procedure Frame_Addr (Dst : Temp; Slot : Natural) is
      begin
         if Open_Slots.Contains (Slot) then
            M.Load_Frame (Dst, Slot, Word);
         else
            M.Frame_Address (Dst, Slot);
         end if;
      end Frame_Addr;

      --  타입 매개변수 P의 디스크립터 자리 (lowered 본문의 zone 3)
      package Env_Maps is new Ada.Containers.Ordered_Maps (Type_Id, Natural);
      Env_Tyd : Env_Maps.Map;    --  type 디스크립터
      Env_Dep : Env_Maps.Map;    --  의존 매개변수의 값
      package Bound_Slot_Maps is new Ada.Containers.Ordered_Maps
        (Long_Long_Integer, Natural);
      Env_Bound : Bound_Slot_Maps.Map;   --  (매개변수, bound 원소 차례)

      function Bound_Key (P : Type_Id; K : Positive) return Long_Long_Integer
      is (Long_Long_Integer (P) * 1024 + Long_Long_Integer (K));

      --  subject bound (§9.4.2): 주체의 type 디스크립터와 (주체, protocol)의
      --  protocol 디스크립터 자리 (zone 3의 3층)
      Env_Sub_Tyd : Env_Maps.Map;
      Env_Sub_Prd : Bound_Slot_Maps.Map;
      function Sub_Key (T : Type_Id; P : Natural) return Long_Long_Integer
      is (Long_Long_Integer (T) * 2 ** 24 + Long_Long_Integer (P));

      --  lowered 본문의 열린 복합 타입: 진입 때 실행 중에 배치한 결과를 둔
      --  자리 (크기, 정렬, 필드 오프셋들). 차례는 안쪽 타입부터.
      Layout_Slots : Env_Maps.Map;
      Layout_Order : Types.Type_Vectors.Vector;

      function Layout_Fields (T : Type_Id) return Types.Type_Vectors.Vector is
         R : Types.Type_Vectors.Vector;
      begin
         case Kind (T) is
            when Ty_Anon =>
               return Types.Get (T).Params;
            when Ty_Composite =>
               for F of Info (T).Fields loop
                  R.Append (F.Ty);
               end loop;
               return R;
            when Ty_Array =>
               R.Append (Types.Get (T).Target);
               return R;
            when others =>
               return R;
         end case;
      end Layout_Fields;

      procedure Need_Layout (T : Type_Id; At_N : Node_Id) is
      begin
         if not Dynamic_Size (T) or else Kind (T) = Ty_Param
           or else Layout_Slots.Contains (T)
         then
            return;
         elsif not (Kind (T) in Ty_Anon | Ty_Array
                    or else (Kind (T) = Ty_Composite
                             and then not Is_Variant (T)
                             and then Info (T).Pack = 0
                             and then Info (T).Min_Align = 0))
         then
            Unimplemented (At_N, "values of " & Types.Image (T)
                           & " in a lowered body (§4.10.2)");
         elsif Kind (T) = Ty_Composite and then Info (T).Destruct /= 0 then
            Unimplemented (At_N, "values of " & Types.Image (T)
                           & ", which declares with destruct, in a lowered"
                           & " body");
         end if;
         for F of Layout_Fields (T) loop
            Need_Layout (F, At_N);
         end loop;
         Layout_Slots.Include
           (T, Allocate_Slot
                 (8 * (3 + (if Kind (T) = Ty_Array then 0
                            else Natural (Layout_Fields (T).Length))), 8));
         Layout_Order.Append (T);
      end Need_Layout;

      procedure Align_Into (T : Type_Id; R : Temp; At_N : Node_Id) is
      begin
         if not Dynamic_Size (T) then
            M.Load_Immediate
              (R, Interfaces.Unsigned_64 (Natural'Max (1, KSA.Align (T))));
         elsif Kind (T) = Ty_Param and then Env_Tyd.Contains (T) then
            M.Load_Frame (R, Env_Tyd (T), Word);
            M.Load_Field (R, R, 8, Word);
         elsif Layout_Slots.Contains (T) then
            M.Load_Frame (R, Layout_Slots (T) - 8, Word);
         else
            Unimplemented (At_N, "the alignment of " & Types.Image (T)
                           & " in a lowered body (§4.10.2)");
         end if;
      end Align_Into;

      --  열린 복합 타입 T의 필드 I의 오프셋을 R에
      procedure Field_Off_Into (T : Type_Id; I : Positive; R : Temp) is
      begin
         if Layout_Slots.Contains (T) then
            M.Load_Frame (R, Layout_Slots (T) - 8 * (1 + I), Word);
         else
            M.Load_Immediate
              (R, Interfaces.Unsigned_64 (KSA.Field_Offset (T, I)));
         end if;
      end Field_Off_Into;

      --  T의 크기를 R에 (열린 타입이면 디스크립터에서)
      procedure Size_Into (T : Type_Id; R : Temp; At_N : Node_Id) is
      begin
         if not Dynamic_Size (T) then
            M.Load_Immediate (R, Interfaces.Unsigned_64 (KSA.Size (T)));
         elsif Kind (T) = Ty_Param and then Env_Tyd.Contains (T) then
            M.Load_Frame (R, Env_Tyd (T), Word);
            M.Load_Field (R, R, 0, Word);
         elsif Layout_Slots.Contains (T) then
            M.Load_Frame (R, Layout_Slots (T), Word);
         else
            Unimplemented (At_N, "the size of " & Types.Image (T)
                           & " in a lowered body (§4.10.2)");
         end if;
      end Size_Into;

      --  Src의 T 값을 Dst로 (열린 타입이면 실행 중의 크기로)
      procedure Copy_Of (Dst, Src : Temp; T : Type_Id) is
      begin
         if Dynamic_Size (T) then
            declare
               Spare : constant Temp := Temp'Max (Dst, Src) + 1;
            begin
               Size_Into (T, Spare, No_Node);
               M.Copy_Memory_Dynamic (Dst, Src, Spare);
            end;
         else
            M.Copy_Memory (Dst, Src, KSA.Size (T));
         end if;
      end Copy_Of;

      function Slot_Of (N : Node_Id) return Natural is
        (Symbols.Get (Symbol_Id (Get (N).Sym)).Slot);

      --  static 바인딩을 가리키는 이름 (§4.5)
      function Is_Static (N : Node_Id) return Boolean is
        (Get (N).Kind = N_Name and then Get (N).Sym /= 0
         and then Symbols.Get (Symbol_Id (Get (N).Sym)).Kind = Sym_Static);

      --  외부 이름이 있으면 그것 (§4.2.2, §4.16)
      --  pub static은 다른 번역 단위가 #extern으로 가리킬 수 있게 외부
      --  심볼 ks_이름으로 (KCSS §6.2)
      function Pub_Static (Sym : Natural) return Boolean is
        (Symbols.Get (Symbol_Id (Sym)).Decl /= 0
         and then Get (Node_Id (Symbols.Get (Symbol_Id (Sym)).Decl)).Kind
                  = N_Static
         and then Get (Node_Id (Symbols.Get (Symbol_Id (Sym)).Decl)).Flags
                    (F_Pub)
         and then not Get (Node_Id (Symbols.Get (Symbol_Id (Sym)).Decl))
                        .Flags (F_Const));

      function Static_Label (Sym : Natural) return String is
        (if Length (Symbols.Get (Symbol_Id (Sym)).Link_Name) > 0
         then Asm_Symbol (To_String (Symbols.Get (Symbol_Id (Sym)).Link_Name))
         elsif Pub_Static (Sym)
         then Asm_Symbol ("ks_" & Idents.Image (Symbols.Get
                                                  (Symbol_Id (Sym)).Name))
         else Data_Label ("kstatic" & Img (Sym)));

      --  이름이 가리키는 permanent object: (T impl P)::c에서 T가 열린
      --  타입이면 인스턴스의 구체 타입이 implant한 상수 (§9.3)
      function Static_Of (N : Node_Id) return Natural is
         S : constant Symbol_Id := Symbol_Id (Get (N).Sym);
      begin
         if Check.Is_Proto_Const (S) and then Check.Qual_Self (N) /= No_Type
         then
            return Natural (Check.Impl_Method (S, Sub (Check.Qual_Self (N))));
         end if;
         return Natural (S);
      end Static_Of;

      procedure Static_Address (R : Temp; Sym : Natural);
      procedure Bound_Desc (A : Type_Id; Code : Integer; Dst : Temp;
                            At_N : Node_Id);

      --  이름 N이 가리키는 permanent object의 주소. lowered 본문의
      --  (T impl P)::c에서 T가 열려 있으면 받은 protocol 디스크립터의
      --  zone 3 칸이 그 주소다 (§9.5.3, §9.5.4).
      procedure Static_Object_Address (N : Node_Id; R : Temp) is
         S : constant Symbol_Id := Symbol_Id (Get (N).Sym);
      begin
         if Poly_Mode and then Check.Is_Proto_Const (S)
           and then Check.Qual_Self (N) /= No_Type
           and then Types.Is_Open (Sub (Check.Qual_Self (N)))
         then
            declare
               P  : constant Natural := Check.Owner_Of (S);
               Cs : constant Types.Type_Vectors.Vector := Check.Consts_Of (P);
               K  : Natural := 0;
            begin
               for J in 1 .. Natural (Cs.Length) loop
                  if Symbol_Id (Cs.Element (J)) = S then
                     K := J - 1;
                  end if;
               end loop;
               Bound_Desc (Sub (Check.Qual_Self (N)), P, R, N);
               M.Load_Field
                 (R, R, 8 * (Natural (Check.Supers_Of (P).Length)
                             + Natural (Check.Items_Of (P).Length) + K),
                  Word);
            end;
            return;
         end if;
         Static_Address (R, Static_Of (N));
      end Static_Object_Address;

      --  static 바인딩의 주소: 가져온 것이면 GOT에서 (§10.5)
      procedure Static_Address (R : Temp; Sym : Natural) is
      begin
         if Symbols.Get (Symbol_Id (Sym)).Imported then
            if Helper then
               --  번역 시점 평가가 닿으면 안 된다 (§10.5)
               M.Call (Asm_Symbol ("kxe_forbidden"));
            end if;
            M.Import_Data_Address (R, Static_Label (Sym));
         else
            M.Data_Address (R, Static_Label (Sym));
         end if;
      end Static_Address;

      function Static_Global (Sym : Natural) return Boolean is
        (Sym /= 0
         and then (Length (Symbols.Get (Symbol_Id (Sym)).Link_Name) > 0
                   or else Pub_Static (Sym)));

      --  번역 시점 평가의 뿌리가 담기는 곳 (§6.11)
      function Root_Label (N : Node_Id) return String is
        (if Kind (N) = N_Static and then Get (N).Sym /= 0
         then Static_Label (Get (N).Sym)
         else Data_Label ("kroot" & Img (Natural (N))));

      procedure Bind_Slot (Sym : Natural; T : Type_Id) is
         S : Symbol := Symbols.Get (Symbol_Id (Sym));
      begin
         S.Slot := Object_Slot (T);
         Symbols.Table.Replace_Element (Positive (Sym), S);
      end Bind_Slot;

      --  dyn을 거친 제네릭 메서드 호출 (§9.5.4)
      function Is_Dyn_Generic_Call (N : Node_Id) return Boolean is
         Rec : constant Node := Get (N);
      begin
         if Kind (Rec.A) /= N_Name or else Get (Rec.A).Sym = 0
           or else not Check.Is_Protocol_Method
                         (Symbol_Id (Get (Rec.A).Sym))
         then
            return False;
         end if;
         declare
            A : constant Types.Type_Vectors.Vector :=
              Check.Instance_Args (N);
         begin
            return not A.Is_Empty
              and then Kind (Sub (A.First_Element)) = Ty_Dyn
              ;
         end;
      end Is_Dyn_Generic_Call;

      ------------------------------------------------------------------
      --  lowered 호출 (§4.10.2): 제네릭 서브루틴 포인터를 거친 호출과,
      --  lowered 본문 안에서 열린 타입 인자로 부르는 제네릭·protocol 호출

      Lowered_Slots : Slot_Maps.Map;   --  호출 → 결과와 인자 칸
      Wide_Scratch  : Slot_Maps.Map;   --  넓은 정수 연산의 보조 자리
      Instruct_Slots : Slot_Maps.Map;  --  instruct의 in 값
      Lowered_Args  : Slot_Maps.Map;   --  인자 → 그 값을 둘 자리

      --  zone 3의 값 열: 매개변수마다 (type 디스크립터, bound 원소마다
      --  디스크립터), 의존 매개변수는 그 값
      function Zone3_Count (Gens : Types.Type_Vectors.Vector) return Natural is
         C : Natural := 0;
      begin
         for G of Gens loop
            C := C + (if Types.Is_Dep (G) then 1
                      else 1 + Check.Bound_Elements (G)'Length);
         end loop;
         return C;
      end Zone3_Count;

      function Callee_Sym (N : Node_Id) return Symbol_Id is
        (if Kind (Get (N).A) = N_Name then Symbol_Id (Get (Get (N).A).Sym)
         else No_Symbol);

      function Direct_Call (N : Node_Id) return Boolean is
        (Callee_Sym (N) /= No_Symbol
         and then Symbols.Get (Callee_Sym (N)).Kind = Sym_Fn);

      function Is_Lowered_Call (N : Node_Id) return Boolean is
         Raw : constant Type_Rec := Types.Get (Raw_Type (Get (N).A));
      begin
         if Raw.Kind /= Ty_Fn or else Raw.Generics.Is_Empty then
            return False;
         elsif Is_Dyn_Generic_Call (N) then
            return True;
         elsif Direct_Call (N) and then Symbols.Get (Callee_Sym (N)).Imported
         then
            return True;   --  #extern의 제네릭: 그 lowered 진입점
         elsif not Direct_Call (N) then
            return True;   --  제네릭 서브루틴 포인터
         elsif Poly_Mode then
            return (for some A of Check.Instance_Args (N) =>
                      Types.Is_Open (A));
         end if;
         return False;
      end Is_Lowered_Call;

      --  인자 I를 저장소의 주소로 넘기는가: 선언한 매개변수 타입이 그
      --  서브루틴의 매개변수를 쓴다 (zone 2)
      --  선언한 시그니처의 매개변수 (직접 부르면 그 서브루틴의 것, 포인터면
      --  포인터 타입의 것): zone 2의 꼴은 이것이 정한다
      --  protocol 항목 S(인스턴스의 것일 수 있다)를 선언한 protocol 본문의
      --  서브루틴: 디스크립터 칸의 꼴은 protocol이 선언한 대로다 (§9.5.4)
      function Template_Item (S : Symbol_Id) return Symbol_Id is
         D : constant Natural := Symbols.Get (S).Decl;
      begin
         if D /= 0 and then Get (Node_Id (D)).Kind = N_Fn
           and then Get (Node_Id (D)).Sym /= 0
         then
            return Symbol_Id (Get (Node_Id (D)).Sym);
         end if;
         return S;
      end Template_Item;

      function Is_Proto_Call (N : Node_Id) return Boolean is
        (Direct_Call (N) and then Check.Is_Protocol_Method (Callee_Sym (N)));

      --  zone 3의 4층: 둘러싼 protocol의 제네릭 매개변수와 그 인자
      function Proto_Level (N : Node_Id) return Types.Type_Vectors.Vector is
        (if Is_Proto_Call (N) then Check.Proto_Gens (Callee_Sym (N))
         else Types.Type_Vectors.Empty_Vector);
      function Proto_Level_Args (N : Node_Id)
                                 return Types.Type_Vectors.Vector is
        (if Is_Proto_Call (N) then Check.Proto_Args (Callee_Sym (N))
         else Types.Type_Vectors.Empty_Vector);

      --  부르는 서브루틴의 subject bound 수 (zone 3의 3층, 칸은 둘씩)
      function Subject_Count (N : Node_Id) return Natural is
      begin
         if not Direct_Call (N) then
            return Natural (Types.Get (Raw_Type (Get (N).A)).Subjects.Length)
              / 2;
         end if;
         declare
            S : constant Symbol_Id :=
              (if Is_Proto_Call (N) then Template_Item (Callee_Sym (N))
               else Callee_Sym (N));
         begin
            return (if Symbols.Get (S).Decl = 0 then 0
                    else Natural (Check.Subjects_Of
                                    (Node_Id (Symbols.Get (S).Decl)).Length));
         end;
      end Subject_Count;

      function Declared_Params (N : Node_Id) return Types.Type_Vectors.Vector
      is
      begin
         if Is_Proto_Call (N) then
            return Types.Get
              (Type_Id (Symbols.Get (Template_Item (Callee_Sym (N))).Ty))
              .Params;
         elsif Direct_Call (N) then
            return Types.Get (Type_Id (Symbols.Get (Callee_Sym (N)).Ty))
                     .Params;
         end if;
         return Types.Get (Raw_Type (Get (N).A)).Params;
      end Declared_Params;

      function Lowered_By_Reference (N : Node_Id; I : Positive)
                                     return Boolean
      is
         Ps : constant Types.Type_Vectors.Vector := Declared_Params (N);
      begin
         return I <= Natural (Ps.Length) and then Types.Is_Open (Ps (I));
      end Lowered_By_Reference;

      function Base_Op (Op : Token_Kind) return Token_Kind is
        (case Op is
           when P_Plus_Eq       => P_Plus,
           when P_Minus_Eq      => P_Minus,
           when P_Star_Eq       => P_Star,
           when P_Slash_Eq      => P_Slash,
           when P_Percent_Eq    => P_Percent,
           when P_Amp_Eq        => P_Amp,
           when P_Pipe_Eq       => P_Pipe,
           when P_Caret_Eq      => P_Caret,
           when P_Shl_Eq        => P_Shl,
           when P_Shr_Eq        => P_Shr,
           when P_Plus_Pipe_Eq  => P_Plus_Pipe,
           when P_Minus_Pipe_Eq => P_Minus_Pipe,
           when P_Star_Pipe_Eq  => P_Star_Pipe,
           when P_Slash_Pipe_Eq => P_Slash_Pipe,
           when others          => Op);

      --  모든 정수·부동소수점 타입에서 정확한 정수 리터럴 (0 .. 127)
      function Small_Open_Literal (N : Node_Id) return Boolean is
        (Kind (N) = N_Int_Lit and then Get (N).A = No_Node
         and then Ada.Numerics.Big_Numbers.Big_Integers.">="
                    (Check.Int_Value (N),
                     Ada.Numerics.Big_Numbers.Big_Integers.To_Big_Integer (0))
         and then Ada.Numerics.Big_Numbers.Big_Integers."<="
                    (Check.Int_Value (N),
                     Ada.Numerics.Big_Numbers.Big_Integers.To_Big_Integer
                       (127)));

      --  소멸자가 있는 임시값을 맞추면 그 값을 숨은 바인딩에 둔다: 갈래가
      --  가져가거나, 구성을 떠날 때(return·break 포함) 소멸한다 (§8.7)
      procedure Hidden_Scrutinee (E : Node_Id) is
      begin
         if E /= No_Node and then Needs_Destroy (Type_Of (E))
           and then not Object_Expr (E)
         then
            declare
               S : Symbol;
               X : Symbol_Id;
            begin
               S.Kind := Sym_Local;
               S.Name := Idents.Intern ("scrutinee");
               S.Ty := Natural (Type_Of (E));
               X := Symbols.Add (S);
               Bind_Slot (Natural (X), Type_Of (E));
               Flag_Slots.Include (Natural (X), Allocate_Slot (8, 8));
               Scrut_Syms.Include (E, Natural (X));
            end;
         end if;
      end Hidden_Scrutinee;

      --  함수 본문의 let과 집합체 임시값에 프레임 자리를 준다
      procedure Allocate_Frame (N : Node_Id) is
      begin
         if N = No_Node then
            return;
         end if;
         declare
            R : constant Node := Get (N);
         begin
            case R.Kind is
               when Type_Node =>
                  return;
               when N_Let =>
                  if R.P = No_Node then
                     Bind_Slot (R.Sym, Type_Of (N));
                     if Needs_Destroy (Type_Of (N)) then
                        Flag_Slots.Include (R.Sym, Allocate_Slot (8, 8));
                     end if;
                  else
                     Scrut_Slots.Include (N, Allocate_Slot (8, 8));
                     Hidden_Scrutinee (R.B);
                  end if;
               when N_Pat_Ident | N_Pat_Bind | N_Pat_Field =>
                  if R.Sym /= 0
                    and then (R.Kind /= N_Pat_Field or else R.Flags (F_Bind))
                    and then Symbols.Get (Symbol_Id (R.Sym)).Decl = Natural (N)
                  then
                     if Needs_Destroy
                          (Sub (Type_Id (Symbols.Get
                                           (Symbol_Id (R.Sym)).Ty)))
                     then
                        --  맞춤이 그 부분을 가져간다 (§8.7)
                        Flag_Slots.Include (R.Sym, Allocate_Slot (8, 8));
                     end if;
                     Bind_Slot (R.Sym,
                                Sub (Type_Id (Symbols.Get
                                                (Symbol_Id (R.Sym)).Ty)));
                  end if;
               when N_Match =>
                  Scrut_Slots.Include (N, Allocate_Slot (8, 8));
                  if Is_Aggregate (Type_Of (N)) then
                     Node_Temps.Include (N, Object_Slot (Type_Of (N)));
                  end if;
                  Hidden_Scrutinee (R.A);
               when N_While =>
                  if R.P /= No_Node or else R.D /= No_Node then
                     Scrut_Slots.Include (N, Allocate_Slot (8, 8));
                  end if;
               when N_Construct | N_Anon | N_Wild_Construct | N_Call
                  | N_Array_Con | N_Repeat | N_Cas =>
                  if Needs_Destroy (Type_Of (N))
                    and then not Is_Aggregate (Type_Of (N))
                  then
                     Drop_Temps.Include (N, Allocate_Slot (8, 8));
                  end if;
                  if Dynamic_Size (Type_Of (N)) then
                     Node_Temps.Include (N, Object_Slot (Type_Of (N)));
                  elsif Is_Aggregate (Type_Of (N)) then
                     Node_Temps.Include
                       (N, Allocate_Slot
                          (KSA.Round_Up (Natural'Max (KSA.Size (Type_Of (N)),
                                                      16), 8),
                           Natural'Max (8, KSA.Align (Type_Of (N)))));
                  end if;
                  if R.Kind = N_Call and then Is_Lowered_Call (N) then
                     --  lowered 호출: 결과 자리, 인자마다 한 칸, 열린
                     --  매개변수의 값을 둘 자리 (§4.10.2)
                     Lowered_Slots.Include
                       (N, Allocate_Slot
                          (8 * (R.List.Count + 1
                                + Zone3_Count (Types.Get (Raw_Type (R.A))
                                                 .Generics)
                                + Zone3_Count (Proto_Level (N))
                                + 2 * Subject_Count (N)), 8));
                     for I in 1 .. R.List.Count loop
                        if Lowered_By_Reference (N, I)
                          or else Is_Aggregate (Type_Of (Item (R.List, I)))
                        then
                           --  열린 매개변수의 값, 닫힌 집합체 인자의 복사본
                           Lowered_Args.Include
                             (Item (R.List, I),
                              Object_Slot (Type_Of (Item (R.List, I))));
                        end if;
                     end loop;
                  end if;
               when N_Cast =>
                  if Kind (Type_Of (N)) in Ty_Int | Ty_Float
                    and then Types.Get (Type_Of (N)).Cells > 8
                    and then not R.Flags (F_Reinterpret)
                  then
                     Node_Temps.Include (N, Object_Slot (Type_Of (N)));
                  elsif Poly_Mode and then not R.Flags (F_Reinterpret)
                    and then (Types.Is_Open (Type_Of (N))
                              or else Types.Is_Open (Type_Of (R.A)))
                  then
                     --  다형 수 변환: 결과와 (닫힌) 원천 값의 자리
                     Node_Temps.Include (N, Object_Slot (Type_Of (N)));
                     if not Types.Is_Open (Type_Of (R.A)) then
                        Lowered_Args.Include (N, Object_Slot (Type_Of (R.A)));
                     end if;
                  elsif R.Flags (F_Reinterpret)
                    and then Is_Aggregate (Type_Of (N))
                  then
                     Node_Temps.Include (N, Object_Slot (Type_Of (N)));
                  end if;
               when N_Int_Lit | N_Char_Lit | N_Float_Lit | N_Intrinsic =>
                  if Is_Aggregate (Type_Of (N)) then
                     Node_Temps.Include (N, Object_Slot (Type_Of (N)));
                  end if;
                  if Poly_Mode and then R.Kind = N_Int_Lit
                    and then Types.Is_Open (Type_Of (N))
                  then
                     --  열린 수 타입의 작은 리터럴: si1 값을 kpoly_cast로
                     Lowered_Args.Include (N, Allocate_Slot (8, 8));
                  end if;
               when N_Instruct_Item =>
                  if R.A /= No_Node then
                     Instruct_Slots.Include (N, Allocate_Slot (8, 8));
                  end if;
               when N_Assign =>
                  if Kind (Type_Of (R.A)) = Ty_Int
                    and then Types.Get (Type_Of (R.A)).Cells > 8
                    and then R.Op /= P_Eq
                  then
                     Node_Temps.Include (N, Object_Slot (Type_Of (R.A)));
                     Wide_Scratch.Include (N, Object_Slot (Type_Of (R.A)));
                     if Base_Op (R.Op) not in P_Plus | P_Minus | P_Star
                                             | P_Slash | P_Percent | P_Amp
                                             | P_Pipe | P_Caret
                     then
                        --  a op= b를 a op b로 계산해 옮긴다
                        declare
                           B : Node := R;
                           X : Node_Id;
                        begin
                           B.Kind := N_Binary;
                           B.Op := Base_Op (R.Op);
                           B.Ty := Get (R.A).Ty;
                           X := Add (B);
                           Compound_Bins.Include (N, Natural (X));
                           Node_Temps.Include (X, Object_Slot (Type_Of (R.A)));
                           Wide_Scratch.Include
                             (X, Object_Slot (Type_Of (R.A)));
                        end;
                     end if;
                  end if;
               when N_Binary =>
                  if R.A /= No_Node and then Kind (Type_Of (R.A)) = Ty_Int
                    and then Types.Get (Type_Of (R.A)).Cells > 8
                    and then R.Op in P_Slash | P_Percent | P_Shl | P_Shr
                                   | P_Slash_Eq | P_Percent_Eq
                  then
                     Wide_Scratch.Include (N, Object_Slot (Type_Of (R.A)));
                  end if;
                  if Dynamic_Size (Type_Of (N)) then
                     Node_Temps.Include (N, Object_Slot (Type_Of (N)));
                  elsif Is_Aggregate (Type_Of (N)) then
                     Node_Temps.Include
                       (N, Allocate_Slot (Natural'Max (KSA.Size (Type_Of (N)),
                                                       16), 8));
                  end if;
               when N_Unwritten =>
                  --  한 번도 쓰지 않은 자리 (§6.2.7)
                  if Class_Of (Type_Of (N)) /= Nothing then
                     Node_Temps.Include (N, Object_Slot (Type_Of (N)));
                  end if;
               when N_If =>
                  if Is_Aggregate (Type_Of (N)) then
                     Node_Temps.Include (N, Object_Slot (Type_Of (N)));
                  end if;
                  if R.Flags (F_Let) or else R.P /= No_Node
                    or else R.D /= No_Node
                  then
                     Scrut_Slots.Include (N, Allocate_Slot (8, 8));
                     Hidden_Scrutinee (R.A);
                  end if;
               when N_Unary =>
                  if R.Op = P_Minus
                    and then Kind (Type_Of (N)) in Ty_Int | Ty_Float
                    and then Types.Get (Type_Of (N)).Cells > 8
                  then
                     Node_Temps.Include (N, Object_Slot (Type_Of (N)));
                  elsif R.Op = P_Bang and then Is_Aggregate (Type_Of (N)) then
                     Node_Temps.Include (N, Object_Slot (Type_Of (N)));
                  elsif R.Op in P_Amp | P_Dollar | P_Percent
                    and then not Object_Expr (R.A)
                    and then Class_Of (Type_Of (R.A)) = Scalar_Class
                  then
                     --  값 식을 가리키는 참조: 임시 객체 (§6.4.4)
                     Node_Temps.Include (N, Object_Slot (Type_Of (R.A)));
                  end if;
               when others =>
                  null;
            end case;

            if Is_Dyn_Decay (N) then
               Dyn_Temps.Include
                 (N, Allocate_Slot (KSA.Size (Type_Of (N)), 8));
            end if;
            if (R.Flags (F_Target) or else R.Kind in N_While | N_Loop)
              and then Class_Of (Type_Of (N)) /= Nothing
            then
               Value_Slots.Include (N, Object_Slot (Type_Of (N)));
            end if;
            if (R.Kind = N_Binary
                and then (Is_Float (Type_Of (N))
                          or else (R.A /= No_Node
                                   and then Is_Float (Type_Of (R.A)))))
              or else (R.Kind = N_Cast and then Is_Float (Type_Of (R.A)))
              or else (R.Kind = N_Cast and then Is_Float (Type_Of (N)))
            then
               --  부동소수점 연산은 임시값을 여럿 쓴다: Temp 0에서
               Spill_Slots.Include (N, Allocate_Slot (8 * M.Max_Temps, 8));
            elsif Class_Of (Type_Of (N)) /= Nothing
              and then (R.Kind in N_Block | N_Airside | N_While | N_Loop
                        or else (R.Kind in N_If | N_Match
                                 and then (R.Flags (F_Target)
                                           or else Kind (R.B) = N_Block
                                           or else R.Kind = N_Match)))
            then
               Spill_Slots.Include (N, Allocate_Slot (8 * M.Max_Temps, 8));
            end if;
            if R.Kind = N_Call
              and then not (Kind (R.A) = N_Name and then Get (R.A).Sym /= 0
                            and then Symbols.Get (Symbol_Id (Get (R.A).Sym))
                                       .Kind = Sym_Fn)
            then
               Callee_Slots.Include (N, Allocate_Slot (8, 8));
            end if;
            if R.Kind = N_Call and then Is_Dyn_Generic_Call (N) then
               Dyn_Slots.Include (N, Allocate_Slot (8, 8));
            end if;
            if R.Kind = N_Call then
               for I in 1 .. R.List.Count loop
                  declare
                     Arg : constant Node_Id := Item (R.List, I);
                  begin
                     if Is_Aggregate (Type_Of (Arg))
                       and then KSA.Size (Type_Of (Arg)) > 16
                     then
                        Arg_Copies.Include (Arg, Object_Slot (Type_Of (Arg)));
                     end if;
                  end;
               end loop;
            end if;

            Allocate_Frame (R.A);
            Allocate_Frame (R.B);
            Allocate_Frame (R.C);
            Allocate_Frame (R.P);
            Allocate_Frame (R.D);
            for I in 1 .. R.List.Count loop
               Allocate_Frame (Item (R.List, I));
            end loop;
         end;
      end Allocate_Frame;

      function Find_Loop (Target : Node_Id) return Loop_Labels is
      begin
         for L of Loops loop
            if L.Node = Target then
               return L;
            end if;
         end loop;
         raise Program_Error;
      end Find_Loop;

      procedure Value (N : Node_Id; R : Temp);
      procedure Gen_Instruct (N : Node_Id);
      procedure Effect (N : Node_Id);
      procedure Branch
        (N : Node_Id; Target : Label; When_Pass : Boolean; R : Temp := 0);

      function Comparison (Op : Token_Kind; Signed : Boolean)
                           return Condition is
        (case Op is
           when P_Eq_Eq => Eq,
           when P_Ne    => Ne,
           when P_Lt    => (if Signed then Lt else Lo),
           when P_Le    => (if Signed then Le else Ls),
           when P_Gt    => (if Signed then Gt else Hi),
           when others  => (if Signed then Ge else Hs));

      function Arith_Of (Op : Token_Kind) return Arith_Op is
        (case Op is
           when P_Plus | P_Plus_Eq       => Add,
           when P_Minus | P_Minus_Eq     => Sub,
           when P_Star | P_Star_Eq       => Mul,
           when P_Slash | P_Slash_Eq     => Div,
           when P_Percent | P_Percent_Eq => Remainder,
           when P_Amp | P_Amp_Eq         => Bit_And,
           when P_Pipe | P_Pipe_Eq       => Bit_Or,
           when others                   => Bit_Xor);

      ------------------------------------------------------------------
      --  부동소수점 (§5.4, §6.5.4, §6.9)
      --
      --  값은 Temp에 비트로 둔다. 연산할 때만 SIMD 레지스터로 옮긴다.
      --  fe8s7은 이 기계에 연산이 없으므로 fe8s23을 거친다: fe8s23의
      --  유효숫자 24비트는 2 · 8 + 2 이상이라 두 번의 반올림이 결과를
      --  바꾸지 않는다.

      function U64 (V : Natural) return Interfaces.Unsigned_64 is
        (Interfaces.Unsigned_64 (V));

      --  AAPCS64의 HFA: 같은 부동소수점 타입 1–4개로만 된 집합체. 이것은
      --  부동소수점 레지스터로 넘겨야 하는데 아직 하지 않는다.
      function Is_HFA (T : Type_Id) return Boolean is
         Elem  : Type_Id := No_Type;
         Count : Natural := 0;
         Bad   : Boolean := False;

         procedure Walk (X : Type_Id) is
         begin
            case Kind (X) is
               when Ty_Float =>
                  if Types.Get (X).Cells > 8 then
                     --  binary128은 일반 레지스터 두 개로 (Apple의 C에는
                     --  binary128이 없다)
                     Bad := True;
                  elsif Elem = No_Type then
                     Elem := X;
                  elsif Elem /= X then
                     Bad := True;
                  end if;
                  Count := Count + 1;
               when Ty_Anon =>
                  for P of Types.Get (X).Params loop
                     Walk (P);
                  end loop;
               when Ty_Array =>
                  for I in 1 .. Types.Get (X).Length loop
                     Walk (Types.Get (X).Target);
                  end loop;
               when Ty_Composite =>
                  if Is_Variant (X) then
                     Bad := True;
                  else
                     for F of Info (X).Fields loop
                        Walk (F.Ty);
                     end loop;
                  end if;
               when others =>
                  Bad := True;
            end case;
         end Walk;
      begin
         if not Is_Aggregate (T) then
            return False;
         end if;
         Walk (T);
         return not Bad and then Count in 1 .. 4;
      end Is_HFA;

      --  이 기계의 부동소수점 명령 폭 (fe8s7이면 0)
      function Fp_Bits (T : Type_Id) return Natural is
        (if Types.Get (T).Exp_Bits = 8 and then Types.Get (T).Sig_Bits = 7
         then 0 else 8 * Types.Get (T).Cells);

      --  인자·결과 레지스터에서의 폭 (fe8s7은 h 레지스터, AAPCS64)
      function Reg_Bits (T : Type_Id) return Positive is
        (if Fp_Bits (T) = 0 then 16 else Fp_Bits (T));

      --  homogeneous floating-point aggregate (AAPCS64 §5.9.5): 원소 타입과
      --  수. 부동소수점 레지스터로 넘기지 않는 규약이면 0.
      function Hfa_Elem (T : Type_Id) return Type_Id is
         R : Type_Id := No_Type;

         procedure Walk (X : Type_Id) is
         begin
            case Kind (X) is
               when Ty_Float =>
                  R := X;
               when Ty_Anon =>
                  Walk (Types.Get (X).Params.First_Element);
               when Ty_Array =>
                  Walk (Types.Get (X).Target);
               when Ty_Composite =>
                  Walk (Info (X).Fields.First_Element.Ty);
               when others =>
                  null;
            end case;
         end Walk;
      begin
         Walk (T);
         return R;
      end Hfa_Elem;

      function Hfa_Count (T : Type_Id) return Natural is
        (if Convention.Hard_Float and then Is_HFA (T)
         then KSA.Size (T) / KSA.Size (Hfa_Elem (T)) else 0);

      --  고정 매개변수 하나의 ABI 꼴: lowered signature의 %void와 디스크립터는
      --  Word, 닫힌 타입은 그 타입 그대로 (§4.10.2 zone 2)
      Word_Arg : constant Calling.Arg_Info :=
        (Size => 8, Variadic => False, Aggregate => False, Float => False,
         Hfa => 0, Align16 => False);

      function Abi_Of (T : Type_Id) return Calling.Arg_Info is
        (if Class_Of (T) = Nothing then Word_Arg
         else (Size      => (if Class_Of (T) = Scalar_Class
                             then Shape (No_Node, T).Size else KSA.Size (T)),
               Variadic  => False,
               Aggregate => Is_Aggregate (T),
               Float     => Is_Float (T) and then not Is_Aggregate (T)
                            and then Convention.Hard_Float,
               Hfa       => Hfa_Count (T),
               Align16   => Is_Aggregate (T) and then KSA.Align (T) >= 16));

      --  닫힌 타입 T의 값(스칼라면 Src의 값, 집합체면 Src가 가리키는 곳)을
      --  고정 인자 자리 L에 (Spare는 쓰는 Temp)
      procedure Put_Fixed_Arg (L : Calling.Location; T : Type_Id;
                               Src, Spare : Temp) is
      begin
         if Is_Aggregate (T) and then L.By_Reference then
            --  Src는 이미 복사본이다
            case L.Kind is
               when Calling.In_Register => M.Move_To_Argument (L.Index, Src);
               when Calling.On_Stack => M.Store_Outgoing (Src, L.Offset, Word);
            end case;
         elsif Is_Aggregate (T) and then L.Fp then
            for K in 0 .. L.Count - 1 loop
               M.Load_Field (Spare, Src, K * KSA.Size (Hfa_Elem (T)),
                             Shape (No_Node, Hfa_Elem (T)));
               M.Move_To_Fp_Argument
                 (L.Index + K, Spare, Reg_Bits (Hfa_Elem (T)));
            end loop;
         elsif Is_Aggregate (T) then
            case L.Kind is
               when Calling.In_Register =>
                  for K in 0 .. L.Count - 1 loop
                     M.Load_Bytes (Spare, Src, 8 * K,
                                   Natural'Min (8, KSA.Size (T) - 8 * K));
                     M.Move_To_Argument (L.Index + K, Spare);
                  end loop;
               when Calling.On_Stack =>
                  M.Stack_Address (Spare, L.Offset);
                  M.Copy_Memory (Spare, Src, KSA.Size (T));
            end case;
         elsif Class_Of (T) = Scalar_Class then
            case L.Kind is
               when Calling.On_Stack =>
                  M.Store_Outgoing (Src, L.Offset, Shape (No_Node, T));
               when Calling.In_Register =>
                  if L.Fp then
                     M.Move_To_Fp_Argument (L.Index, Src, Reg_Bits (T));
                  else
                     M.Move_To_Argument (L.Index, Src);
                  end if;
            end case;
         else
            case L.Kind is
               when Calling.In_Register => M.Move_To_Argument (L.Index, Src);
               when Calling.On_Stack => M.Store_Outgoing (Src, L.Offset, Word);
            end case;
         end if;
      end Put_Fixed_Arg;

      function Sign_Mask (T : Type_Id) return Interfaces.Unsigned_64 is
        (Interfaces.Shift_Left (1, 8 * Types.Get (T).Cells - 1));

      function Inf_Bits (T : Type_Id) return Interfaces.Unsigned_64 is
        (Interfaces.Shift_Left
           (Interfaces.Shift_Left (1, Types.Get (T).Exp_Bits) - 1,
            Types.Get (T).Sig_Bits));

      function Quiet_Bit (T : Type_Id) return Interfaces.Unsigned_64 is
        (Interfaces.Shift_Left (1, Types.Get (T).Sig_Bits - 1));

      --  R := R의 fe8s23 비트를 fe8s7로 (가장 가까운 짝수). NaN이 아니어야
      --  한다. R + 1을 쓴다.
      procedure Round_To_Bf16 (R : Temp) is
      begin
         M.Load_Immediate (R + 1, 16);
         M.Arith (Shift_Right_Logical, R + 1, R, R + 1, Word);
         M.Load_Immediate (R + 2, 1);
         M.Arith (Bit_And, R + 1, R + 1, R + 2, Word);
         M.Arith (Add, R, R, R + 1, Word);
         M.Load_Immediate (R + 1, 16#7FFF#);
         M.Arith (Add, R, R, R + 1, Word);
         M.Load_Immediate (R + 1, 16);
         M.Arith (Shift_Right_Logical, R, R, R + 1, Word);
      end Round_To_Bf16;

      --  R := fe8s7 비트 R을 fe8s23으로 (정확하다)
      procedure Widen_Bf16 (R : Temp) is
      begin
         M.Load_Immediate (R + 1, 16);
         M.Arith (Shift_Left, R, R, R + 1, Word);
      end Widen_Bf16;

      --  V가 NaN이 아니면 Not_Nan으로. X, Y를 쓴다.
      procedure Branch_If_Not_Nan (T : Type_Id; V, X, Y : Temp;
                                   Not_Nan : Label) is
      begin
         M.Load_Immediate (X, Sign_Mask (T) - 1);
         M.Arith (Bit_And, X, V, X, Word);
         M.Load_Immediate (Y, Inf_Bits (T));
         M.Compare_And_Branch (X, Y, Ls, Not_Nan);
      end Branch_If_Not_Nan;

      --  R := R Op (R + 1) (Add, Sub, Mul, Div). NaN 결과는 잉여 0인 quiet
      --  NaN이고 부호는 §5.4.4대로. R .. R + 5를 쓴다.
      procedure Float_Op (Op : Arith_Op; T : Type_Id; R : Temp;
                          At_N : Node_Id) is
         Bits : constant Natural := Fp_Bits (T);
         Done, Have_Sign : constant Label := M.New_Label;
         A    : constant Temp := R + 2;
         B    : constant Temp := R + 3;
         Sg   : constant Temp := R + 4;
         Sc   : constant Temp := R + 5;
      begin
         Check_Temp (At_N, Sc);
         M.Move (A, R);
         M.Move (B, R + 1);
         --  NaN이 나오면 쓸 부호
         M.Load_Immediate (Sc, Sign_Mask (T));
         if Op in Mul | Div then
            M.Arith (Bit_Xor, Sg, A, B, Word);
            M.Arith (Bit_And, Sg, Sg, Sc, Word);
         else
            M.Arith (Bit_And, Sg, A, Sc, Word);
            --  앞쪽이 NaN이면 앞쪽 부호, 뒤쪽만 NaN이면 뒤쪽 부호
            M.Load_Immediate (Sc, Sign_Mask (T) - 1);
            M.Arith (Bit_And, Sc, A, Sc, Word);
            M.Load_Immediate (R, Inf_Bits (T));
            M.Compare_And_Branch (Sc, R, Hi, Have_Sign);
            M.Load_Immediate (Sc, Sign_Mask (T) - 1);
            M.Arith (Bit_And, Sc, B, Sc, Word);
            M.Compare_And_Branch (Sc, R, Ls, Have_Sign);
            M.Load_Immediate (Sc, Sign_Mask (T));
            M.Arith (Bit_And, Sg, B, Sc, Word);
            if Op = Sub then
               M.Arith (Bit_Xor, Sg, Sg, Sc, Word);
            end if;
            M.Place (Have_Sign);
         end if;
         if Bits = 0 then
            M.Move (R, A);
            Widen_Bf16 (R);
            M.Move (R + 1, B);
            Widen_Bf16 (R + 1);
            M.Float_Arith (Op, R, R, R + 1, 32);
         else
            M.Float_Arith (Op, R, A, B, Bits);
         end if;
         declare
            Ok : constant Label := M.New_Label;
         begin
            Branch_If_Not_Nan
              ((if Bits = 0 then Float_Type (8, 23) else T), R, A, B, Ok);
            M.Load_Immediate (R, Inf_Bits (T) + Quiet_Bit (T));
            M.Arith (Bit_Or, R, R, Sg, Word);
            M.Jump (Done);
            M.Place (Ok);
            if Bits = 0 then
               Round_To_Bf16 (R);
            end if;
         end;
         M.Place (Done);
      end Float_Op;

      --  R을 전순서 키로 (§5.4.3): 부호 없이 비교하면 그 순서다. R + 1,
      --  R + 2를 쓴다.
      procedure Total_Key (T : Type_Id; R, X, Y : Temp) is
         W : constant Natural := 8 * Types.Get (T).Cells;
      begin
         if W < 64 then
            M.Load_Immediate (X, U64 (64 - W));
            M.Arith (Shift_Left, R, R, X, Word);
         end if;
         M.Load_Immediate (X, 63);
         M.Arith (Shift_Right_Arith, X, R, X, Word);
         M.Load_Immediate (Y, Interfaces.Shift_Left (1, 63));
         M.Arith (Bit_Or, X, X, Y, Word);
         M.Arith (Bit_Xor, R, R, X, Word);
      end Total_Key;

      --  R := 부동소수점 R의 S → T 변환 (§6.9.3–§6.9.5). R .. R + 4를 쓴다.
      procedure Convert (S, T : Type_Id; R : Temp; At_N : Node_Id) is
      begin
         Check_Temp (At_N, R + 4);
         if Is_Float (S) and then Is_Float (T) then
            if S = T then
               return;
            end if;
            declare
               Done   : constant Label := M.New_Label;
               Normal : constant Label := M.New_Label;
               SR     : constant Natural := Types.Get (S).Sig_Bits - 1;
               TR     : constant Natural := Types.Get (T).Sig_Bits - 1;
               Fb     : constant Natural := Fp_Bits (S);
               Tb     : constant Natural := Fp_Bits (T);
            begin
               --  NaN: 부호와 종류를 지키고 잉여를 늘이거나 포화 (§6.9.5)
               Branch_If_Not_Nan (S, R, R + 1, R + 2, Normal);
               M.Load_Immediate (R + 1, U64 (8 * Types.Get (S).Cells - 1));
               M.Arith (Shift_Right_Logical, R + 2, R, R + 1, Word);
               M.Load_Immediate (R + 1, U64 (8 * Types.Get (T).Cells - 1));
               M.Arith (Shift_Left, R + 2, R + 2, R + 1, Word);  --  부호
               M.Load_Immediate (R + 1, Quiet_Bit (S));
               M.Arith (Bit_And, R + 3, R, R + 1, Word);
               M.Load_Immediate (R + 1, U64 (SR));
               M.Arith (Shift_Right_Logical, R + 3, R + 3, R + 1, Word);
               M.Load_Immediate (R + 1, U64 (TR));
               M.Arith (Shift_Left, R + 3, R + 3, R + 1, Word);  --  종류
               M.Arith (Bit_Or, R + 2, R + 2, R + 3, Word);
               M.Load_Immediate (R + 1, Quiet_Bit (S) - 1);
               M.Arith (Bit_And, R, R, R + 1, Word);              --  잉여
               if TR < SR then
                  declare
                     Fits : constant Label := M.New_Label;
                  begin
                     M.Load_Immediate (R + 1, Quiet_Bit (T) - 1);
                     M.Compare_And_Branch (R, R + 1, Ls, Fits);
                     M.Move (R, R + 1);
                     M.Place (Fits);
                  end;
               end if;
               M.Arith (Bit_Or, R, R, R + 2, Word);
               M.Load_Immediate (R + 1, Inf_Bits (T));
               M.Arith (Bit_Or, R, R, R + 1, Word);
               M.Jump (Done);
               M.Place (Normal);
               if Fb /= 0 and then Tb /= 0 then
                  M.Float_Convert (R, R, Fb, Tb);
               elsif Fb = 0 then
                  Widen_Bf16 (R);
                  if Tb /= 32 then
                     M.Float_Convert (R, R, 32, Tb);
                  end if;
               else
                  --  fe8s7으로: 64는 round-to-odd로 32를 거친다
                  if Fb = 64 then
                     M.Float_Convert (R, R, 64, 32, To_Odd => True);
                  elsif Fb = 16 then
                     M.Float_Convert (R, R, 16, 32);
                  end if;
                  Round_To_Bf16 (R);
               end if;
               M.Place (Done);
            end;
         elsif Is_Float (T) then
            --  정수 → 부동소수점: 반올림 (§6.9.3)
            declare
               Wide : constant Boolean := KSA.Size (S) = 8;
            begin
               if Fp_Bits (T) /= 0 then
                  M.Float_From_Int (R, R, Is_Signed (S), Wide, Fp_Bits (T));
               elsif Wide then
                  --  64비트: fe11s52로 round-to-odd 한 뒤(53 ≥ 8 + 2) RNE로
                  --  한 번만 반올림한 것과 같다
                  declare
                     Exact, Pos : constant Label := M.New_Label;
                  begin
                     M.Load_Immediate (R + 4, 0);
                     if Is_Signed (S) then
                        M.Load_Immediate (R + 1, 63);
                        M.Arith (Shift_Right_Logical, R + 4, R, R + 1, Word);
                        M.Test_And_Branch (R + 4, 0, True, Pos);
                        M.Unary (Neg, R, R);
                        M.Place (Pos);
                     end if;
                     --  버릴 비트 수 = 11 - clz (53비트 넘게 쓸 때만)
                     M.Count_Leading_Zeros (R + 1, R);
                     M.Load_Immediate (R + 2, 11);
                     M.Compare_And_Branch (R + 1, R + 2, Hs, Exact);
                     M.Arith (Sub, R + 2, R + 2, R + 1, Word);
                     M.Load_Immediate (R + 3, 1);
                     M.Arith (Shift_Left, R + 3, R + 3, R + 2, Word);
                     M.Load_Immediate (R + 1, 1);
                     M.Arith (Sub, R + 3, R + 3, R + 1, Word);
                     M.Arith (Bit_And, R + 3, R, R + 3, Word);
                     M.Load_Immediate (R + 1, 0);
                     M.Compare_And_Set (R + 3, R + 3, R + 1, Ne);
                     M.Arith (Shift_Right_Logical, R, R, R + 2, Word);
                     M.Arith (Bit_Or, R, R, R + 3, Word);
                     M.Arith (Shift_Left, R, R, R + 2, Word);
                     M.Place (Exact);
                     --  이제 정확하다 (부호 없이)
                     M.Float_From_Int (R, R, False, True, 64);
                     M.Load_Immediate (R + 1, 63);
                     M.Arith (Shift_Left, R + 4, R + 4, R + 1, Word);
                     M.Arith (Bit_Or, R, R, R + 4, Word);
                     M.Float_Convert (R, R, 64, 32, To_Odd => True);
                     Round_To_Bf16 (R);
                  end;
               else
                  --  32비트 이하는 fe11s52에서 정확하다
                  M.Float_From_Int (R, R, Is_Signed (S), False, 64);
                  M.Float_Convert (R, R, 64, 32, To_Odd => True);
                  Round_To_Bf16 (R);
               end if;
            end;
         else
            --  부동소수점 → 정수: 자르고 포화, NaN은 0 (§6.9.4)
            declare
               Size : constant Natural := KSA.Size (T);
               Sh   : constant Scalar := Shape (At_N, T);
               Bits : Natural := Fp_Bits (S);
            begin
               if Bits = 0 then
                  Widen_Bf16 (R);
                  Bits := 32;
               end if;
               M.Int_From_Float (R, R, Sh.Signed, Size = 8, Bits);
               if Size < 4 then
                  declare
                     W     : constant Natural := 8 * Size;
                     Max_V : constant Interfaces.Unsigned_64 :=
                       (if Sh.Signed then Interfaces.Shift_Left (1, W - 1) - 1
                        else Interfaces.Shift_Left (1, W) - 1);
                     Low   : constant Label := M.New_Label;
                     Done  : constant Label := M.New_Label;
                  begin
                     --  32비트로 포화한 값을 더 좁은 타입의 범위로
                     if Sh.Signed then
                        M.Normalize (R, (4, True));
                     end if;
                     M.Load_Immediate (R + 1, Max_V);
                     M.Compare_And_Branch
                       (R, R + 1, (if Sh.Signed then Le else Ls), Low);
                     M.Move (R, R + 1);
                     M.Jump (Done);
                     M.Place (Low);
                     if Sh.Signed then
                        M.Load_Immediate
                          (R + 1, 0 - Interfaces.Shift_Left (1, W - 1));
                        M.Compare_And_Branch (R, R + 1, Ge, Done);
                        M.Move (R, R + 1);
                     end if;
                     M.Place (Done);
                  end;
               end if;
               M.Normalize (R, Sh);
            end;
         end if;
      end Convert;

      --  대입 연산자의 연산

      function Frem_Label (T : Type_Id) return String is
        ("kfrem_" & Img (Types.Get (T).Exp_Bits) & "_"
         & Img (Types.Get (T).Sig_Bits));

      --  ISO/IEC 60559 remainder를 정수 가수로 정확히 (§6.5.4). x0, x1에
      --  두 값의 비트를 받아 x0에 결과 비트를 돌려준다. Temp 0 .. 6을 쓴다.
      procedure Emit_Frem (T : Type_Id) is
         use Interfaces;
         E     : constant Natural := Types.Get (T).Exp_Bits;
         S     : constant Natural := Types.Get (T).Sig_Bits;
         Sig   : constant Unsigned_64 := Shift_Left (1, S) - 1;
         Hid   : constant Unsigned_64 := Shift_Left (1, S);
         Emax  : constant Unsigned_64 := Shift_Left (1, E) - 1;
         Sign  : constant Unsigned_64 := Shift_Left (1, E + S);
         A     : constant Temp := 0;   --  a의 비트, 나중에는 결과의 부호
         X     : constant Temp := 1;   --  잠깐 쓰는 값
         EA    : constant Temp := 2;
         EB    : constant Temp := 3;
         MA    : constant Temp := 4;
         MB    : constant Temp := 5;
         Q     : constant Temp := 6;   --  b의 비트, 나중에는 몫의 홀짝
         Nan, Ret_A, Done, Zero : constant Label := M.New_Label;

         procedure Imm (R : Temp; V : Unsigned_64) is
         begin
            M.Load_Immediate (R, V);
         end Imm;

         --  M을 숨은 비트가 서도록 펴고 E를 맞춘다 (E = 0이면 subnormal)
         procedure Unpack (Bits, Ex, Ma : Temp) is
            Normal, Loop_L, Out_L : constant Label := M.New_Label;
         begin
            Imm (X, Unsigned_64 (S));
            M.Arith (Shift_Right_Logical, Ex, Bits, X, Word);
            Imm (X, Emax);
            M.Arith (Bit_And, Ex, Ex, X, Word);
            Imm (X, Sig);
            M.Arith (Bit_And, Ma, Bits, X, Word);
            M.Test_And_Branch (Ex, 0, False, Normal);
            Imm (Ex, 1);
            M.Place (Loop_L);
            Imm (X, Hid);
            M.Arith (Bit_And, X, Ma, X, Word);
            M.Test_And_Branch (X, 0, False, Out_L);
            Imm (X, 1);
            M.Arith (Shift_Left, Ma, Ma, X, Word);
            M.Arith (Sub, Ex, Ex, X, Word);
            M.Jump (Loop_L);
            M.Place (Normal);
            Imm (X, Hid);
            M.Arith (Bit_Or, Ma, Ma, X, Word);
            M.Place (Out_L);
         end Unpack;
      begin
         M.Begin_Function (Asm_Symbol (Frem_Label (T)), Global => False,
                           Frame_Size => 0);
         M.Move_From_Argument (A, 0);
         M.Move_From_Argument (Q, 1);
         --  a가 NaN이나 무한, b가 NaN이나 0이면 NaN (§5.4.4)
         Imm (X, Sign - 1);
         M.Arith (Bit_And, EA, A, X, Word);
         M.Arith (Bit_And, EB, Q, X, Word);
         Imm (X, Emax * Hid);
         M.Compare_And_Branch (EA, X, Hs, Nan);
         M.Compare_And_Branch (EB, X, Hi, Nan);
         M.Test_And_Branch (EB, 0, True, Nan);
         --  b가 무한이거나 a가 0이면 a
         M.Compare_And_Branch (EB, X, Eq, Ret_A);
         M.Test_And_Branch (EA, 0, True, Ret_A);
         Unpack (Q, EB, MB);
         Unpack (A, EA, MA);
         --  |a| < |b|/2면 a, 지수가 하나 차이면 b를 한 칸 끌어 맞춘다
         Imm (X, 1);
         M.Arith (Add, X, EA, X, Word);
         M.Compare_And_Branch (EB, X, Gt, Ret_A);
         declare
            Same : constant Label := M.New_Label;
         begin
            M.Compare_And_Branch (EB, X, Ne, Same);
            Imm (X, 1);
            M.Arith (Shift_Left, MB, MB, X, Word);
            M.Move (EB, EA);
            M.Place (Same);
         end;
         --  긴 나눗셈: 지수가 같아질 때까지 빼고 민다
         declare
            Loop_L, Out_L, No_Sub : constant Label := M.New_Label;
         begin
            M.Place (Loop_L);
            M.Compare_And_Branch (EA, EB, Le, Out_L);
            M.Compare_And_Branch (MA, MB, Lo, No_Sub);
            M.Arith (Sub, MA, MA, MB, Word);
            M.Place (No_Sub);
            Imm (X, 1);
            M.Arith (Shift_Left, MA, MA, X, Word);
            M.Arith (Sub, EA, EA, X, Word);
            M.Jump (Loop_L);
            M.Place (Out_L);
         end;
         declare
            No_Sub : constant Label := M.New_Label;
         begin
            Imm (Q, 0);
            M.Compare_And_Branch (MA, MB, Lo, No_Sub);
            M.Arith (Sub, MA, MA, MB, Word);
            Imm (Q, 1);
            M.Place (No_Sub);
         end;
         --  가장 가까운 정수 몫으로 (동률은 짝수): 2r > b 또는 2r = b이고
         --  몫이 홀수면 r := b - r, 부호를 뒤집는다
         Imm (X, Sign);
         M.Arith (Bit_And, A, A, X, Word);
         declare
            Keep, Flip : constant Label := M.New_Label;
         begin
            Imm (X, 1);
            M.Arith (Shift_Left, X, MA, X, Word);
            M.Compare_And_Branch (X, MB, Hi, Flip);
            M.Compare_And_Branch (X, MB, Ne, Keep);
            M.Test_And_Branch (Q, 0, True, Keep);
            M.Place (Flip);
            M.Arith (Sub, MA, MB, MA, Word);
            Imm (X, Sign);
            M.Arith (Bit_Xor, A, A, X, Word);
            M.Place (Keep);
         end;
         M.Test_And_Branch (MA, 0, True, Zero);
         --  다시 펴서 싼다
         declare
            Loop_L, Out_L, Sub_L : constant Label := M.New_Label;
         begin
            M.Place (Loop_L);
            Imm (X, Hid);
            M.Arith (Bit_And, X, MA, X, Word);
            M.Test_And_Branch (X, 0, False, Out_L);
            Imm (X, 1);
            M.Arith (Shift_Left, MA, MA, X, Word);
            M.Arith (Sub, EB, EB, X, Word);
            M.Jump (Loop_L);
            M.Place (Out_L);
            Imm (X, 1);
            M.Compare_And_Branch (EB, X, Lt, Sub_L);
            Imm (X, Unsigned_64 (S));
            M.Arith (Shift_Left, EB, EB, X, Word);
            M.Arith (Bit_Or, A, A, EB, Word);
            Imm (X, Sig);
            M.Arith (Bit_And, MA, MA, X, Word);
            M.Arith (Bit_Or, A, A, MA, Word);
            M.Jump (Zero);
            --  subnormal: 1 - e만큼 내린다 (나머지는 정확하다)
            M.Place (Sub_L);
            M.Arith (Sub, X, X, EB, Word);
            M.Arith (Shift_Right_Logical, MA, MA, X, Word);
            M.Arith (Bit_Or, A, A, MA, Word);
         end;
         M.Place (Zero);
         M.Move_To_Result (A);
         M.Jump (Done);
         M.Place (Ret_A);
         M.Move_To_Result (A);
         M.Jump (Done);
         M.Place (Nan);
         M.Arith (Bit_Xor, A, A, Q, Word);
         Imm (X, Sign);
         M.Arith (Bit_And, A, A, X, Word);
         Imm (X, Emax * Hid + Shift_Left (1, S - 1));
         M.Arith (Bit_Or, A, A, X, Word);
         M.Move_To_Result (A);
         M.Place (Done);
         M.End_Function;
      end Emit_Frem;

      --  R := R Op (R + 1). T는 스칼라 타입이다. R + 2, R + 3을 쓴다.
      procedure Binary_Op (Op0 : Token_Kind; T : Type_Id; R : Temp;
                           At_N : Node_Id)
      is
         Op   : constant Token_Kind := Base_Op (Op0);
         B    : constant Temp := R + 1;
         X    : constant Temp := R + 2;
         Y    : constant Temp := R + 3;
         Done : constant Label := M.New_Label;
      begin
         Check_Temp (At_N, Y);
         if Is_Float (T) then
            if Op = P_Percent then
               --  보조 루틴을 부른다
               if not Frem_Types.Contains (T) then
                  Frem_Types.Append (T);
               end if;
               for K in 0 .. Integer (R) - 1 loop
                  M.Save_Temp (Temp (K));
               end loop;
               M.Move_To_Argument (0, R);
               M.Move_To_Argument (1, R + 1);
               M.Call (Asm_Symbol (Frem_Label (T)));
               M.Move_From_Result (R);
               for K in reverse 0 .. Integer (R) - 1 loop
                  M.Restore_Temp (Temp (K));
               end loop;
               return;
            end if;
            Float_Op (Arith_Of (Op), T, R, At_N);
            return;
         end if;
         if Kind (T) = Ty_Ref then
            --  비관리 참조 산술: 셀 오프셋은 뒤쪽 × 크기 (§8.5)
            declare
               Size : constant Natural := KSA.Size (Types.Get (T).Target);
            begin
               if Size /= 1 then
                  M.Load_Immediate (X, Interfaces.Unsigned_64 (Size));
                  M.Arith (Mul, B, B, X, Word);
               end if;
               M.Arith ((if Op = P_Plus then Add else Sub), R, R, B, Word);
            end;
            return;
         end if;
         declare
            S      : constant Scalar := Shape (At_N, T);
            W      : constant Natural := 8 * S.Size;
            Top    : constant Interfaces.Unsigned_64 :=
              Interfaces.Shift_Left (1, W - 1);
            Max_V  : constant Interfaces.Unsigned_64 :=
              (if S.Signed then Top - 1 else Top - 1 + Top);
            Min_V  : constant Interfaces.Unsigned_64 :=
              (if S.Signed then 0 - Top else 0);
            C_Le   : constant Condition := (if S.Signed then Le else Ls);

            --  R을 값 집합 안으로 (W < 64에서 정확한 결과)
            procedure Clamp is
               Low : constant Label := M.New_Label;
            begin
               M.Load_Immediate (X, Max_V);
               M.Compare_And_Branch (R, X, C_Le, Low);
               M.Move (R, X);
               M.Jump (Done);
               M.Place (Low);
               if S.Signed then
                  M.Load_Immediate (X, Min_V);
                  M.Compare_And_Branch (R, X, Ge, Done);
                  M.Move (R, X);
               end if;
            end Clamp;

            --  넘치면: 참인 결과의 부호(Sign_Of < 0)에 따라 MIN 또는 MAX
            procedure Overflowed (Sign_Of : Temp) is
               Neg : constant Label := M.New_Label;
            begin
               M.Load_Immediate (X, 0);
               M.Compare_And_Branch (Sign_Of, X, Lt, Neg);
               M.Load_Immediate (R, Max_V);
               M.Jump (Done);
               M.Place (Neg);
               M.Load_Immediate (R, Min_V);
               M.Jump (Done);
            end Overflowed;
         begin
            case Op is
               when P_Shl | P_Shr =>
                  --  음수 횟수는 반대 방향, W 이상은 모두 밀려난다 (§6.6.2)
                  declare
                     Up, Down, Other, Do_Down : constant Label :=
                       M.New_Label;
                  begin
                     if S.Signed then
                        M.Load_Immediate (X, 0);
                        M.Compare_And_Branch (B, X, Lt, Other);
                     end if;
                     M.Jump ((if Op = P_Shl then Up else Down));
                     M.Place (Other);
                     M.Unary (Neg, B, B);
                     M.Jump ((if Op = P_Shl then Down else Up));
                     M.Place (Up);
                     M.Load_Immediate (X, Interfaces.Unsigned_64 (W));
                     declare
                        Fits : constant Label := M.New_Label;
                     begin
                        M.Compare_And_Branch (B, X, Lo, Fits);
                        M.Load_Immediate (R, 0);
                        M.Jump (Done);
                        M.Place (Fits);
                     end;
                     M.Arith (Shift_Left, R, R, B, Word);
                     M.Normalize (R, S);
                     M.Jump (Done);
                     M.Place (Down);
                     M.Load_Immediate (X, Interfaces.Unsigned_64 (W));
                     M.Compare_And_Branch (B, X, Lo, Do_Down);
                     if S.Signed then
                        M.Load_Immediate (B, 63);
                     else
                        M.Load_Immediate (R, 0);
                        M.Jump (Done);
                     end if;
                     M.Place (Do_Down);
                     M.Arith ((if S.Signed then Shift_Right_Arith
                               else Shift_Right_Logical), R, R, B, Word);
                  end;

               when P_Minus_Pipe =>
                  if not S.Signed then
                     declare
                        Ok : constant Label := M.New_Label;
                     begin
                        M.Compare_And_Branch (R, B, Hs, Ok);
                        M.Load_Immediate (R, 0);
                        M.Jump (Done);
                        M.Place (Ok);
                        M.Arith (Sub, R, R, B, Word);
                     end;
                  elsif W < 64 then
                     M.Arith (Sub, R, R, B, Word);
                     Clamp;
                  else
                     declare
                        Ok : constant Label := M.New_Label;
                     begin
                        M.Arith (Sub, Y, R, B, Word);       --  r
                        M.Arith (Bit_Xor, B, R, B, Word);   --  a ^ b
                        M.Arith (Bit_Xor, X, R, Y, Word);   --  a ^ r
                        M.Arith (Bit_And, B, B, X, Word);
                        M.Load_Immediate (X, 0);
                        M.Compare_And_Branch (B, X, Ge, Ok);
                        Overflowed (R);
                        M.Place (Ok);
                        M.Move (R, Y);
                     end;
                  end if;

               when P_Plus_Pipe =>
                  if W < 64 then
                     M.Arith (Add, R, R, B, Word);
                     Clamp;
                  elsif not S.Signed then
                     declare
                        Ok : constant Label := M.New_Label;
                     begin
                        M.Arith (Add, Y, R, B, Word);
                        M.Compare_And_Branch (Y, R, Hs, Ok);
                        M.Load_Immediate (R, Max_V);
                        M.Jump (Done);
                        M.Place (Ok);
                        M.Move (R, Y);
                     end;
                  else
                     declare
                        Ok : constant Label := M.New_Label;
                     begin
                        M.Arith (Add, Y, R, B, Word);       --  r
                        M.Arith (Bit_Xor, B, B, Y, Word);   --  b ^ r
                        M.Arith (Bit_Xor, X, R, Y, Word);   --  a ^ r
                        M.Arith (Bit_And, B, B, X, Word);
                        M.Load_Immediate (X, 0);
                        M.Compare_And_Branch (B, X, Ge, Ok);
                        Overflowed (R);
                        M.Place (Ok);
                        M.Move (R, Y);
                     end;
                  end if;

               when P_Star_Pipe =>
                  if W < 64 then
                     M.Arith (Mul, R, R, B, Word);
                     Clamp;
                  elsif not S.Signed then
                     M.Arith (Mul_High, X, R, B, S);
                     M.Arith (Mul, R, R, B, Word);
                     M.Load_Immediate (Y, 0);
                     M.Compare_And_Branch (X, Y, Eq, Done);
                     M.Load_Immediate (R, Max_V);
                  else
                     declare
                        Ok : constant Label := M.New_Label;
                     begin
                        M.Arith (Mul_High, X, R, B, S);     --  높은 쪽
                        M.Arith (Mul, Y, R, B, Word);       --  낮은 쪽
                        M.Arith (Bit_Xor, R, R, B, Word);   --  참인 부호
                        M.Load_Immediate (B, 63);
                        M.Arith (Shift_Right_Arith, B, Y, B, Word);
                        M.Compare_And_Branch (X, B, Eq, Ok);
                        Overflowed (R);
                        M.Place (Ok);
                        M.Move (R, Y);
                     end;
                  end if;

               when P_Slash_Pipe =>
                  if S.Signed and then W = 64 then
                     declare
                        Ok : constant Label := M.New_Label;
                     begin
                        M.Load_Immediate (X, Interfaces.Unsigned_64'Last);
                        M.Compare_And_Branch (B, X, Ne, Ok);
                        M.Load_Immediate (X, Min_V);
                        M.Compare_And_Branch (R, X, Ne, Ok);
                        M.Load_Immediate (R, Max_V);
                        M.Jump (Done);
                        M.Place (Ok);
                     end;
                  end if;
                  M.Arith (Div, R, R, B, S);
                  if S.Signed and then W < 64 then
                     M.Load_Immediate (X, Max_V);
                     M.Compare_And_Branch (R, X, Le, Done);
                     M.Move (R, X);
                  end if;

               when others =>
                  M.Arith (Arith_Of (Op), R, R, B, S);
                  M.Normalize (R, S);
            end case;
         end;
         M.Place (Done);
      end Binary_Op;

      --  R := (R Op (R + 1))의 .{낮은 쪽, 높은 쪽}을 Slot에 둔 주소 (§6.5.3)
      procedure Widening_Op (Op : Token_Kind; T : Type_Id; R : Temp;
                             Slot : Natural; At_N : Node_Id)
      is
         S  : constant Scalar := Shape (At_N, T);
         W  : constant Natural := 8 * S.Size;
         B  : constant Temp := R + 1;
         X  : constant Temp := R + 2;
         Y  : constant Temp := R + 3;
         Hi : constant Natural := S.Size;   --  두 번째 필드의 오프셋
      begin
         Check_Temp (At_N, Y);
         if W < 64 then
            --  W ≤ 32: 64비트 안에서 정확하다
            M.Arith ((if Op = P_Plus_At then Add else Mul), R, R, B, Word);
            M.Load_Immediate (X, Interfaces.Unsigned_64 (W));
            M.Arith ((if S.Signed then Shift_Right_Arith
                      else Shift_Right_Logical), X, R, X, Word);
            M.Normalize (X, S);
            M.Normalize (R, S);
         elsif Op = P_Star_At then
            M.Arith (Mul_High, X, R, B, S);
            M.Arith (Mul, R, R, B, Word);
         else
            Check_Temp (At_N, Y + 1);
            M.Arith (Add, Y, R, B, Word);             --  낮은 쪽
            M.Compare_And_Set (X, Y, R, Lo);          --  올림수
            if S.Signed then
               --  높은 쪽 = 부호 확장한 a, b의 높은 워드 + 올림수
               M.Load_Immediate (Y + 1, 63);
               M.Arith (Shift_Right_Arith, R, R, Y + 1, Word);
               M.Arith (Shift_Right_Arith, B, B, Y + 1, Word);
               M.Arith (Add, X, X, R, Word);
               M.Arith (Add, X, X, B, Word);
            end if;
            M.Move (R, Y);
         end if;
         Frame_Addr (Y, Slot);
         M.Store_Field (R, Y, 0, S);
         M.Store_Field (X, Y, Hi, S);
         M.Move (R, Y);
      end Widening_Op;

      ------------------------------------------------------------------
      --  소멸 (§2.2.6, §8.8)
      --
      --  소멸자가 있는 타입의 자동 객체와 매개변수마다 초기화 여부를 담는
      --  플래그를 프레임에 둔다. 범위를 떠날 때(break, continue, return
      --  포함) 선언의 역순으로, 서브루틴 본문을 떠날 때 매개변수를 위치의
      --  역순으로, 플래그가 선 객체를 소멸한다. 전이는 원천의 플래그를
      --  내린다. 이 밖의 문맥에서 그런 값을 옮기는 것은 미구현이다.

      function Destroy_Label (T : Type_Id) return String is
        ("kdd_" & Img (Natural (T)));

      function Destructor_Label (T : Type_Id) return String is
        ("kdb_" & Img (Natural (T)));

      --  T의 값을 소멸하는 진입점 (x0: 객체의 주소)
      function Destroy_Entry (T : Type_Id) return String is
      begin
         if not Destroy_Types.Contains (T) then
            Destroy_Types.Append (T);
         end if;
         return Asm_Symbol (Destroy_Label (T));
      end Destroy_Entry;

      --  Addr가 담은 주소의 T 값을 소멸한다. Temp 0 .. Live - 1을 지킨다.
      procedure Destroy_Object (T : Type_Id; Addr : Temp; Live_Temps : Temp)
      is
      begin
         for K in 0 .. Integer (Live_Temps) - 1 loop
            M.Save_Temp (Temp (K));
         end loop;
         M.Move_To_Argument (0, Addr);
         if Poly_Mode and then Kind (T) = Ty_Param then
            --  type 디스크립터의 field 2 (§9.5.1): (객체, 디스크립터)
            M.Load_Frame (Addr, Env_Tyd (T), Word);
            M.Move_To_Argument (1, Addr);
            M.Load_Field (Addr, Addr, 16, Word);
            M.Call_Register (Addr);
         elsif Poly_Mode and then Layout_Slots.Contains (T) then
            --  구성 객체를 정한 순서의 역순으로 (§8.8.1)
            declare
               Fs : constant Types.Type_Vectors.Vector := Layout_Fields (T);
            begin
               if Kind (T) = Ty_Array then
                  Unimplemented (No_Node, "destroying arrays of open types"
                                 & " in a lowered body");
               end if;
               for I in reverse 1 .. Natural (Fs.Length) loop
                  if Needs_Destroy (Fs (I)) then
                     M.Save_Temp (Addr);
                     Field_Off_Into (T, I, Addr + 1);
                     M.Arith (Add, Addr, Addr, Addr + 1, Word);
                     Destroy_Object (Fs (I), Addr, 0);
                     M.Restore_Temp (Addr);
                  end if;
               end loop;
            end;
         elsif Poly_Mode and then Types.Is_Open (T) then
            Unimplemented (No_Node, "destroying values of "
                           & Types.Image (T) & " in a lowered body");
         else
            M.Call (Destroy_Entry (T));
         end if;
         for K in reverse 0 .. Integer (Live_Temps) - 1 loop
            M.Restore_Temp (Temp (K));
         end loop;
      end Destroy_Object;

      function Sym_Type (Sym : Natural) return Type_Id is
        (Sub (Type_Id (Symbols.Get (Symbol_Id (Sym)).Ty)));

      procedure Set_Flag (Sym : Natural; On : Boolean; R : Temp) is
      begin
         M.Load_Immediate (R, (if On then 1 else 0));
         M.Store_Frame (R, Flag_Slots (Sym), Word);
      end Set_Flag;

      --  필드 하나를 옮길 수 있는 바깥 객체의 타입: 소멸자가 기본 소멸자인
      --  struct (§8.7)
      function Splittable (T : Type_Id) return Boolean is
        (Kind (T) = Ty_Anon
         or else (Kind (T) = Ty_Composite and then not Is_Variant (T)
                  and then Info (T).Destruct = 0
                  and then not Info (T).Variadic_State));

      function Field_Count (T : Type_Id) return Natural is
        (if Kind (T) = Ty_Anon then Natural (Types.Get (T).Params.Length)
         else Natural (Info (T).Fields.Length));

      function Field_Type_Of (T : Type_Id; I : Positive) return Type_Id is
        (if Kind (T) = Ty_Anon then Types.Get (T).Params (I)
         else Types.Field (T, I).Ty);

      --  플래그가 섰으면 내리고 소멸한다. Temp R, R + 1을 쓰고 그 아래는
      --  지킨다.
      procedure Destroy_If_Live (Sym : Natural; R : Temp) is
         Skip : constant Label := M.New_Label;
      begin
         M.Load_Frame (R, Flag_Slots (Sym), Word);
         M.Load_Immediate (R + 1, 0);
         M.Compare_And_Branch (R, R + 1, Eq, Skip);
         Set_Flag (Sym, False, R);
         Frame_Addr (R, Symbols.Get (Symbol_Id (Sym)).Slot);
         Destroy_Object (Sym_Type (Sym), R, R);
         M.Place (Skip);
      end Destroy_If_Live;

      procedure Destroy_Down_To (Depth : Natural; R : Temp) is
      begin
         for I in reverse Depth + 1 .. Natural (Live.Length) loop
            Destroy_If_Live (Live (I), R);
         end loop;
      end Destroy_Down_To;

      procedure Destroy_Params (R : Temp) is
      begin
         for I in reverse 1 .. Natural (Params_Live.Length) loop
            Destroy_If_Live (Params_Live (I), R);
         end loop;
      end Destroy_Params;

      function Owns_Flag (E : Node_Id) return Boolean is
        (Kind (E) = N_Name and then Get (E).Sym /= 0
         and then Flag_Slots.Contains (Get (E).Sym));

      --  옮길 수 있는 필드 경로 (§8.7): 플래그를 가진 바인딩(p.a.b), 또는
      --  곧 사라질 임시값(f().a)에서 시작해 참조를 거치지 않고 나눌 수 있는
      --  구조체의 필드를 따라간다. 옮기면 경로 밖의 나머지를 곧 소멸하고
      --  바깥 바인딩을 무효로 한다.
      function Temp_Root (E : Node_Id) return Boolean is
        (Kind (E) in N_Call | N_Construct | N_Anon
         and then Node_Temps.Contains (E));

      function Field_Path (E : Node_Id) return Boolean is
        (Kind (E) = N_Field and then Get (E).Sym /= 0
         and then Kind (Type_Of (Get (E).A)) /= Ty_Ref
         and then Splittable (Type_Of (Get (E).A))
         and then (Owns_Flag (Get (E).A) or else Temp_Root (Get (E).A)
                   or else Field_Path (Get (E).A)));

      function Path_Root (E : Node_Id) return Node_Id is
        (if Kind (E) = N_Field then Path_Root (Get (E).A) else E);

      --  경로 E의 바깥 단계부터 E에 들지 않는 형제를 소멸한다
      procedure Transfer_Field (E : Node_Id; R : Temp) is
         Root : constant Node_Id := Path_Root (E);
         Skip : constant Label := M.New_Label;
         Steps : Id_Vectors.Vector;   --  바깥에서 안으로의 필드 식
         X     : Node_Id := E;
         Off   : Natural := 0;
      begin
         while Kind (X) = N_Field loop
            Steps.Prepend (X);
            X := Get (X).A;
         end loop;
         if Owns_Flag (Root) then
            --  바깥 바인딩이 아직 초기화되어 있으면
            M.Load_Frame (R, Flag_Slots (Get (Root).Sym), Word);
            M.Test_And_Branch (R, 0, True, Skip);
            Set_Flag (Get (Root).Sym, False, R);
         end if;
         for S of Steps loop
            declare
               T : constant Type_Id := Type_Of (Get (S).A);
            begin
               for I in reverse 1 .. Field_Count (T) loop
                  if I /= Get (S).Sym
                    and then Needs_Destroy (Field_Type_Of (T, I))
                  then
                     if Owns_Flag (Root) then
                        Frame_Addr
                          (R, Symbols.Get (Symbol_Id (Get (Root).Sym)).Slot);
                     else
                        Frame_Addr (R, Node_Temps (Root));
                     end if;
                     if Off + KSA.Field_Offset (T, I) > 0 then
                        M.Add_Immediate (R, R, Off + KSA.Field_Offset (T, I));
                     end if;
                     Destroy_Object (Field_Type_Of (T, I), R, R);
                  end if;
               end loop;
               Off := Off + KSA.Field_Offset (T, Get (S).Sym);
            end;
         end loop;
         M.Place (Skip);
      end Transfer_Field;

      --  값을 옮겨 가는 문맥 (초기식, 인자, 반환값, 대입, 필드): 소멸자가
      --  있는 타입이면 옮길 수 있는 식인지 본다
      procedure Consume (E : Node_Id) is
      begin
         if Needs_Destroy (Type_Of (E)) then
            case Kind (E) is
               when N_Call | N_Construct | N_Anon | N_Unwritten
                  | N_Array_Con =>
                  null;
               when N_Block | N_Airside | N_Loop | N_While =>
                  --  express·break가 그 자리에서 옮긴다 (§7.7, §7.8)
                  null;
               when N_If =>
                  --  갈래의 값을 옮긴다 (갈래 끝에서 Release)
                  if Get (E).B /= No_Node then
                     Consume (Get (E).B);
                  end if;
                  if Get (E).C /= No_Node then
                     Consume (Get (E).C);
                  end if;
               when N_Match =>
                  for I in 1 .. Get (E).List.Count loop
                     if Get (Item (Get (E).List, I)).B /= No_Node then
                        Consume (Get (Item (Get (E).List, I)).B);
                     end if;
                  end loop;
               when N_Field =>
                  if not Field_Path (E) then
                     Unimplemented (E, "transfers of values whose types have"
                                    & " destructors from this expression"
                                    & " (§8.8)");
                  elsif Temp_Root (Path_Root (E)) then
                     Consumed.Include (Path_Root (E));
                  end if;
               when N_Name =>
                  if not Owns_Flag (E) then
                     Unimplemented (E, "transfers of values whose types have"
                                    & " destructors from this object (§8.8)");
                  end if;
               when N_Unary =>
                  if Get (E).Op /= P_Star then
                     Unimplemented (E, "transfers of values whose types have"
                                    & " destructors from this expression"
                                    & " (§8.8)");
                  end if;
               when others =>
                  Unimplemented (E, "transfers of values whose types have"
                                 & " destructors from this expression (§8.8)");
            end case;
            Consumed.Include (E);
         end if;
      end Consume;

      --  옮긴 뒤: 원천이 자동 객체면 무효가 된다 (§8.7)
      procedure Release (E : Node_Id; R : Temp) is
      begin
         if Owns_Flag (E) and then Needs_Destroy (Type_Of (E)) then
            Set_Flag (Get (E).Sym, False, R);
         elsif Field_Path (E) and then Needs_Destroy (Type_Of (E)) then
            Transfer_Field (E, R);
         end if;
      end Release;

      --  가장 가까운 역참조가 비관리 참조를 거치는가: 그런 저장은 아무것도
      --  소멸하지 않는다 (§8.7)
      function Through_Unmanaged (E : Node_Id) return Boolean is
         R : constant Node := Get (E);
      begin
         case R.Kind is
            when N_Field =>
               if Kind (Type_Of (R.A)) = Ty_Ref then
                  return Types.Get (Type_Of (R.A)).Ref_Tribe
                    = Types.Unmanaged;
               end if;
               return Through_Unmanaged (R.A);
            when N_Unary =>
               return R.Op = P_Star
                 and then Types.Get (Type_Of (R.A)).Ref_Tribe
                          = Types.Unmanaged;
            when others =>
               return False;
         end case;
      end Through_Unmanaged;

      --  구성이 공급받은 값을 그 자리에 두고 꺼낸다 (§7.7, §7.8)
      procedure Store_Result (T : Type_Id; R : Temp; Slot : Natural) is
      begin
         if Slot = 0 then
            return;
         end if;
         case Class_Of (T) is
            when Nothing =>
               null;
            when Scalar_Class =>
               M.Store_Frame (R, Slot, Shape (No_Node, T));
            when Aggregate_Class =>
               Frame_Addr (R + 1, Slot);
               Copy_Of (R + 1, R, T);
         end case;
      end Store_Result;

      procedure Load_Result (T : Type_Id; R : Temp; Slot : Natural) is
      begin
         if Slot = 0 then
            return;
         end if;
         case Class_Of (T) is
            when Nothing =>
               null;
            when Scalar_Class =>
               M.Load_Frame (R, Slot, Shape (No_Node, T));
            when Aggregate_Class =>
               Frame_Addr (R, Slot);
         end case;
      end Load_Result;

      --  E의 값을 Dst + Offset에 둔다 (스칼라는 저장, 집합체는 복사)
      procedure Store_Value
        (E : Node_Id; Dst : Temp; Offset : Natural; R : Temp)
      is
         T : constant Type_Id := Type_Of (E);
      begin
         if Kind (E) = N_Unwritten then
            --  unwritten의 값은 정하지 않았다: 쓰지 않는다 (§6.2.7)
            return;
         end if;
         Consume (E);
         case Class_Of (T) is
            when Nothing =>
               Effect (E);
            when Scalar_Class =>
               Check_Temp (E, R);
               Value (E, R);
               M.Store_Field (R, Dst, Offset, Shape (E, T));
            when Aggregate_Class =>
               Check_Temp (E, R + 1);
               Value (E, R);
               M.Add_Immediate (R + 1, Dst, Offset);
               Copy_Of (R + 1, R, T);
         end case;
         Release (E, R);
      end Store_Value;

      --  식 창 옮기기: Temp R에서 평가할 식에 남은 Temp가 모자랄 만하면 0 ..
      --  R - 1을 스택에 밀어 두고 0부터 평가해 R로 옮긴다. 잎 식(Temp
      --  하나)은 R, R + 1만 있으면 되고, 나머지 구성은 R .. R + 4를 쓴다.
      function Leaf (N : Node_Id) return Boolean is
        (Get (N).Kind in N_Name | N_Int_Lit | N_Char_Lit | N_Intrinsic
         and then Class_Of (Type_Of (N)) = Scalar_Class);

      function Must_Rebase (N : Node_Id; R : Temp) return Boolean is
        (R > 0 and then Natural (R) >= M.Max_Temps
                          - (if Leaf (N) then 2 else 4));

      procedure Rebased
        (N : Node_Id; R : Temp;
         Eval : not null access procedure (N : Node_Id; R : Temp)) is
      begin
         for K in 0 .. Integer (R) - 1 loop
            M.Save_Temp (Temp (K));
         end loop;
         Eval (N, 0);
         M.Move (R, 0);
         for K in reverse 0 .. Integer (R) - 1 loop
            M.Restore_Temp (Temp (K));
         end loop;
      end Rebased;

      --  객체 식의 주소. 집합체 값이면 그 값이 있는 곳의 주소.
      procedure Address (N : Node_Id; R : Temp) is
         Rec : constant Node := Get (N);
      begin
         if Must_Rebase (N, R) then
            Rebased (N, R, Address'Access);
            return;
         end if;
         Check_Temp (N, R);
         case Rec.Kind is
            when N_Name =>
               if Is_Static (N) then
                  Static_Object_Address (N, R);
               else
                  Frame_Addr (R, Slot_Of (N));
               end if;
            when N_Unary =>
               if Rec.Op = P_Star then
                  Value (Rec.A, R);
               else
                  Value (N, R);
               end if;
            when N_Field =>
               if Kind (Type_Of (Rec.A)) = Ty_Slice then
                  --  slice 참조 객체의 .ptr, .len (§8.2.5)
                  Address (Rec.A, R);
                  if Idents.Image (Rec.Name) = "len" then
                     M.Add_Immediate (R, R, 8);
                  end if;
                  return;
               end if;
               declare
                  Base_T : constant Type_Id := Type_Of (Rec.A);
                  Target : constant Type_Id :=
                    (if Kind (Base_T) = Ty_Ref then Types.Get (Base_T).Target
                     else Base_T);
                  Offset : constant Natural :=
                    (if Layout_Slots.Contains (Target) then 0
                     else KSA.Field_Offset (Target, Rec.Sym));
               begin
                  if Kind (Base_T) = Ty_Ref then
                     --  참조 투명성: 참조의 값이 곧 객체의 주소
                     Value (Rec.A, R);
                  else
                     Address (Rec.A, R);
                  end if;
                  if Layout_Slots.Contains (Target) then
                     Check_Temp (N, R + 1);
                     Field_Off_Into (Target, Rec.Sym, R + 1);
                     M.Arith (Add, R, R, R + 1, Word);
                  elsif Offset > 0 then
                     M.Add_Immediate (R, R, Offset);
                  end if;
               end;
            when others =>
               if Is_Aggregate (Type_Of (N)) then
                  Value (N, R);
               else
                  Unimplemented (N, "addresses of this expression");
               end if;
         end case;
      end Address;

      --  variant 값의 판별자를 R에 (void 판별자는 0)
      procedure Discriminant (N : Node_Id; R : Temp) is
         T : constant Type_Id := Type_Of (N);
      begin
         Value (N, R);
         if Is_Aggregate (T) then
            if KSA.Disc_Type (T) = Void then
               M.Load_Immediate (R, 0);
            else
               M.Load_Field (R, R, 0, Shape (N, KSA.Disc_Type (T)));
            end if;
         end if;
      end Discriminant;

      --  판별자 R이 성공 쪽인지 보고 Target으로 분기
      procedure Branch_On_Side
        (T : Type_Id; R : Temp; When_Pass : Boolean; Target : Label;
         At_Node : Node_Id)
      is
         --  contract는 성공 쪽이 wild가 아닌 변형이고 contract!는 실패
         --  쪽이 그렇다: 그 변형의 값과 같은지로 판정한다
         Inverted : constant Boolean :=
           Kind (T) = Ty_Composite and then Info (T).Inverted;
         Fixed    : constant Positive := Side_Variant (T, not Inverted);
         Value    : constant Long_Long_Integer := Variant_Value (T, Fixed);
         Equal    : constant Boolean := When_Pass /= Inverted;
      begin
         if Value in 0 .. 4095 then
            M.Test_And_Branch (R, Natural (Value), Equal, Target);
         else
            Check_Temp (At_Node, R + 1);
            M.Load_Immediate (R + 1, Bits (Value));
            M.Compare_And_Branch (R, R + 1, (if Equal then Eq else Ne),
                                  Target);
         end if;
      end Branch_On_Side;

      --  contract가 성공 쪽이면 1, 아니면 0
      procedure Success_Flag (N : Node_Id; R : Temp) is
         Fail_L : constant Label := M.New_Label;
         Done_L : constant Label := M.New_Label;
      begin
         if Must_Rebase (N, R) then
            Rebased (N, R, Success_Flag'Access);
            return;
         end if;
         Branch (N, Fail_L, When_Pass => False, R => R);
         M.Load_Immediate (R, 1);
         M.Jump (Done_L);
         M.Place (Fail_L);
         M.Load_Immediate (R, 0);
         M.Place (Done_L);
      end Success_Flag;

      --  호출. 결과는 Want_Result일 때 R에 남는다 (집합체면 그 주소).
      --  제네릭 서브루틴의 인스턴스: 호출이 요청하면 나중에 만든다
      type Instance is record
         Fn    : Node_Id;
         Args  : Types.Type_Vectors.Vector;
         Label : Unbounded_String;
         --  제네릭 protocol의 기본 본문: protocol 매개변수와 인자 (§9.3)
         PGens : Types.Type_Vectors.Vector;
         PArgs : Types.Type_Vectors.Vector;
      end record;
      package Instance_Vectors is new Ada.Containers.Vectors
        (Positive, Instance);
      Instances : Instance_Vectors.Vector;

      function Sub_All (V : Types.Type_Vectors.Vector)
                        return Types.Type_Vectors.Vector is
         R : Types.Type_Vectors.Vector := V;
      begin
         for A of R loop
            A := Sub (A);
         end loop;
         return R;
      end Sub_All;

      --  제네릭 protocol의 항목을 지금 대입 아래의 인스턴스의 것으로
      function Normalize (S : Symbol_Id) return Symbol_Id is
         PA : Types.Type_Vectors.Vector := Check.Proto_Args (S);
      begin
         if PA.Is_Empty then
            return S;
         end if;
         for A of PA loop
            A := Sub (A);
         end loop;
         return Check.Instance_Item (S, PA);
      end Normalize;

      function Request (Callee : Symbol_Id; Args : Types.Type_Vectors.Vector)
                        return String
      is
         Name : Unbounded_String :=
           To_Unbounded_String
             ("kg_" & Idents.Image (Symbols.Get (Callee).Name) & "_"
              & Img (Natural (Callee)));
      begin
         for A of Args loop
            declare
               Img : String := Image (A);
            begin
               for C of Img loop
                  if C not in 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' then
                     C := '_';
                  end if;
               end loop;
               Append (Name, "__" & Img);
            end;
         end loop;
         for I of Instances loop
            if I.Label = Name then
               return To_String (Name);
            end if;
         end loop;
         Instances.Append
           (Instance'(Node_Id (Symbols.Get (Callee).Decl), Args, Name,
                      Check.Proto_Gens (Callee), Check.Proto_Args (Callee)));
         return To_String (Name);
      end Request;

      ------------------------------------------------------------------
      --  디스크립터와 dyn 디스패치 (§9.5, §9.6)

      function San (S : String) return String is
         R : String := S;
      begin
         for C of R loop
            if C not in 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' then
               C := '_';
            end if;
         end loop;
         return R;
      end San;

      type Desc_Request is record
         T     : Type_Id;
         P     : Natural;           --  protocol (타입 디스크립터면 0)
         S     : Symbol_Id;         --  thunk의 항목 (아니면 No_Symbol)
         Label : Unbounded_String;
      end record;
      package Desc_Vectors is new Ada.Containers.Vectors
        (Positive, Desc_Request);
      Type_Descs, Proto_Descs, Arith_Descs : Desc_Vectors.Vector;
      --  lowered 진입점을 낼 제네릭 서브루틴 (§4.10.2)
      Lowered_Fns : Desc_Vectors.Vector;

      function Want (List : in out Desc_Vectors.Vector; R : Desc_Request)
                     return String is
      begin
         for X of List loop
            if X.Label = R.Label then
               return To_String (R.Label);
            end if;
         end loop;
         List.Append (R);
         return To_String (R.Label);
      end Want;

      function Type_Desc (T : Type_Id) return String is
        (Want (Type_Descs,
               (T, 0, No_Symbol,
                To_Unbounded_String (Data_Label ("ktd_" & San (Image (T)))))));

      function Proto_Desc (T : Type_Id; P : Natural) return String is
        (Want (Proto_Descs,
               (T, P, No_Symbol,
                To_Unbounded_String
                  (Data_Label ("kpd_" & San (Image (T)) & "_" & Img (P))))));

      --  산술 디스크립터 (§9.5.2)
      function Arith_Desc (T : Type_Id) return String is
        (Want (Arith_Descs,
               (T, 0, No_Symbol,
                To_Unbounded_String (Data_Label ("kad_" & San (Image (T)))))));

      --  제네릭 서브루틴 S의 lowered 진입점
      function Lowered_Entry (S : Symbol_Id) return String is
        (Want (Lowered_Fns,
               (No_Type, 0, S,
                To_Unbounded_String ("kl_" & Img (Natural (S))))));

      --  데이터 안의 64비트 주소
      --  Target은 데이터 레이블이면 그대로, 함수면 Asm_Symbol을 거친 이름
      procedure Put_Pointer (Kind : Sections.Section_Kind; Target : String)
      is
         Off : constant Natural := Sections.Size (Obj, Kind);
      begin
         for I in 1 .. 8 loop
            Sections.Append (Obj, Kind, 0);
         end loop;
         Obj.Relocs.Append
           (Sections.Relocation'
              (Section => Kind, Offset => Off, Kind => Sections.Abs64,
               Target => Sections.Lookup (Obj, Target)));
      end Put_Pointer;

      procedure Put_Word64 (Kind : Sections.Section_Kind; V : Natural) is
         W : Natural := V;
      begin
         for I in 1 .. 8 loop
            Sections.Append (Obj, Kind, Sections.Byte (W mod 256));
            W := W / 256;
         end loop;
      end Put_Word64;

      procedure Align_Section (Kind : Sections.Section_Kind; A : Positive) is
      begin
         while Sections.Size (Obj, Kind) mod A /= 0 loop
            Sections.Append (Obj, Kind, 0);
         end loop;
      end Align_Section;

      Helpers_Done : Boolean := False;
      Empty_Wanted : Boolean := False;

      --  아무것도 하지 않는 소멸 진입점과 크기 0인 immortal object
      procedure Need_Helpers is
      begin
         if Helpers_Done then
            return;
         end if;
         Helpers_Done := True;
         M.Begin_Function (Asm_Symbol ("kd_noop"), Global => False,
                           Frame_Size => 0);
         M.End_Function;
         Align_Section (Sections.Const, 8);
         Sections.Define (Obj, Data_Label ("kd_empty"),
                          Sections.Const, Sections.Size (Obj, Sections.Const),
                          False);
         Put_Word64 (Sections.Const, 0);
      end Need_Helpers;

      --  타입 디스크립터 (§9.5.1)
      procedure Emit_Type_Desc (R : Desc_Request) is
         Args : constant String := To_String (R.Label) & "_args";
         Inst : constant Boolean :=
           Kind (R.T) = Ty_Composite and then Info (R.T).Template /= 0;
      begin
         Need_Helpers;
         if Inst then
            --  field 3: 제네릭 인자 벡터 (§9.5.1, §4.10.2 zone 3) — 매개변수
            --  마다 type 디스크립터, 이어서 bound의 protocol 디스크립터
            declare
               Ps : constant Types.Type_Vectors.Vector :=
                 Info (Types.Template_Of (R.T)).Generics;
               As : constant Types.Type_Vectors.Vector := Info (R.T).Args;
            begin
               Align_Section (Sections.Ptr_Data, 8);
               Sections.Define (Obj, Args, Sections.Ptr_Data,
                                Sections.Size (Obj, Sections.Ptr_Data), False);
               for I in 1 .. Natural (Ps.Length) loop
                  --  zone 3과 같은 차례: type 디스크립터, bound 원소마다 그
                  --  디스크립터 (§6.13.2, §4.10.2)
                  Put_Pointer (Sections.Ptr_Data, Type_Desc (As (I)));
                  for C of Check.Bound_Elements (Ps (I)) loop
                     if C > 0 then
                        Put_Pointer (Sections.Ptr_Data,
                                     Proto_Desc (As (I), C));
                     elsif C >= -3 then
                        Put_Pointer (Sections.Ptr_Data, Arith_Desc (As (I)));
                     else
                        Empty_Wanted := True;
                        Put_Pointer
                          (Sections.Ptr_Data, Data_Label ("kd_empty"));
                     end if;
                  end loop;
               end loop;
            end;
         end if;
         Align_Section (Sections.Ptr_Data, 8);
         Sections.Define (Obj, To_String (R.Label), Sections.Ptr_Data,
                          Sections.Size (Obj, Sections.Ptr_Data), False);
         Put_Word64 (Sections.Ptr_Data, KSA.Size (R.T));
         Put_Word64 (Sections.Ptr_Data, KSA.Align (R.T));
         Put_Pointer (Sections.Ptr_Data,
                      (if Needs_Destroy (R.T) then Destroy_Entry (R.T)
                       else Asm_Symbol ("kd_noop")));
         Put_Pointer (Sections.Ptr_Data,
                      (if Inst then Args else Data_Label ("kd_empty")));
      end Emit_Type_Desc;

      --  protocol 디스크립터 (§9.5.3): zone 1, zone 2
      --  protocol 메서드 S를 Args (selftype, 메서드의 인자들)로: impl
      --  블록이 준 서브루틴의 진입점. 제네릭 impl 블록의 것이면 그 impl(…)
      --  인자와 메서드 자신의 인자로 인스턴스를 청한다 (§9.1)
      function Impl_Symbol (S : Symbol_Id; Args : Types.Type_Vectors.Vector)
                            return String
      is
         Impl : constant Symbol_Id :=
           Check.Impl_Method (S, Args.First_Element);
         IA   : Types.Type_Vectors.Vector :=
           Check.Impl_Args (S, Args.First_Element);
      begin
         if Types.Get (Type_Id (Symbols.Get (Impl).Ty)).Generics.Is_Empty then
            return Link_Symbol (Impl);
         end if;
         for I in 2 .. Natural (Args.Length) loop
            IA.Append (Args (I));
         end loop;
         return Asm_Symbol (Request (Impl, IA));
      end Impl_Symbol;

      procedure Emit_Proto_Desc (R : Desc_Request) is
      begin
         if Check.Is_Open_Protocol (R.P) then
            Unimplemented (No_Node, "protocol types whose generic arguments"
                           & " name generic parameters (§9.6)");
         end if;
         Align_Section (Sections.Ptr_Data, 8);
         Sections.Define (Obj, To_String (R.Label), Sections.Ptr_Data,
                          Sections.Size (Obj, Sections.Ptr_Data), False);
         for Q of Check.Supers_Of (R.P) loop
            Put_Pointer (Sections.Ptr_Data, Proto_Desc (R.T, Natural (Q)));
         end loop;
         for S of Check.Items_Of (R.P) loop
            --  selftype을 R.T로 고정한 lowered 진입점 (§9.5.4)
            Put_Pointer
              (Sections.Ptr_Data,
               Asm_Symbol
                 (Want (Lowered_Fns,
                        (R.T, R.P, Symbol_Id (S),
                         To_Unbounded_String
                           ("klp_" & San (Image (R.T)) & "_"
                            & Img (Natural (S)))))));
         end loop;
         --  zone 3: 그 타입의 implanted constant의 객체 (§9.5.3)
         for C of Check.Consts_Of (R.P) loop
            declare
               X : constant Symbol_Id :=
                 Check.Impl_Method (Symbol_Id (C), R.T);
            begin
               if X = No_Symbol then
                  Unimplemented (No_Node, "zone 3 of protocol descriptors:"
                                 & " this implanted constant (§9.5.3)");
               end if;
               Put_Pointer (Sections.Ptr_Data, Static_Label (Natural (X)));
            end;
         end loop;
      end Emit_Proto_Desc;

      --  dyn receiver의 넓은 참조 주소를 둔 자리 (lowered 호출 동안)
      Dyn_W_Slot : Natural := 0;

      --  인자 A를 받는 타입 매개변수 G의 bound 원소 K의 디스크립터를 Dst에
      --  (zone 3, §4.10.1)
      procedure Bound_Desc (A : Type_Id; Code : Integer; Dst : Temp;
                            At_N : Node_Id) is
      begin
         if Kind (A) = Ty_Dyn and then Dyn_W_Slot /= 0 and then Code > 0 then
            --  dyn receiver: 넓은 참조의 protocol 디스크립터에서 상위로
            declare
               Path : Nat_Vectors.Vector;
               function Find (From : Natural) return Boolean is
               begin
                  if From = Code then
                     return True;
                  end if;
                  declare
                     Sup : constant Types.Type_Vectors.Vector :=
                       Check.Supers_Of (From);
                  begin
                     for J in 1 .. Natural (Sup.Length) loop
                        Path.Append (J - 1);
                        if Find (Natural (Sup.Element (J))) then
                           return True;
                        end if;
                        Path.Delete_Last;
                     end loop;
                  end;
                  return False;
               end Find;
            begin
               if not Find (Types.Get (A).Index) then
                  raise Program_Error;
               end if;
               M.Load_Frame (Dst, Dyn_W_Slot, Word);
               M.Load_Field (Dst, Dst, 16, Word);
               for J of Path loop
                  M.Load_Field (Dst, Dst, 8 * J, Word);
               end loop;
               return;
            end;
         elsif Code > 0 and then not Types.Is_Open (A) then
            --  protocol의 인자도 이 인스턴스의 것으로 (§9.5.4)
            M.Data_Address
              (Dst, Proto_Desc
                      (A, Check.Substitute_Protocol (Code, Cur_Params,
                                                     Cur_Args)));
            return;
         elsif Code in -3 .. -1 and then not Types.Is_Open (A) then
            M.Data_Address (Dst, Arith_Desc (A));
            return;
         elsif Code < -3 then
            --  kd_empty는 서브루틴 사이에서 낸다
            Empty_Wanted := True;
            M.Data_Address (Dst, Data_Label ("kd_empty"));
            return;
         elsif Kind (A) = Ty_Param then
            --  받은 디스크립터를 그대로, 또는 상위 protocol로 내려가서
            declare
               Mine : constant Check.Bound_Codes := Check.Bound_Elements (A);
            begin
               for K in Mine'Range loop
                  if Mine (K) = Code
                    or else (Code in -3 .. -1 and then Mine (K) in -3 .. -1)
                  then
                     M.Load_Frame (Dst, Env_Bound (Bound_Key (A, K)), Word);
                     return;
                  end if;
               end loop;
               if Code > 0 then
                  for K in Mine'Range loop
                     if Mine (K) > 0 then
                        declare
                           Path : Nat_Vectors.Vector;
                           function Find (From : Natural) return Boolean is
                           begin
                              if From = Code then
                                 return True;
                              end if;
                              declare
                                 Sup : constant Types.Type_Vectors.Vector :=
                                   Check.Supers_Of (From);
                              begin
                                 for J in 1 .. Natural (Sup.Length) loop
                                    Path.Append (J - 1);
                                    if Find (Natural (Sup.Element (J))) then
                                       return True;
                                    end if;
                                    Path.Delete_Last;
                                 end loop;
                              end;
                              return False;
                           end Find;
                        begin
                           if Find (Mine (K)) then
                              M.Load_Frame
                                (Dst, Env_Bound (Bound_Key (A, K)), Word);
                              for J of Path loop
                                 M.Load_Field (Dst, Dst, 8 * J, Word);
                              end loop;
                              return;
                           end if;
                        end;
                     end if;
                  end loop;
               end if;
            end;
         end if;
         if Env_Sub_Prd.Contains (Sub_Key (A, Code)) then
            --  받은 subject bound의 protocol 디스크립터
            M.Load_Frame (Dst, Env_Sub_Prd (Sub_Key (A, Code)), Word);
            return;
         end if;
         Unimplemented (At_N, "the descriptor of " & Types.Image (A)
                        & " for a lowered invocation (§4.10.1)");
      end Bound_Desc;

      --  인자 A의 type 디스크립터
      procedure Type_Desc_Into (A : Type_Id; Dst : Temp; At_N : Node_Id) is
      begin
         if Kind (A) = Ty_Dyn and then Dyn_W_Slot /= 0 then
            M.Load_Frame (Dst, Dyn_W_Slot, Word);
            M.Load_Field (Dst, Dst, 8, Word);
         elsif not Types.Is_Open (A) then
            M.Data_Address (Dst, Type_Desc (A));
         elsif Kind (A) = Ty_Param and then Env_Tyd.Contains (A) then
            M.Load_Frame (Dst, Env_Tyd (A), Word);
         elsif Env_Sub_Tyd.Contains (A) then
            M.Load_Frame (Dst, Env_Sub_Tyd (A), Word);
         else
            Unimplemented (At_N, "assembled type descriptors of "
                           & Types.Image (A) & " (§4.10.1)");
         end if;
      end Type_Desc_Into;

      --  lowered 호출. Target_Label이 비면 Callee_Slots의 포인터를, Prd가
      --  참이면 protocol 디스크립터에서 얻은 진입점을 부른다.
      --  부르는 서브루틴의 subject bound를 이 호출의 인자로 (§9.4.2)
      function Call_Subjects
        (N : Node_Id; Gens, Args : Types.Type_Vectors.Vector)
         return Check.Subject_Pair_Vectors.Vector is
         R : Check.Subject_Pair_Vectors.Vector;
      begin
         if not Direct_Call (N) then
            --  포인터의 타입이 subject bound를 지닌다
            declare
               FT : constant Type_Rec := Types.Get (Raw_Type (Get (N).A));
            begin
               for I in 1 .. Natural (FT.Subjects.Length) / 2 loop
                  R.Append
                    (Check.Subject_Pair'
                       (Sub (Types.Substitute (FT.Subjects (2 * I - 1),
                                               Gens, Args)),
                        Check.Substitute_Protocol
                          (Natural (FT.Subjects.Element (2 * I)), Gens,
                           Args)));
               end loop;
            end;
            return R;
         end if;
         declare
            S : constant Symbol_Id :=
              (if Is_Proto_Call (N) then Template_Item (Callee_Sym (N))
               else Callee_Sym (N));
         begin
            if Symbols.Get (S).Decl = 0 then
               return R;
            end if;
            for X of Check.Subjects_Of (Node_Id (Symbols.Get (S).Decl)) loop
               R.Append
                 (Check.Subject_Pair'
                    (Sub (Types.Substitute (X.T, Gens, Args)),
                     Check.Substitute_Protocol (X.P, Gens, Args)));
            end loop;
         end;
         return R;
      end Call_Subjects;

      procedure Lowered_Invoke (N : Node_Id; R : Temp; Want_Result : Boolean;
                                Target_Label : String;
                                Gens, Args : Types.Type_Vectors.Vector;
                                Params : Types.Type_Vectors.Vector;
                                Ret : Type_Id;
                                Entry_Of : access procedure (Dst : Temp)
                                  := null)
      is
         Rec   : constant Node := Get (N);
         Count : constant Natural := Rec.List.Count;
         Subs  : constant Check.Subject_Pair_Vectors.Vector :=
           Call_Subjects (N, Gens, Args);
         --  4층(둘러싼 protocol의 매개변수)은 3층(subject bound) 뒤에
         N_Trail : constant Natural := Natural (Proto_Level (N).Length);
         Z3    : constant Natural :=
           Zone3_Count (Gens) + 2 * Natural (Subs.Length);
         Base  : constant Natural := Lowered_Slots (N);
         Total : constant Natural := 1 + Count + Z3;
         Infos : Calling.Arg_Array (1 .. Total);
         Locs  : Calling.Location_Array (1 .. Total);
         Stack : Natural;
         Vals  : Nat_Vectors.Vector;   --  zone 3 값을 둔 칸 (프레임)
         Closed : array (1 .. Count) of Boolean := [others => False];
         RT    : constant Type_Id := Ret;

         function Arg_Slot (I : Positive) return Natural is
           (Base - 8 * I);
      begin
         for T in 0 .. Integer (R) - 1 loop
            M.Save_Temp (Temp (T));
         end loop;
         if Target_Label = "" and then Entry_Of = null then
            Value (Rec.A, 0);
            M.Store_Frame (0, Callee_Slots (N), Word);
         end if;
         Dyn_W_Slot :=
           (if not Args.Is_Empty and then Kind (Args.First_Element) = Ty_Dyn
            then Dyn_Slots (N) else 0);
         --  zone 2: 열린 매개변수는 값을 둔 자리의 주소
         for I in 1 .. Count loop
            declare
               A : constant Node_Id := Item (Rec.List, I);
               T : constant Type_Id := Type_Of (A);
            begin
               Consume (A);
               if I = 1 and then Dyn_W_Slot /= 0 then
                  --  dyn receiver: 얇은 참조를 self의 자리에 (§9.6)
                  Value (A, 0);
                  M.Store_Frame (0, Dyn_W_Slot, Word);
                  M.Load_Field (0, 0, 0, Word);
                  Frame_Addr (1, Lowered_Args (A));
                  M.Store_Field (0, 1, 0, Word);
                  M.Store_Frame (1, Arg_Slot (I), Word);
               elsif I <= Natural (Params.Length)
                 and then Types.Is_Open (Params (I))
               then
                  case Class_Of (T) is
                     when Aggregate_Class =>
                        Value (A, 0);
                        Frame_Addr (1, Lowered_Args (A));
                        Copy_Of (1, 0, T);
                     when Scalar_Class =>
                        Value (A, 0);
                        Frame_Addr (1, Lowered_Args (A));
                        M.Store_Field (0, 1, 0, Shape (A, T));
                     when Nothing =>
                        Effect (A);
                        Frame_Addr (1, Lowered_Args (A));
                  end case;
                  Release (A, 0);
                  M.Store_Frame (1, Arg_Slot (I), Word);
               elsif Class_Of (T) = Scalar_Class then
                  Value (A, 0);
                  Release (A, 0);
                  M.Store_Frame (0, Arg_Slot (I), Word);
               elsif Class_Of (T) = Aggregate_Class then
                  --  닫힌 집합체: 평가한 때의 값을 복사본에 두고 그 주소를
                  Value (A, 0);
                  Frame_Addr (1, Lowered_Args (A));
                  Copy_Of (1, 0, T);
                  Release (A, 0);
                  M.Store_Frame (1, Arg_Slot (I), Word);
               else
                  Effect (A);
                  M.Load_Immediate (0, 0);
                  M.Store_Frame (0, Arg_Slot (I), Word);
               end if;
            end;
         end loop;
         --  zone 3: 디스크립터와 의존 값. 칸은 인자 칸 아래의 Value 열을
         --  쓴다 (Lowered_Slots에 함께 잡았다)
         declare
            K : Natural := 0;
            procedure Put (Fill : access procedure (Dst : Temp)) is
               Slot : constant Natural := Base - 8 * (Count + 1 + K);
            begin
               Fill (0);
               M.Store_Frame (0, Slot, Word);
               Vals.Append (Slot);
               K := K + 1;
            end Put;
            procedure Put_Subjects is
            begin
               for X of Subs loop
                  declare
                     procedure F (Dst : Temp) is
                     begin
                        Type_Desc_Into (X.T, Dst, N);
                     end F;
                     procedure FP (Dst : Temp) is
                     begin
                        Bound_Desc (X.T, X.P, Dst, N);
                     end FP;
                  begin
                     Put (F'Access);
                     Put (FP'Access);
                  end;
               end loop;
            end Put_Subjects;
         begin
            for I in 1 .. Natural (Gens.Length) loop
               if I = Natural (Gens.Length) - N_Trail + 1 then
                  Put_Subjects;
               end if;
               declare
                  G : constant Type_Id := Gens (I);
                  A : constant Type_Id := Args (I);
               begin
                  if Types.Is_Dep (G) then
                     declare
                        procedure F (Dst : Temp) is
                        begin
                           if Kind (A) = Ty_Value then
                              M.Load_Immediate
                                (Dst, Interfaces.Unsigned_64'Mod
                                        (Types.Get (A).Value));
                           elsif Env_Dep.Contains (A) then
                              M.Load_Frame (Dst, Env_Dep (A), Word);
                           else
                              Unimplemented (N, "this dependence argument of"
                                             & " a lowered invocation");
                           end if;
                        end F;
                     begin
                        Put (F'Access);
                     end;
                  else
                     declare
                        procedure F (Dst : Temp) is
                        begin
                           Type_Desc_Into (A, Dst, N);
                        end F;
                     begin
                        Put (F'Access);
                     end;
                     for C of Check.Bound_Elements (G) loop
                        declare
                           procedure F (Dst : Temp) is
                           begin
                              Bound_Desc (A, C, Dst, N);
                           end F;
                        begin
                           Put (F'Access);
                        end;
                     end loop;
                  end if;
               end;
            end loop;
            if N_Trail = 0 then
               Put_Subjects;
            end if;
         end;
         --  자리를 정해 넣는다: 모두 고정 매개변수. %void와 디스크립터는
         --  Word, 닫힌 zone 2 매개변수는 그 타입대로 (§4.10.2)
         for I in 1 .. Total loop
            Infos (I) := Word_Arg;
         end loop;
         for I in 1 .. Count loop
            Closed (I) :=
              not (I = 1 and then Dyn_W_Slot /= 0)
              and then not (I <= Natural (Params.Length)
                            and then Types.Is_Open (Params (I)));
            if Closed (I) then
               Infos (1 + I) := Abi_Of (Type_Of (Item (Rec.List, I)));
            end if;
         end loop;
         Convention.Lay_Out (Infos, Locs, Stack);
         M.Reserve_Outgoing (Stack);
         declare
            procedure Place (I : Positive; Src : Temp) is
            begin
               if I in 2 .. 1 + Count and then Closed (I - 1) then
                  Put_Fixed_Arg (Locs (I), Type_Of (Item (Rec.List, I - 1)),
                                 Src, 1);
                  return;
               end if;
               case Locs (I).Kind is
                  when Calling.In_Register =>
                     M.Move_To_Argument (Locs (I).Index, Src);
                  when Calling.On_Stack =>
                     M.Store_Outgoing (Src, Locs (I).Offset, Word);
               end case;
            end Place;
         begin
            --  스택 칸부터 (레지스터를 덮지 않게)
            for Pass in 1 .. 2 loop
               for I in 1 .. Total loop
                  if (Pass = 1) = Calling."=" (Locs (I).Kind,
                                               Calling.On_Stack)
                  then
                     if I = 1 then
                        if Node_Temps.Contains (N) then
                           Frame_Addr (0, Node_Temps (N));
                        else
                           Frame_Addr (0, Base);
                        end if;
                     elsif I <= 1 + Count then
                        M.Load_Frame (0, Arg_Slot (I - 1), Word);
                     else
                        M.Load_Frame (0, Vals (I - 1 - Count), Word);
                     end if;
                     Place (I, 0);
                  end if;
               end loop;
            end loop;
         end;
         if Entry_Of /= null then
            Entry_Of (1);
            M.Call_Register (1);
         elsif Target_Label /= "" then
            M.Call (Target_Label);
         else
            M.Load_Frame (1, Callee_Slots (N), Word);
            M.Call_Register (1);
         end if;
         M.Release_Outgoing (Stack);
         Dyn_W_Slot := 0;
         for T in reverse 0 .. Integer (R) - 1 loop
            M.Restore_Temp (Temp (T));
         end loop;
         if not Want_Result then
            return;
         elsif Node_Temps.Contains (N) then
            Frame_Addr (R, Node_Temps (N));
         elsif Class_Of (RT) = Scalar_Class then
            M.Load_Frame (R, Base, Shape (N, RT));
         end if;
      end Lowered_Invoke;

      --  T의 값을 소멸하는 진입점: 소멸자를 부른 뒤 구성 객체를 정한
      --  순서대로 소멸한다 (§8.8.1)
      procedure Emit_Destroy (T : Type_Id) is
         Slot : Natural;

         procedure Part (FT : Type_Id; Off : Natural) is
         begin
            if Needs_Destroy (FT) then
               M.Load_Frame (0, Slot, Word);
               if Off /= 0 then
                  M.Add_Immediate (0, 0, Off);
               end if;
               M.Move_To_Argument (0, 0);
               M.Call (Destroy_Entry (FT));
            end if;
         end Part;

         function Payload (V : Positive) return Types.Type_Vectors.Vector is
            R : Types.Type_Vectors.Vector;
         begin
            if Kind (T) = Ty_Verdict then
               R.Append (if V = 1 then Types.Get (T).Pass
                         else Types.Get (T).Fail);
            else
               for F of Types.Variant (T, V).Fields loop
                  R.Append (F.Ty);
               end loop;
            end if;
            return R;
         end Payload;
      begin
         Frame_Top := 0;
         Slot := Allocate_Slot (8, 8);
         M.Begin_Function (Asm_Symbol (Destroy_Label (T)), Global => False,
                           Frame_Size => 16);
         M.Move_From_Argument (0, 0);
         M.Store_Frame (0, Slot, Word);
         if Kind (T) = Ty_Composite and then Info (T).Destruct /= 0 then
            M.Move_To_Argument (0, 0);
            M.Call (Asm_Symbol (Destructor_Label (T)));
         end if;
         if Kind (T) = Ty_Anon then
            for I in reverse 1 .. Natural (Types.Get (T).Params.Length) loop
               Part (Types.Get (T).Params (I), KSA.Field_Offset (T, I));
            end loop;
         elsif Kind (T) = Ty_Array then
            for I in reverse 0 .. Types.Get (T).Length - 1 loop
               Part (Types.Get (T).Target,
                     I * KSA.Size (Types.Get (T).Target));
            end loop;
         elsif Is_Variant (T) then
            declare
               Count : constant Natural :=
                 (if Kind (T) = Ty_Verdict then 2
                  else Natural (Info (T).Variants.Length));
               Disc  : constant Type_Id := KSA.Disc_Type (T);
            begin
               for V in 1 .. Count loop
                  declare
                     P    : constant Types.Type_Vectors.Vector := Payload (V);
                     Skip : constant Label := M.New_Label;
                     Wild : constant Boolean :=
                       Kind (T) /= Ty_Verdict
                       and then Types.Variant (T, V).Wild;
                  begin
                     if (for some F of P => Needs_Destroy (F)) then
                        if Disc /= Void then
                           M.Load_Frame (1, Slot, Word);
                           M.Load_Field
                             (1, 1, 0, Shape (No_Node, Disc));
                           for W in 1 .. Count loop
                              if (if Wild then W /= V else W = V) then
                                 M.Load_Immediate
                                   (2, Bits (Variant_Value (T, W)));
                                 M.Compare_And_Branch
                                   (1, 2, (if Wild then Eq else Ne), Skip);
                              end if;
                           end loop;
                        end if;
                        for F in reverse 1 .. Natural (P.Length) loop
                           Part (P (F), KSA.Variant_Field_Offset (T, V, F));
                        end loop;
                        M.Place (Skip);
                     end if;
                  end;
               end loop;
            end;
         elsif Kind (T) = Ty_Composite then
            for I in reverse 1 .. Natural (Info (T).Fields.Length) loop
               Part (Types.Field (T, I).Ty, KSA.Field_Offset (T, I));
            end loop;
         end if;
         M.End_Function;
      end Emit_Destroy;

      procedure Invoke (N : Node_Id; R : Temp; Want_Result : Boolean) is
         Rec    : constant Node := Get (N);
         Xlat   : constant Boolean :=
           Kind (Rec.A) = N_Name and then Get (Rec.A).Sym /= 0
           and then Symbols.Get (Symbol_Id (Get (Rec.A).Sym)).Xlat;
         Callee : constant Symbol_Id :=
           (if Kind (Rec.A) = N_Name and then Get (Rec.A).Sym /= 0
              and then Check.Is_Protocol_Method (Symbol_Id (Get (Rec.A).Sym))
            then Normalize (Symbol_Id (Get (Rec.A).Sym))
            else Symbol_Id (Get (Rec.A).Sym));
         Raw    : constant Type_Rec := Types.Get (Type_Of (Rec.A));
         --  제네릭 서브루틴이면 그 인스턴스의 타입 (§4.10)
         Fn     : constant Type_Rec :=
           (if Raw.Generics.Is_Empty then Raw
            else Types.Get (Types.Substitute
                              (Type_Of (Rec.A), Raw.Generics,
                               Sub_All (Check.Instance_Args (N)))));
         Count  : constant Natural := Rec.List.Count;
         --  이름이 서브루틴을 가리키지 않으면 포인터를 거친다 (§6.3.1)
         Direct : constant Boolean :=
           Kind (Rec.A) = N_Name and then Natural (Callee) /= 0
           and then Symbols.Get (Callee).Kind = Sym_Fn;
         Args   : Calling.Arg_Array (1 .. Count);
         Locs   : Calling.Location_Array (1 .. Count);
         Stack  : Natural;
         Pushed : Natural := 0;
         Ret_Regs     : Natural;
         Ret_Hfa      : Natural := 0;
         Ret_Indirect : Boolean;

         function Arg_Type (I : Positive) return Type_Id is
           (Type_Of (Item (Rec.List, I)));

         --  인자 I(값 또는 주소가 Src에)를 제자리에. Spare는 쓸 수 있는
         --  Temp.
         procedure Place_Argument (I : Positive; Src, Spare : Temp) is
            Arg : constant Node_Id := Item (Rec.List, I);
            T   : constant Type_Id := Arg_Type (I);
            L   : constant Calling.Location := Locs (I);
            Ptr : Temp := Src;
         begin
            if Is_Aggregate (T) and then L.By_Reference then
               --  복사본의 주소를 스칼라처럼 넘긴다
               Check_Temp (Arg, Spare);
               Frame_Addr (Spare, Arg_Copies (Arg));
               Copy_Of (Spare, Src, T);
               Ptr := Spare;
            elsif Is_Aggregate (T) and then L.Fp then
               --  HFA: 원소마다 부동소수점 레지스터 하나
               Check_Temp (Arg, Spare);
               declare
                  E : constant Type_Id := Hfa_Elem (T);
               begin
                  for K in 0 .. L.Count - 1 loop
                     M.Load_Field (Spare, Src, K * KSA.Size (E),
                                   Shape (Arg, E));
                     M.Move_To_Fp_Argument (L.Index + K, Spare, Reg_Bits (E));
                  end loop;
               end;
               return;
            elsif Is_Aggregate (T) then
               Check_Temp (Arg, Spare);
               case L.Kind is
                  when Calling.In_Register =>
                     for K in 0 .. L.Count - 1 loop
                        M.Load_Bytes
                          (Spare, Src, 8 * K,
                           Natural'Min (8, KSA.Size (T) - 8 * K));
                        M.Move_To_Argument (L.Index + K, Spare);
                     end loop;
                  when Calling.On_Stack =>
                     M.Stack_Address (Spare, L.Offset);
                     Copy_Of (Spare, Src, T);
               end case;
               return;
            elsif Class_Of (T) = Nothing then
               return;
            end if;
            case L.Kind is
               when Calling.On_Stack =>
                  M.Store_Outgoing
                    (Ptr, L.Offset,
                     (if Args (I).Variadic or else L.By_Reference then Word
                      else Shape (Arg, T)));
               when Calling.In_Register =>
                  if L.Fp then
                     M.Move_To_Fp_Argument (L.Index, Ptr, Reg_Bits (T));
                  else
                     M.Move_To_Argument (L.Index, Ptr);
                  end if;
            end case;
         end Place_Argument;

      begin
         if Xlat and then not Helper then
            --  번역 시점에 평가한 값 (§10.5)
            if Want_Result and then Class_Of (Fn.Ret) /= Nothing then
               M.Data_Address (R, Root_Label (N));
               if Class_Of (Fn.Ret) = Scalar_Class then
                  M.Load_Field (R, R, 0, Shape (N, Fn.Ret));
               end if;
            end if;
            return;
         elsif Lowered_Slots.Contains (N) then
            declare
               Gens : constant Types.Type_Vectors.Vector :=
                 Types.Type_Vectors."&" (Raw.Generics, Proto_Level (N));
               As   : constant Types.Type_Vectors.Vector :=
                 Types.Type_Vectors."&" (Sub_All (Check.Instance_Args (N)),
                                         Sub_All (Proto_Level_Args (N)));
               Ret  : constant Type_Id :=
                 Types.Substitute (Raw.Ret, Gens, As);
            begin
               if not Direct then
                  Lowered_Invoke (N, R, Want_Result, "", Gens, As,
                                  Declared_Params (N), Ret);
               elsif Check.Is_Protocol_Method (Callee)
                 and then (Types.Is_Open (As.First_Element)
                           or else Kind (As.First_Element) = Ty_Dyn)
               then
                  --  열린 receiver의 protocol 메서드: 받은 protocol
                  --  디스크립터의 필드 (§9.5.3)
                  declare
                     D : constant Natural := Check.Owner_Of (Callee);
                     K : Natural := 0;
                     Items : constant Types.Type_Vectors.Vector :=
                       Check.Items_Of (D);
                     procedure Entry_Of (Dst : Temp) is
                     begin
                        Bound_Desc (As.First_Element, D, Dst, N);
                        M.Load_Field
                          (Dst, Dst,
                           8 * (Natural (Check.Supers_Of (D).Length) + K),
                           Word);
                     end Entry_Of;
                  begin
                     for J in 1 .. Natural (Items.Length) loop
                        if Symbol_Id (Items.Element (J)) = Callee then
                           K := J - 1;
                        end if;
                     end loop;
                     Lowered_Invoke (N, R, Want_Result, "", Gens, As,
                                     Declared_Params (N), Ret,
                                     Entry_Of'Access);
                  end;
               elsif Check.Is_Protocol_Method (Callee) then
                  --  닫힌 receiver, 열린 자기 인자: 그 타입의 디스크립터
                  --  칸과 같은 lowered 진입점
                  Lowered_Invoke
                    (N, R, Want_Result,
                     Asm_Symbol
                       (Want (Lowered_Fns,
                              (As.First_Element, Check.Owner_Of (Callee),
                               Callee,
                               To_Unbounded_String
                                 ("klp_" & San (Image (As.First_Element))
                                  & "_" & Img (Natural (Callee)))))),
                     Gens, As, Declared_Params (N), Ret);
               elsif Symbols.Get (Callee).Imported then
                  if Helper then
                     M.Call (Asm_Symbol ("kxe_forbidden"));
                  else
                     Lowered_Invoke (N, R, Want_Result, Link_Symbol (Callee),
                                     Gens, As, Declared_Params (N), Ret);
                  end if;
               else
                  Lowered_Invoke (N, R, Want_Result,
                                  Asm_Symbol (Lowered_Entry (Callee)),
                                  Gens, As, Declared_Params (N), Ret);
               end if;
            end;
            return;
         end if;
         --  살아 있는 임시값을 보존하면 인자는 Temp 0부터 쓸 수 있다
         for T in 0 .. Integer (R) - 1 loop
            M.Save_Temp (Temp (T));
         end loop;
         if not Direct then
            --  앞쪽 피연산자를 먼저 평가한다 (§2.1.1)
            Value (Rec.A, 0);
            M.Store_Frame (0, Callee_Slots (N), Word);
         end if;
         for I in 1 .. Count loop
            Args (I) := (Size      => KSA.Size (Arg_Type (I)),
                         Variadic  => I > Natural (Fn.Params.Length),
                         Aggregate => Is_Aggregate (Arg_Type (I)),
                         Float     => Is_Float (Arg_Type (I))
                                      and then not Is_Aggregate (Arg_Type (I))
                                      and then Convention.Hard_Float,
                         Hfa       => 0, Align16 => False);
            if Args (I).Variadic and then Args (I).Aggregate then
               Unimplemented (Item (Rec.List, I),
                              "variadic arguments of composite types");
            end if;
            if Class_Of (Arg_Type (I)) = Scalar_Class then
               Args (I).Size := Shape (Item (Rec.List, I), Arg_Type (I)).Size;
            end if;
            if not Args (I).Variadic then
               Args (I).Hfa := Hfa_Count (Arg_Type (I));
            end if;
            Args (I).Align16 :=
              Is_Aggregate (Arg_Type (I))
              and then KSA.Align (Arg_Type (I)) >= 16;
         end loop;
         Convention.Lay_Out (Args, Locs, Stack);
         Ret_Hfa := Hfa_Count (Fn.Ret);
         Convention.Return_Location
           (KSA.Size (Fn.Ret), Is_Aggregate (Fn.Ret), Ret_Regs,
            Ret_Indirect);
         if Ret_Hfa > 0 then
            Ret_Indirect := False;
         end if;

         if Count < M.Max_Temps then
            --  인자마다 Temp 하나, 남는 하나는 옮길 때 쓴다
            for I in 1 .. Count loop
               Consume (Item (Rec.List, I));
               Value (Item (Rec.List, I), Temp (I - 1));
               Release (Item (Rec.List, I), Temp (I));
            end loop;
            M.Reserve_Outgoing (Stack);
            for I in 1 .. Count loop
               Place_Argument (I, Temp (I - 1), Temp (Count));
            end loop;
         else
            --  Temp가 모자라면 평가하는 대로 스택에 밀어 두었다가 옮긴다.
            --  인자 I는 sp + Stack + 16 * (Count - I)에 있다.
            for I in 1 .. Count loop
               Consume (Item (Rec.List, I));
               Value (Item (Rec.List, I), 0);
               Release (Item (Rec.List, I), 1);
               M.Save_Temp (0);
            end loop;
            M.Reserve_Outgoing (Stack);
            for I in 1 .. Count loop
               M.Load_Stack (0, Stack + 16 * (Count - I));
               Place_Argument (I, 0, 1);
            end loop;
            Pushed := 16 * Count;
         end if;

         if Ret_Indirect then
            --  반환값을 쓸 자리를 x8로 알린다
            Frame_Addr (0, Node_Temps (N));
            M.Move_To_Argument (8, 0);
         end if;
         if not Direct then
            declare
               X : constant Temp :=
                 (if Count < M.Max_Temps then Temp (Count) else 1);
            begin
               M.Load_Frame (X, Callee_Slots (N), Word);
               M.Call_Register (X);
            end;
         elsif Helper and then Symbols.Get (Callee).Imported
           and then not Symbols.Get (Callee).Xlat
         then
            M.Call (Asm_Symbol ("kxe_forbidden"));
         elsif Types.Get (Type_Id (Symbols.Get (Callee).Ty)).Generics.Is_Empty
         then
            M.Call (Link_Symbol (Callee));
         else
            declare
               Args : Types.Type_Vectors.Vector := Check.Instance_Args (N);
            begin
               for A of Args loop
                  A := Sub (A);
               end loop;
               if Check.Is_Protocol_Method (Callee)
                 and then Check.Impl_Method (Callee, Args.First_Element)
                          /= No_Symbol
               then
                  --  impl 블록이 준 서브루틴 (§9.4)
                  M.Call (Impl_Symbol (Callee, Args));
               else
                  --  제네릭 인스턴스, 또는 기본 protocol 서브루틴 (§9.3.2)
                  M.Call (Asm_Symbol (Request (Callee, Args)));
               end if;
            end;
         end if;
         M.Release_Outgoing (Stack + Pushed);

         if Ret_Hfa > 0 then
            --  v0부터 원소마다 (AAPCS64)
            Frame_Addr (R, Node_Temps (N));
            Check_Temp (N, R + 1);
            for K in 0 .. Ret_Hfa - 1 loop
               M.Move_From_Fp_Argument
                 (R + 1, K, Reg_Bits (Hfa_Elem (Fn.Ret)));
               M.Store_Field (R + 1, R, K * KSA.Size (Hfa_Elem (Fn.Ret)),
                              Shape (N, Hfa_Elem (Fn.Ret)));
            end loop;
         elsif Is_Aggregate (Fn.Ret) then
            Frame_Addr (R, Node_Temps (N));
            if not Ret_Indirect then
               Check_Temp (N, R + 1);
               for K in 0 .. Ret_Regs - 1 loop
                  M.Move_From_Argument (R + 1, K);
                  M.Store_Field (R + 1, R, 8 * K, Word);
               end loop;
            end if;
         elsif Want_Result and then Is_Float (Fn.Ret)
           and then not Is_Aggregate (Fn.Ret)
           and then Convention.Hard_Float
         then
            M.Move_From_Fp_Argument (R, 0, Reg_Bits (Fn.Ret));
         elsif Want_Result and then Class_Of (Fn.Ret) = Scalar_Class then
            M.Move_From_Result (R);
            M.Normalize (R, Shape (N, Fn.Ret));
         end if;
         for T in reverse 0 .. Integer (R) - 1 loop
            M.Restore_Temp (Temp (T));
         end loop;
      end Invoke;

      procedure Literal (N : Node_Id; R : Temp) is
         use Ada.Numerics.Big_Numbers.Big_Integers;
         V : Big_Integer :=
           (if Is_Float (Type_Of (N)) then Check.Literal_Bits (N)
            else Check.Int_Value (N));
      begin
         if V < 0 then
            V := V + 2 ** 64;
         end if;
         M.Load_Immediate
           (R, Interfaces.Unsigned_64'Value (To_String (V)));
      end Literal;

      --  문자열 리터럴이 만드는 permanent object를 내고 그 레이블을 준다
      function String_Data (N : Node_Id) return String is
         Name : constant String := Data_Label ("kstr" & Img (String_Count));
      begin
         String_Count := String_Count + 1;
         Sections.Define (Obj, Name, Sections.Const,
                          Sections.Size (Obj, Sections.Const), False);
         for C of To_String (Get (N).Text) loop
            Sections.Append (Obj, Sections.Const, Character'Pos (C));
         end loop;
         return Name;
      end String_Data;

      procedure String_Literal (N : Node_Id; R : Temp) is
      begin
         M.Data_Address (R, String_Data (N));
      end String_Literal;

      --  구성식의 항목 가운데 unwritten이 있는가
      function Has_Unwritten_Item (N : Node_Id) return Boolean is
        (for some I in 1 .. Get (N).List.Count =>
           Kind (Item (Get (N).List, I)) = N_Unwritten
           or else (Kind (Item (Get (N).List, I)) = N_Field_Init
                    and then Kind (Get (Item (Get (N).List, I)).A)
                             = N_Unwritten));

      --  필드와 판별자가 덮지 않는 셀(패딩)만 0으로 (§5.11.1). unwritten
      --  필드의 셀은 쓰지 않는다.
      procedure Zero_Padding
        (N : Node_Id; R : Temp; T : Type_Id; Variant : Natural)
      is
         Size    : constant Natural := KSA.Size (T);
         Covered : array (0 .. Size) of Boolean := [others => False];

         procedure Cover (Offset, Length : Natural) is
         begin
            for K in Offset .. Offset + Length - 1 loop
               Covered (K) := True;
            end loop;
         end Cover;

         Start : Natural := 0;
      begin
         if Kind (T) = Ty_Anon then
            for I in 1 .. Natural (Types.Get (T).Params.Length) loop
               Cover (KSA.Field_Offset (T, I),
                      KSA.Size (Types.Get (T).Params (I)));
            end loop;
         elsif Variant = 0 then
            for I in 1 .. Natural (Info (T).Fields.Length) loop
               if not Types.Field (T, I).Pad then
                  Cover (KSA.Field_Offset (T, I),
                         KSA.Size (Types.Field (T, I).Ty));
               end if;
            end loop;
         else
            Cover (0, KSA.Size (KSA.Disc_Type (T)));
            declare
               V : constant Variant_Info := Types.Variant (T, Variant);
            begin
               for I in 1 .. Natural (V.Fields.Length) loop
                  if not V.Fields (I).Pad then
                     Cover (KSA.Variant_Field_Offset (T, Variant, I),
                            KSA.Size (V.Fields (I).Ty));
                  end if;
               end loop;
            end;
         end if;
         Check_Temp (N, R + 1);
         while Start < Size loop
            if Covered (Start) then
               Start := Start + 1;
            else
               declare
                  Stop : Natural := Start;
               begin
                  while Stop < Size and then not Covered (Stop) loop
                     Stop := Stop + 1;
                  end loop;
                  M.Add_Immediate (R + 1, R, Start);
                  M.Zero_Memory (R + 1, Stop - Start);
                  Start := Stop;
               end;
            end if;
         end loop;
      end Zero_Padding;

      --  composite construction (§6.2.3): 0으로 채우고, 판별자를 쓰고,
      --  식을 원문 순서로, 그다음 생략한 필드의 기본값을 선언 순서로
      procedure Construct (N : Node_Id; R : Temp) is
         Rec     : constant Node := Get (N);
         T       : constant Type_Id := Type_Of (N);
         Variant : constant Natural := Rec.Sym;
         package Index_Sets is new Ada.Containers.Ordered_Sets (Natural);
         Done    : Index_Sets.Set;

         function Offset_Of (Index : Positive) return Natural is
           (if Variant = 0 then KSA.Field_Offset (T, Index)
            else KSA.Variant_Field_Offset (T, Variant, Index));

         function Field_Count return Natural is
           (if Kind (T) = Ty_Verdict then 1
            elsif Variant = 0 then Natural (Info (T).Fields.Length)
            else Natural (Types.Variant (T, Variant).Fields.Length));

         function Default_Of (Index : Positive) return Natural is
           (if Kind (T) = Ty_Verdict then 0
            elsif Variant = 0 then Types.Field (T, Index).Default
            else Types.Variant (T, Variant).Fields (Index).Default);

      begin
         if Scalar_Variant (T) then
            --  판별자뿐: 페이로드 식은 효과만 남긴다
            for I in 1 .. Rec.List.Count loop
               Effect (Item (Rec.List, I));
            end loop;
            M.Load_Immediate (R, Bits (Variant_Value (T, Variant)));
            return;
         end if;

         if Layout_Slots.Contains (T) then
            --  열린 struct: 실행 중의 오프셋에 (§5.2)
            Check_Temp (N, R + 3);
            Frame_Addr (R, Node_Temps (N));
            for I in 1 .. Rec.List.Count loop
               declare
                  It    : constant Node_Id := Item (Rec.List, I);
                  Index : constant Positive :=
                    (if Kind (It) = N_Field_Init then Get (It).Sym else I);
                  E     : constant Node_Id :=
                    (if Kind (It) = N_Field_Init then Get (It).A else It);
               begin
                  Done.Include (Index);
                  Field_Off_Into (T, Index, R + 1);
                  M.Arith (Add, R + 1, R, R + 1, Word);
                  Store_Value (E, R + 1, 0, R + 2);
               end;
            end loop;
            for I in 1 .. Field_Count loop
               if not Done.Contains (I) and then Default_Of (I) /= 0 then
                  Field_Off_Into (T, I, R + 1);
                  M.Arith (Add, R + 1, R, R + 1, Word);
                  Store_Value (Node_Id (Default_Of (I)), R + 1, 0, R + 2);
               end if;
            end loop;
            return;
         end if;
         Check_Temp (N, R + 1);
         Frame_Addr (R, Node_Temps (N));
         if Has_Unwritten_Item (N) then
            Zero_Padding (N, R, T, Variant);
         else
            M.Zero_Memory (R, KSA.Size (T));
         end if;
         if Variant /= 0 and then KSA.Disc_Type (T) /= Void then
            M.Load_Immediate (R + 1, Bits (Variant_Value (T, Variant)));
            M.Store_Field (R + 1, R, 0, Shape (N, KSA.Disc_Type (T)));
         end if;

         for I in 1 .. Rec.List.Count loop
            declare
               It    : constant Node_Id := Item (Rec.List, I);
               Index : constant Positive :=
                 (if Kind (It) = N_Field_Init then Get (It).Sym else I);
               E     : constant Node_Id :=
                 (if Kind (It) = N_Field_Init then Get (It).A else It);
            begin
               Done.Include (Index);
               Store_Value (E, R, Offset_Of (Index), R + 1);
            end;
         end loop;

         for I in 1 .. Field_Count loop
            if not Done.Contains (I) and then Default_Of (I) /= 0 then
               Store_Value (Node_Id (Default_Of (I)), R, Offset_Of (I),
                            R + 1);
            end if;
         end loop;
      end Construct;

      procedure Construct_Anon (N : Node_Id; R : Temp) is
         Rec : constant Node := Get (N);
         T   : constant Type_Id := Type_Of (N);
      begin
         if Layout_Slots.Contains (T) then
            Check_Temp (N, R + 3);
            Frame_Addr (R, Node_Temps (N));
            for I in 1 .. Rec.List.Count loop
               Field_Off_Into (T, I, R + 1);
               M.Arith (Add, R + 1, R, R + 1, Word);
               Store_Value (Item (Rec.List, I), R + 1, 0, R + 2);
            end loop;
            return;
         end if;
         Check_Temp (N, R + 1);
         Frame_Addr (R, Node_Temps (N));
         if Has_Unwritten_Item (N) then
            Zero_Padding (N, R, T, 0);
         else
            M.Zero_Memory (R, KSA.Size (T));
         end if;
         for I in 1 .. Rec.List.Count loop
            Store_Value (Item (Rec.List, I), R, KSA.Field_Offset (T, I),
                         R + 1);
         end loop;
      end Construct_Anon;

      --  극성 반전 (§7.2.1): 반대쪽 변형으로 페이로드를 옮긴다
      procedure Invert (N : Node_Id; R : Temp) is
         Src_T  : constant Type_Id := Type_Of (Get (N).A);
         Dst_T  : constant Type_Id := Type_Of (N);
         Fail_L : constant Label := M.New_Label;
         Done_L : constant Label := M.New_Label;

         --  원천의 Success 쪽을 결과의 반대쪽으로
         procedure Move_Side (Success : Boolean) is
            From : constant Positive := Side_Variant (Src_T, Success);
            To   : constant Positive := Side_Variant (Dst_T, not Success);
            Size : constant Natural := KSA.Size (Payload_Type (Src_T, From));
         begin
            if Scalar_Variant (Dst_T) then
               M.Load_Immediate (R, Bits (Variant_Value (Dst_T, To)));
               return;
            end if;
            Frame_Addr (R + 2, Node_Temps (N));
            M.Zero_Memory (R + 2, KSA.Size (Dst_T));
            M.Load_Immediate (R + 1, Bits (Variant_Value (Dst_T, To)));
            M.Store_Field (R + 1, R + 2, 0, Shape (N, KSA.Disc_Type (Dst_T)));
            if Size > 0 then
               M.Add_Immediate
                 (R + 1, R, KSA.Variant_Field_Offset (Src_T, From, 1));
               M.Add_Immediate
                 (R + 2, R + 2, KSA.Variant_Field_Offset (Dst_T, To, 1));
               M.Copy_Memory (R + 2, R + 1, Size);
            end if;
         end Move_Side;

      begin
         Check_Temp (N, R + 2);
         Value (Get (N).A, R);
         if Scalar_Variant (Src_T) then
            Branch_On_Side (Src_T, R, False, Fail_L, N);
         else
            M.Load_Field (R + 1, R, 0, Shape (N, KSA.Disc_Type (Src_T)));
            Branch_On_Side (Src_T, R + 1, False, Fail_L, N);
         end if;
         Move_Side (Success => True);
         M.Jump (Done_L);
         M.Place (Fail_L);
         Move_Side (Success => False);
         M.Place (Done_L);
         if not Scalar_Variant (Dst_T) then
            Frame_Addr (R, Node_Temps (N));
         end if;
      end Invert;

      --  판별자 추출 (§6.9.6): wild(V)인 변형이면 V
      procedure Extract_Discriminant (N : Node_Id; R : Temp) is
         Src : constant Type_Id := Type_Of (Get (N).A);
         T   : constant Type_Id := Type_Of (N);
      begin
         Discriminant (Get (N).A, R);
         if Kind (Src) = Ty_Verdict then
            --  Fail은 wild(0): 1이 아니면 0
            Check_Temp (N, R + 1);
            M.Load_Immediate (R + 1, 1);
            M.Compare_And_Set (R, R, R + 1, Eq);
         elsif KSA.Disc_Type (Src) /= Void then
            declare
               C : constant Composite_Info := Info (Src);
            begin
               for W of C.Variants loop
                  if W.Wild and then W.Canonical then
                     Check_Temp (N, R + 1);
                     declare
                        Done_L : constant Label := M.New_Label;
                     begin
                        for V of C.Variants loop
                           if not V.Wild then
                              M.Load_Immediate (R + 1, Bits (V.Value));
                              M.Compare_And_Branch (R, R + 1, Eq, Done_L);
                           end if;
                        end loop;
                        M.Load_Immediate (R, Bits (W.Value));
                        M.Place (Done_L);
                     end;
                  end if;
               end loop;
            end;
         end if;
         if Is_Int (T) then
            M.Normalize (R, Shape (N, T));
         end if;
      end Extract_Discriminant;

      ------------------------------------------------------------------
      --  패턴 매칭 (§4.11, §7.3, §7.4)

      --  바인딩 Sym의 자리에 부분을 복사한다. Addr면 R은 그 부분의 주소,
      --  아니면 R이 그 값이다.
      procedure Bind_Portion (Sym : Natural; T : Type_Id; R : Temp;
                              Addr : Boolean; At_N : Node_Id) is
      begin
         if Sym = 0 then
            return;
         end if;
         declare
            Slot : constant Natural := Symbols.Get (Symbol_Id (Sym)).Slot;
         begin
            case Class_Of (T) is
               when Nothing =>
                  null;
               when Scalar_Class =>
                  if Addr then
                     Check_Temp (At_N, R + 1);
                     M.Load_Field (R + 1, R, 0, Shape (At_N, T));
                     M.Store_Frame (R + 1, Slot, Shape (At_N, T));
                  else
                     M.Store_Frame (R, Slot, Shape (At_N, T));
                  end if;
               when Aggregate_Class =>
                  Check_Temp (At_N, R + 1);
                  Frame_Addr (R + 1, Slot);
                  Copy_Of (R + 1, R, T);
            end case;
         end;
      end Bind_Portion;

      --  variant 값이 변형 V인지 보고, 아니면 Fail로
      procedure Test_Variant (T : Type_Id; V : Positive; R : Temp;
                              Addr : Boolean; Fail : Label; At_N : Node_Id)
      is
         D     : Temp := R;
         Count : constant Natural :=
           (if Kind (T) = Ty_Verdict then 2
            else Natural (Info (T).Variants.Length));
         Wild  : constant Boolean :=
           (if Kind (T) = Ty_Verdict then V = 2
            else Types.Variant (T, V).Wild);
      begin
         if Addr then
            if Kind (T) /= Ty_Verdict and then KSA.Disc_Type (T) = Void then
               return;  --  변형이 하나뿐이다
            end if;
            Check_Temp (At_N, R + 2);
            M.Load_Field (R + 1, R, 0, Shape (At_N, KSA.Disc_Type (T)));
            D := R + 1;
         else
            Check_Temp (At_N, R + 1);
         end if;
         if Wild then
            --  다른 어느 변형의 값과도 같지 않아야 한다
            for W in 1 .. Count loop
               if W /= V then
                  M.Load_Immediate (D + 1, Bits (Variant_Value (T, W)));
                  M.Compare_And_Branch (D, D + 1, Eq, Fail);
               end if;
            end loop;
         else
            M.Load_Immediate (D + 1, Bits (Variant_Value (T, V)));
            M.Compare_And_Branch (D, D + 1, Ne, Fail);
         end if;
      end Test_Variant;

      function Field_Type (T : Type_Id; V : Natural; Index : Positive)
                           return Type_Id is
        (case Kind (T) is
           when Ty_Verdict =>
             (if V = 1 then Types.Get (T).Pass else Types.Get (T).Fail),
           when Ty_Anon => Types.Get (T).Params (Index),
           when others =>
             (if V = 0 then Types.Field (T, Index).Ty
              else Types.Variant (T, V).Fields (Index).Ty));

      function Field_Offset (T : Type_Id; V : Natural; Index : Positive)
                             return Natural is
        (if V = 0 then KSA.Field_Offset (T, Index)
         else KSA.Variant_Field_Offset (T, V, Index));

      --  패턴 P를 타입 T의 부분(R, Addr)에 맞춘다. 맞지 않으면 Fail로,
      --  맞는 동안 바인딩을 채운다.
      procedure Match_Pattern (P : Node_Id; T : Type_Id; R : Temp;
                               Addr : Boolean; Fail : Label) is
         Rec : constant Node := Get (P);
         MT  : Type_Id := T;
         X   : Temp := R;
         A   : Boolean := Addr;
      begin
         if Rec.Flags (F_Transparent) and then Kind (T) = Ty_Ref then
            --  참조 투명성: referent의 주소
            if Addr then
               Check_Temp (P, R + 1);
               M.Load_Field (R + 1, R, 0, Word);
               X := R + 1;
            end if;
            A := True;
            MT := Type_Of (P);
         end if;
         case Rec.Kind is
            when N_Pat_Ignore =>
               null;
            when N_Pat_Wild =>
               --  선언한 어느 변형의 값과도 같지 않은 판별자 (§4.11.1)
               if (for some V of Info (MT).Variants => V.Wild) then
                  M.Jump (Fail);
               elsif KSA.Disc_Type (MT) /= Void then
                  declare
                     D : Temp := X;
                  begin
                     if A then
                        Check_Temp (P, X + 2);
                        M.Load_Field (X + 1, X, 0,
                                      Shape (P, KSA.Disc_Type (MT)));
                        D := X + 1;
                     else
                        Check_Temp (P, X + 1);
                     end if;
                     for W in 1 .. Natural (Info (MT).Variants.Length) loop
                        M.Load_Immediate (D + 1, Bits (Variant_Value (MT, W)));
                        M.Compare_And_Branch (D, D + 1, Eq, Fail);
                     end loop;
                  end;
               end if;
            when N_Pat_Ident =>
               Bind_Portion (Rec.Sym, MT, X, A, P);
            when N_Pat_Bind =>
               Bind_Portion (Rec.Sym, MT, X, A, P);
               Match_Pattern (Rec.P, MT, X, A, Fail);
            when N_Pat_Lit | N_Pat_Range =>
               declare
                  V      : constant Temp := (if A then X + 1 else X);
                  Signed : constant Boolean := Is_Signed (MT);
               begin
                  Check_Temp (P, V + 2);
                  if A then
                     M.Load_Field (V, X, 0, Shape (P, MT));
                  end if;
                  if Is_Float (MT) then
                     --  전순서 키를 부호 없이 비교한다 (§5.4.3)
                     if not A then
                        M.Move (V + 1, V);
                        Check_Temp (P, V + 3);
                     end if;
                     declare
                        K : constant Temp := (if A then V else V + 1);
                        procedure Key_Of (L : Node_Id) is
                           use Ada.Numerics.Big_Numbers.Big_Integers;
                           W   : constant Natural :=
                             8 * Types.Get (MT).Cells;
                           Key : constant Big_Integer :=
                             Check.Float_Key (L)
                             * To_Big_Integer (2) ** (64 - W);
                        begin
                           M.Load_Immediate
                             (K + 1, Interfaces.Unsigned_64'Value
                                       (To_String (Key)));
                        end Key_Of;
                     begin
                        Total_Key (MT, K, K + 1, K + 2);
                        if Rec.Kind = N_Pat_Lit then
                           Key_Of (Rec.A);
                           M.Compare_And_Branch (K, K + 1, Ne, Fail);
                        else
                           Key_Of (Get (Rec.A).A);
                           M.Compare_And_Branch (K, K + 1, Lo, Fail);
                           Key_Of (Get (Rec.B).A);
                           M.Compare_And_Branch
                             (K, K + 1,
                              (if Rec.Flags (F_Closed) then Hi else Hs),
                              Fail);
                        end if;
                     end;
                  elsif Rec.Kind = N_Pat_Lit then
                     Literal (Rec.A, V + 1);
                     M.Compare_And_Branch (V, V + 1, Ne, Fail);
                  else
                     Literal (Get (Rec.A).A, V + 1);
                     M.Compare_And_Branch
                       (V, V + 1, Comparison (P_Lt, Signed), Fail);
                     Literal (Get (Rec.B).A, V + 1);
                     M.Compare_And_Branch
                       (V, V + 1,
                        Comparison ((if Rec.Flags (F_Closed) then P_Gt
                                     else P_Ge), Signed), Fail);
                  end if;
               end;
            when N_Pat_Or =>
               declare
                  Other : constant Label := M.New_Label;
                  Ok    : constant Label := M.New_Label;
               begin
                  Match_Pattern (Rec.A, T, R, Addr, Other);
                  M.Jump (Ok);
                  M.Place (Other);
                  Match_Pattern (Rec.B, T, R, Addr, Fail);
                  M.Place (Ok);
               end;
            when N_Pat_Anon | N_Pat_Composite =>
               declare
                  V : constant Natural :=
                    (if Rec.Kind = N_Pat_Composite then Rec.Sym else 0);
               begin
                  if V /= 0 then
                     Test_Variant (MT, V, X, A, Fail, P);
                  end if;
                  if not A then
                     return;  --  값으로 든 variant: 필드가 없다
                  end if;
                  for I in 1 .. Rec.List.Count loop
                     declare
                        It    : constant Node_Id := Item (Rec.List, I);
                        Index : constant Positive :=
                          (if Rec.Flags (F_Named) then Get (It).Index
                           else I);
                        FT    : constant Type_Id := Field_Type (MT, V, Index);
                        Off   : constant Natural :=
                          Field_Offset (MT, V, Index);
                     begin
                        Check_Temp (P, X + 1);
                        M.Add_Immediate (X + 1, X, Off);
                        if Rec.Flags (F_Named) then
                           if Get (It).Flags (F_Bind) then
                              Bind_Portion (Get (It).Sym, FT, X + 1, True,
                                            It);
                           end if;
                           if Get (It).P /= No_Node then
                              Match_Pattern (Get (It).P, FT, X + 1, True,
                                             Fail);
                           end if;
                        else
                           Match_Pattern (It, FT, X + 1, True, Fail);
                        end if;
                     end;
                  end loop;
               end;
            when N_Pat_Slice | N_Pat_String =>
               --  slice 패턴 (§7.4.2): 길이를 본 뒤 앞쪽부터 원소마다
               declare
                  ET    : constant Type_Id := Types.Get (MT).Target;
                  Size  : constant Natural := KSA.Size (ET);
                  Slice : constant Boolean := Kind (MT) = Ty_Slice;
                  Len   : constant Temp := X + 1;
                  Base  : constant Temp := X + 2;
                  El    : constant Temp := X + 3;
                  Text  : constant String := To_String (Rec.Text);
                  Rest  : Natural := 0;
                  Count : Natural := 0;
               begin
                  Check_Temp (P, X + 4);
                  if Rec.Kind = N_Pat_String then
                     Count := Text'Length;
                  else
                     for I in 1 .. Rec.List.Count loop
                        if Kind (Item (Rec.List, I)) = N_Pat_Rest then
                           Rest := I;
                        else
                           Count := Count + 1;
                        end if;
                     end loop;
                  end if;
                  if Slice then
                     M.Load_Field (Len, X, 8, Word);
                     M.Load_Immediate (El, Interfaces.Unsigned_64 (Count));
                     M.Compare_And_Branch
                       (Len, El, (if Rest /= 0 then Lo else Ne), Fail);
                     M.Load_Field (Base, X, 0, Word);
                  else
                     M.Move (Base, X);
                  end if;
                  if Rec.Kind = N_Pat_String then
                     for K in 0 .. Count - 1 loop
                        M.Load_Field (El, Base, K, (1, False));
                        M.Load_Immediate
                          (X + 4, Interfaces.Unsigned_64
                                    (Character'Pos (Text (Text'First + K))));
                        M.Compare_And_Branch (El, X + 4, Ne, Fail);
                     end loop;
                  else
                     for I in 1 .. Rec.List.Count loop
                        if I /= Rest then
                           if Rest = 0 or else I < Rest then
                              M.Add_Immediate (El, Base, (I - 1) * Size);
                           elsif Slice then
                              --  뒤쪽: 길이에서 센다
                              M.Load_Immediate
                                (El, Interfaces.Unsigned_64
                                       (Rec.List.Count - I + 1));
                              M.Arith (Sub, El, Len, El, Word);
                              M.Load_Immediate
                                (X + 4, Interfaces.Unsigned_64 (Size));
                              M.Arith (Mul, El, El, X + 4, Word);
                              M.Arith (Add, El, Base, El, Word);
                           else
                              M.Add_Immediate
                                (El, Base,
                                 (Types.Get (MT).Length
                                  - (Rec.List.Count - I + 1)) * Size);
                           end if;
                           Match_Pattern (Item (Rec.List, I), ET, El, True,
                                          Fail);
                        end if;
                     end loop;
                  end if;
               end;
            when others =>
               Unimplemented (P, "this pattern");
         end case;
      end Match_Pattern;

      --  맞출 값을 자리에 둔다: 스칼라면 그 값, 집합체면 그 주소
      function Slot_Of_Sym (X : Natural) return Natural is
        (Symbols.Get (Symbol_Id (X)).Slot);

      --  맞춤 구성을 떠난다: 가져가지 않은 임시 scrutinee를 소멸한다
      procedure End_Scrutinee (E : Node_Id; R : Temp) is
      begin
         if Scrut_Syms.Contains (E) then
            Destroy_If_Live (Scrut_Syms (E), R + 1);
            for I in reverse Live.First_Index .. Live.Last_Index loop
               if Live (I) = Scrut_Syms (E) then
                  Live.Delete (I);
                  exit;
               end if;
            end loop;
         end if;
      end End_Scrutinee;

      procedure Save_Scrutinee (E : Node_Id; Slot : Natural; R : Temp) is
         T : constant Type_Id := Type_Of (E);
      begin
         if Scrut_Syms.Contains (E) then
            --  임시값을 숨은 바인딩으로 옮긴다
            declare
               X : constant Natural := Scrut_Syms (E);
            begin
               Consume (E);
               Value (E, R);
               Check_Temp (E, R + 2);
               if Class_Of (T) = Aggregate_Class then
                  Frame_Addr (R + 1, Slot_Of_Sym (X));
                  Copy_Of (R + 1, R, T);
                  M.Store_Frame (R + 1, Slot, Word);
               else
                  M.Store_Frame (R, Slot_Of_Sym (X), Shape (E, T));
                  M.Store_Frame (R, Slot, Shape (E, T));
               end if;
               Release (E, R + 1);
               Set_Flag (X, True, R + 1);
               Live.Append (X);
            end;
            return;
         end if;
         if Needs_Destroy (T) and then Object_Expr (E) then
            --  객체를 맞출 뿐 옮기지 않는다 (가져가는 바인딩은 미구현)
            Consumed.Include (E);
         end if;
         case Class_Of (T) is
            when Nothing =>
               Effect (E);
            when Scalar_Class =>
               Value (E, R);
               M.Store_Frame (R, Slot, Shape (E, T));
            when Aggregate_Class =>
               Value (E, R);
               M.Store_Frame (R, Slot, Word);
         end case;
      end Save_Scrutinee;

      procedure Load_Scrutinee (T : Type_Id; Slot : Natural; R : Temp;
                                At_N : Node_Id) is
      begin
         case Class_Of (T) is
            when Nothing =>
               null;
            when Scalar_Class =>
               M.Load_Frame (R, Slot, Shape (At_N, T));
            when Aggregate_Class =>
               M.Load_Frame (R, Slot, Word);
         end case;
      end Load_Scrutinee;

      --  갈래의 값을 R에 (집합체면 N의 자리에 복사)
      procedure Arm_Value (N, E : Node_Id; R : Temp; Want : Boolean) is
         T : constant Type_Id := Type_Of (N);
      begin
         if E = No_Node then
            return;
         elsif not Want then
            Effect (E);
            return;
         end if;
         Value (E, R);
         if Is_Aggregate (T) and then Kind (Type_Of (E)) /= Ty_Never then
            Check_Temp (N, R + 2);
            Frame_Addr (R + 1, Node_Temps (N));
            Copy_Of (R + 1, R, T);
         end if;
         if Consumed.Contains (N) and then Kind (Type_Of (E)) /= Ty_Never then
            Check_Temp (N, R + 2);
            Release (E, R + 1);
         end if;
      end Arm_Value;

      procedure Finish_Value (N : Node_Id; R : Temp; Want : Boolean) is
      begin
         if Want and then Is_Aggregate (Type_Of (N)) then
            Frame_Addr (R, Node_Temps (N));
         end if;
      end Finish_Value;

      --  맞춤이 가져가는 부분 (§8.7): 소멸자가 있는 타입의 값을 받는
      --  바인딩들과, 가져가지 않아 곧 소멸할 나머지 (타입, scrutinee 안의
      --  오프셋, 역순)
      type Rest_Item is record
         T      : Type_Id;
         Offset : Natural;
      end record;
      package Rest_Vectors is new Ada.Containers.Vectors (Positive, Rest_Item);

      function Takes (P : Node_Id) return Boolean is
         R : constant Node := Get (P);
         X : Boolean := False;
      begin
         case R.Kind is
            when N_Pat_Ident | N_Pat_Bind =>
               if R.Sym /= 0 and then Flag_Slots.Contains (R.Sym) then
                  return True;
               end if;
               return R.Kind = N_Pat_Bind and then Takes (R.P);
            when N_Pat_Field =>
               if R.Flags (F_Bind) and then R.Sym /= 0
                 and then Flag_Slots.Contains (R.Sym)
               then
                  return True;
               end if;
               return R.P /= No_Node and then Takes (R.P);
            when N_Pat_Composite | N_Pat_Anon | N_Pat_Slice =>
               for I in 1 .. R.List.Count loop
                  X := X or else Takes (Item (R.List, I));
               end loop;
               return X;
            when N_Pat_Or =>
               return Takes (R.A) or else Takes (R.B);
            when others =>
               return False;
         end case;
      end Takes;

      --  P가 T의 부분(오프셋 Off)에 맞을 때 가져가지 않는 소멸 대상을 Into에
      procedure Rest_Of (P : Node_Id; T : Type_Id; Off : Natural;
                         Into : in out Rest_Vectors.Vector) is
         R : constant Node :=
           (if P = No_Node then (others => <>) else Get (P));
      begin
         if not Needs_Destroy (T) then
            return;
         elsif P = No_Node or else not Takes (P) then
            Into.Append (Rest_Item'(T, Off));
            return;
         elsif R.Flags (F_Transparent) then
            Unimplemented (P, "pattern bindings that take values through a"
                           & " reference (§8.7)");
         end if;
         case R.Kind is
            when N_Pat_Ident | N_Pat_Bind =>
               null;   --  통째로 가져간다
            when N_Pat_Field =>
               if not R.Flags (F_Bind) then
                  Rest_Of (R.P, T, Off, Into);
               end if;
            when N_Pat_Composite | N_Pat_Anon =>
               declare
                  V : constant Natural :=
                    (if R.Kind = N_Pat_Composite and then Is_Variant (T)
                     then R.Sym else 0);
                  Count : constant Natural :=
                    (if Kind (T) = Ty_Anon
                     then Natural (Types.Get (T).Params.Length)
                     elsif V /= 0
                     then Natural (Types.Variant (T, V).Fields.Length)
                     else Natural (Info (T).Fields.Length));
               begin
                  for I in reverse 1 .. Count loop
                     declare
                        Sub_P : Node_Id := No_Node;
                     begin
                        if R.Flags (F_Named) then
                           for J in 1 .. R.List.Count loop
                              if Get (Item (R.List, J)).Index = I then
                                 Sub_P := Item (R.List, J);
                              end if;
                           end loop;
                        elsif I <= R.List.Count then
                           Sub_P := Item (R.List, I);
                        end if;
                        Rest_Of (Sub_P, Field_Type (T, V, I),
                                 Off + Field_Offset (T, V, I), Into);
                     end;
                  end loop;
               end;
            when others =>
               Unimplemented (P, "this pattern that takes values whose types"
                              & " have destructors (§8.7)");
         end case;
      end Rest_Of;

      --  맞춤이 성공한 뒤: 가져간 바인딩의 플래그를 세우고 Live에, 원천의
      --  나머지를 곧 소멸하고 원천을 무효로 (§8.7)
      procedure Take (P : Node_Id; Scrut : Node_Id; ST : Type_Id;
                      Slot : Natural; R : Temp) is
         Rest : Rest_Vectors.Vector;

         procedure Mark (X : Node_Id) is
            XR : constant Node := Get (X);
         begin
            case XR.Kind is
               when N_Pat_Ident | N_Pat_Bind | N_Pat_Field =>
                  if XR.Sym /= 0 and then Flag_Slots.Contains (XR.Sym)
                    and then (XR.Kind /= N_Pat_Field or else XR.Flags (F_Bind))
                  then
                     Set_Flag (XR.Sym, True, R);
                     Live.Append (XR.Sym);
                  end if;
                  if XR.Kind in N_Pat_Bind | N_Pat_Field
                    and then XR.P /= No_Node
                  then
                     Mark (XR.P);
                  end if;
               when N_Pat_Composite | N_Pat_Anon =>
                  for I in 1 .. XR.List.Count loop
                     Mark (Item (XR.List, I));
                  end loop;
               when others =>
                  null;
            end case;
         end Mark;
      begin
         if not Owns_Flag (Scrut) and then not Scrut_Syms.Contains (Scrut)
         then
            Unimplemented (P, "pattern bindings that take values out of this"
                           & " expression (§8.7)");
         end if;
         Rest_Of (P, ST, 0, Rest);
         Mark (P);
         Set_Flag ((if Scrut_Syms.Contains (Scrut) then Scrut_Syms (Scrut)
                    else Get (Scrut).Sym), False, R);
         for X of Rest loop
            Load_Scrutinee (ST, Slot, R, P);
            if X.Offset > 0 then
               M.Add_Immediate (R, R, X.Offset);
            end if;
            Destroy_Object (X.T, R, R);
         end loop;
      end Take;

      procedure Gen_Match (N : Node_Id; R : Temp; Want : Boolean) is
         Rec    : constant Node := Get (N);
         ST     : constant Type_Id := Type_Of (Rec.A);
         Slot   : constant Natural := Scrut_Slots (N);
         Done_L : constant Label := M.New_Label;
      begin
         Save_Scrutinee (Rec.A, Slot, R);
         for I in 1 .. Rec.List.Count loop
            declare
               Alt    : constant Node := Get (Item (Rec.List, I));
               Next_L : constant Label := M.New_Label;
            begin
               Load_Scrutinee (ST, Slot, R, N);
               Match_Pattern (Alt.P, ST, R, Is_Aggregate (ST), Next_L);
               if Alt.A /= No_Node then
                  --  guard는 가져가기 전에: 바인딩의 자리에는 이미 값이
                  --  있고, 갈래를 고르지 않으면 아무것도 옮기지 않는다
                  Branch (Alt.A, Next_L, When_Pass => False, R => R);
               end if;
               if Takes (Alt.P) then
                  declare
                     Mark : constant Natural := Natural (Live.Length);
                  begin
                     Check_Temp (N, R + 2);
                     Take (Alt.P, Rec.A, ST, Slot, R);
                     Arm_Value (N, Alt.B, R, Want);
                     --  갈래를 떠난다: 바인딩을 역순으로 (§2.2.6)
                     Destroy_Down_To (Mark, R + 1);
                     Live.Set_Length (Ada.Containers.Count_Type (Mark));
                  end;
               else
                  Arm_Value (N, Alt.B, R, Want);
               end if;
               M.Jump (Done_L);
               M.Place (Next_L);
            end;
         end loop;
         M.Place (Done_L);
         End_Scrutinee (Rec.A, R);
         Finish_Value (N, R, Want);
      end Gen_Match;

      --  contract의 한쪽 변형의 페이로드를 바인딩 Pat에
      procedure Bind_Payload (Pat : Node_Id; ST : Type_Id; Success : Boolean;
                              Slot : Natural; R : Temp) is
         V  : constant Positive := Side_Variant (ST, Success);
         PT : constant Type_Id := Payload_Type (ST, V);
      begin
         if Pat = No_Node or else not Is_Aggregate (ST) then
            return;
         end if;
         Load_Scrutinee (ST, Slot, R, Pat);
         Check_Temp (Pat, R + 1);
         M.Add_Immediate (R + 1, R, KSA.Variant_Field_Offset (ST, V, 1));
         Bind_Portion (Get (Pat).Sym, PT, R + 1, True, Pat);
      end Bind_Payload;

      --  if let, 또는 -> v나 else.e가 붙은 if (§7.3)
      procedure Gen_If_Pattern (N : Node_Id; R : Temp; Want : Boolean) is
         Rec    : constant Node := Get (N);
         ST     : constant Type_Id := Type_Of (Rec.A);
         Slot   : constant Natural := Scrut_Slots (N);
         Else_L : constant Label := M.New_Label;
         Done_L : constant Label := M.New_Label;
      begin
         Save_Scrutinee (Rec.A, Slot, R);
         Load_Scrutinee (ST, Slot, R, N);
         if Rec.Flags (F_Let) then
            Match_Pattern (Rec.P, ST, R, Is_Aggregate (ST), Else_L);
         else
            Test_Variant (ST, Side_Variant (ST, True), R, Is_Aggregate (ST),
                          Else_L, N);
            Bind_Payload (Rec.P, ST, True, Slot, R);
         end if;
         if Rec.Flags (F_Let) and then Takes (Rec.P) then
            --  match의 갈래처럼: 가져가고, 갈래를 떠날 때 바인딩을 소멸
            declare
               Mark : constant Natural := Natural (Live.Length);
            begin
               Check_Temp (N, R + 2);
               Take (Rec.P, Rec.A, ST, Slot, R);
               Arm_Value (N, Rec.B, R, Want);
               Destroy_Down_To (Mark, R + 1);
               Live.Set_Length (Ada.Containers.Count_Type (Mark));
            end;
         else
            Arm_Value (N, Rec.B, R, Want);
         end if;
         M.Jump (Done_L);
         M.Place (Else_L);
         if Rec.D /= No_Node then
            if Rec.Flags (F_Let) then
               Load_Scrutinee (ST, Slot, R, N);
               Bind_Portion (Get (Rec.D).Sym, ST, R, Is_Aggregate (ST),
                             Rec.D);
            else
               Bind_Payload (Rec.D, ST, False, Slot, R);
            end if;
         end if;
         Arm_Value (N, Rec.C, R, Want);
         M.Place (Done_L);
         End_Scrutinee (Rec.A, R);
         Finish_Value (N, R, Want);
      end Gen_If_Pattern;

      function Pattern_If (N : Node_Id) return Boolean is
        (Get (N).Flags (F_Let) or else Get (N).P /= No_Node
         or else Get (N).D /= No_Node);

      --  패턴이 있는 let (§4.3)
      procedure Gen_Let_Pattern (N : Node_Id) is
         Rec    : constant Node := Get (N);
         T      : constant Type_Id := Type_Of (N);
         Slot   : constant Natural := Scrut_Slots (N);
         Else_L : constant Label := M.New_Label;
         Done_L : constant Label := M.New_Label;
      begin
         if Rec.B = No_Node then
            return;   --  미룬 초기화: 바인딩의 자리만 있다 (§4.3)
         end if;
         Save_Scrutinee (Rec.B, Slot, 0);
         Load_Scrutinee (T, Slot, 0, N);
         Match_Pattern (Rec.P, T, 0, Is_Aggregate (T), Else_L);
         if Takes (Rec.P) then
            --  바인딩은 블록의 끝까지 산다
            Take (Rec.P, Rec.B, T, Slot, 0);
         end if;
         M.Jump (Done_L);
         M.Place (Else_L);
         if Rec.C /= No_Node then
            if Rec.D /= No_Node then
               Load_Scrutinee (T, Slot, 0, N);
               Bind_Portion (Get (Rec.D).Sym, T, 0, Is_Aggregate (T), Rec.D);
            end if;
            Effect (Rec.C);
         end if;
         M.Place (Done_L);
         End_Scrutinee (Rec.B, 0);
      end Gen_Let_Pattern;

      ------------------------------------------------------------------
      --  64비트를 넘는 정수 (§5.3.2): 값은 limb(64비트) 열의 집합체다.
      --  보조 루틴 kw_N: x0 결과 자리, x1·x2 피연산자의 자리, x3 limb 수,
      --  x4 나머지 자리 (나눗셈). 비교는 x0에 -1, 0, 1.

      type Wide_Op is (W_Add, W_Sub, W_Mul, W_And, W_Or, W_Xor, W_Not, W_Neg,
                       W_Cmp_U, W_Cmp_S, W_Div_U, W_Div_S, W_Shl, W_Shr_U,
                       W_Shr_S);
      Wide_Wanted : array (Wide_Op) of Boolean := [others => False];

      function Wide_Label (Op : Wide_Op) return String is
        ("kw_" & Img (Wide_Op'Pos (Op)));

      function Is_Wide (T : Type_Id) return Boolean is
        (Kind (T) = Ty_Int and then Types.Get (T).Cells > 8);

      procedure Emit_Wide (Op : Wide_Op) is
         SO, SA, SB, SN, SR, SI, SJ, SC : Natural;
         --  나눗셈: |a|, |b|, 몫, 나머지 (32셀씩)
         BA, BB, BQ, BR : Natural;
         Done : constant Label := M.New_Label;

         procedure Ld (T : Temp; S : Natural) is
         begin
            M.Load_Frame (T, S, Word);
         end Ld;

         procedure St (T : Temp; S : Natural) is
         begin
            M.Store_Frame (T, S, Word);
         end St;

         --  Dst := limb I (Temp)의 주소 (Ptr 자리의 포인터 + 8I). X는 망가진다.
         procedure Limb_Addr (Dst : Temp; Ptr_Slot : Natural; I, X : Temp) is
         begin
            M.Load_Immediate (X, 3);
            M.Arith (Shift_Left, X, I, X, Word);
            Ld (Dst, Ptr_Slot);
            M.Arith (Add, Dst, Dst, X, Word);
         end Limb_Addr;

         procedure Buf_Addr (Dst : Temp; Buf : Natural; I, X : Temp) is
         begin
            M.Load_Immediate (X, 3);
            M.Arith (Shift_Left, X, I, X, Word);
            Frame_Addr (Dst, Buf);
            M.Arith (Add, Dst, Dst, X, Word);
         end Buf_Addr;

         --  for I in 0 .. n - 1 (Temp 0이 I): Body
         procedure Each (Body_Of : access procedure) is
            Again, Out_L : constant Label := M.New_Label;
         begin
            M.Load_Immediate (0, 0);
            St (0, SI);
            M.Place (Again);
            Ld (0, SI);
            Ld (1, SN);
            M.Compare_And_Branch (0, 1, Hs, Out_L);
            Body_Of.all;
            Ld (0, SI);
            M.Add_Immediate (0, 0, 1);
            St (0, SI);
            M.Jump (Again);
            M.Place (Out_L);
         end Each;

         --  버퍼 Dst := 버퍼 Src (n limb), 또는 값이 0
         procedure Clear_Buf (Buf : Natural) is
            procedure B is
            begin
               Buf_Addr (2, Buf, 0, 3);
               M.Load_Immediate (4, 0);
               M.Store_Field (4, 2, 0, Word);
            end B;
         begin
            Each (B'Access);
         end Clear_Buf;

         --  Dst := Src의 2의 보수 부정 (버퍼끼리, 같아도 된다)
         procedure Neg_Buf (Buf : Natural) is
            procedure B is
            begin
               Buf_Addr (2, Buf, 0, 3);
               M.Load_Field (4, 2, 0, Word);
               M.Unary (Bit_Not, 4, 4);
               Ld (5, SC);
               M.Arith (Add, 4, 4, 5, Word);
               M.Compare_And_Set (5, 4, 5, Lo);
               St (5, SC);
               M.Store_Field (4, 2, 0, Word);
            end B;
         begin
            M.Load_Immediate (0, 1);
            St (0, SC);
            Each (B'Access);
         end Neg_Buf;

         --  버퍼 Buf := 포인터 자리 P의 값 (n limb)
         procedure Load_Buf (Buf : Natural; P : Natural) is
            procedure B is
            begin
               Limb_Addr (2, P, 0, 3);
               M.Load_Field (4, 2, 0, Word);
               Buf_Addr (2, Buf, 0, 3);
               M.Store_Field (4, 2, 0, Word);
            end B;
         begin
            Each (B'Access);
         end Load_Buf;

         procedure Store_Buf (P : Natural; Buf : Natural) is
            procedure B is
            begin
               Buf_Addr (2, Buf, 0, 3);
               M.Load_Field (4, 2, 0, Word);
               Limb_Addr (2, P, 0, 3);
               M.Store_Field (4, 2, 0, Word);
            end B;
         begin
            Each (B'Access);
         end Store_Buf;

         --  맨 위 limb의 부호를 R에 (음수면 1)
         procedure Sign_Of (Buf : Natural; R : Temp) is
         begin
            Ld (0, SN);
            M.Load_Immediate (1, 1);
            M.Arith (Sub, 0, 0, 1, Word);
            Buf_Addr (2, Buf, 0, 3);
            M.Load_Field (R, 2, 0, Word);
            M.Load_Immediate (1, 63);
            M.Arith (Shift_Right_Logical, R, R, 1, Word);
         end Sign_Of;

         procedure Unsigned_Divide is
            --  BA / BB → BQ, BR (부호 없이): 비트마다 나머지를 밀고 뺀다
            Bits_L, Bit_Done, No_Sub : constant Label := M.New_Label;
         begin
            Clear_Buf (BQ);
            Clear_Buf (BR);
            --  SJ := 비트 수 (64n)
            Ld (0, SN);
            M.Load_Immediate (1, 6);
            M.Arith (Shift_Left, 0, 0, 1, Word);
            St (0, SJ);
            M.Place (Bits_L);
            Ld (0, SJ);
            M.Test_And_Branch (0, 0, True, Bit_Done);
            M.Load_Immediate (1, 1);
            M.Arith (Sub, 0, 0, 1, Word);
            St (0, SJ);
            --  BR := BR << 1 | (BA의 비트 SJ), BQ := BQ << 1
            declare
               procedure Shift_One (Buf : Natural; In_Bit : Boolean) is
                  procedure B is
                  begin
                     Buf_Addr (2, Buf, 0, 3);
                     M.Load_Field (4, 2, 0, Word);
                     M.Load_Immediate (5, 63);
                     M.Arith (Shift_Right_Logical, 6, 4, 5, Word);
                     M.Load_Immediate (5, 1);
                     M.Arith (Shift_Left, 4, 4, 5, Word);
                     Ld (5, SC);
                     M.Arith (Bit_Or, 4, 4, 5, Word);
                     St (6, SC);
                     M.Store_Field (4, 2, 0, Word);
                  end B;
               begin
                  if In_Bit then
                     --  BA의 비트 SJ
                     Ld (0, SJ);
                     M.Load_Immediate (1, 6);
                     M.Arith (Shift_Right_Logical, 0, 0, 1, Word);
                     Buf_Addr (2, BA, 0, 3);
                     M.Load_Field (4, 2, 0, Word);
                     Ld (0, SJ);
                     M.Load_Immediate (1, 63);
                     M.Arith (Bit_And, 0, 0, 1, Word);
                     M.Arith (Shift_Right_Logical, 4, 4, 0, Word);
                     M.Load_Immediate (1, 1);
                     M.Arith (Bit_And, 4, 4, 1, Word);
                     St (4, SC);
                  else
                     M.Load_Immediate (4, 0);
                     St (4, SC);
                  end if;
                  Each (B'Access);
               end Shift_One;
            begin
               Shift_One (BR, True);
               Shift_One (BQ, False);
            end;
            --  BR >= BB 이면 BR -= BB, BQ |= 1
            declare
               Down, Cmp_Done, Ge_L : constant Label := M.New_Label;
            begin
               Ld (0, SN);
               St (0, SI);
               M.Place (Down);
               Ld (0, SI);
               M.Test_And_Branch (0, 0, True, Ge_L);   --  모두 같다
               M.Load_Immediate (1, 1);
               M.Arith (Sub, 0, 0, 1, Word);
               St (0, SI);
               Buf_Addr (2, BR, 0, 3);
               M.Load_Field (4, 2, 0, Word);
               Buf_Addr (2, BB, 0, 3);
               M.Load_Field (5, 2, 0, Word);
               M.Compare_And_Branch (4, 5, Hi, Ge_L);
               M.Compare_And_Branch (4, 5, Lo, No_Sub);
               M.Jump (Down);
               M.Place (Ge_L);
               --  뺄셈
               M.Load_Immediate (0, 0);
               St (0, SC);
               declare
                  procedure B is
                  begin
                     Buf_Addr (2, BR, 0, 3);
                     M.Load_Field (4, 2, 0, Word);
                     Buf_Addr (2, BB, 0, 3);
                     M.Load_Field (5, 2, 0, Word);
                     M.Compare_And_Set (6, 4, 5, Lo);
                     M.Arith (Sub, 4, 4, 5, Word);
                     Ld (5, SC);
                     M.Compare_And_Set (3, 4, 5, Lo);
                     M.Arith (Sub, 4, 4, 5, Word);
                     M.Arith (Bit_Or, 6, 6, 3, Word);
                     St (6, SC);
                     Buf_Addr (2, BR, 0, 3);
                     M.Store_Field (4, 2, 0, Word);
                  end B;
               begin
                  Each (B'Access);
               end;
               M.Load_Immediate (0, 0);
               Buf_Addr (2, BQ, 0, 3);
               M.Load_Field (4, 2, 0, Word);
               M.Load_Immediate (5, 1);
               M.Arith (Bit_Or, 4, 4, 5, Word);
               M.Store_Field (4, 2, 0, Word);
               M.Jump (Cmp_Done);
               M.Place (No_Sub);
               M.Place (Cmp_Done);
            end;
            M.Jump (Bits_L);
            M.Place (Bit_Done);
         end Unsigned_Divide;
      begin
         Frame_Top := 0;
         SO := Allocate_Slot (8, 8);
         SA := Allocate_Slot (8, 8);
         SB := Allocate_Slot (8, 8);
         SN := Allocate_Slot (8, 8);
         SR := Allocate_Slot (8, 8);
         SI := Allocate_Slot (8, 8);
         SJ := Allocate_Slot (8, 8);
         SC := Allocate_Slot (8, 8);
         BA := Allocate_Slot (32, 8);
         BB := Allocate_Slot (32, 8);
         BQ := Allocate_Slot (32, 8);
         BR := Allocate_Slot (32, 8);
         Open_Slots.Clear;
         M.Begin_Function (Asm_Symbol (Wide_Label (Op)), Global => False,
                           Frame_Size => KSA.Round_Up (Frame_Top, 16));
         M.Store_Incoming (0, SO, Word);
         M.Store_Incoming (1, SA, Word);
         M.Store_Incoming (2, SB, Word);
         M.Store_Incoming (3, SN, Word);
         M.Store_Incoming (4, SR, Word);
         case Op is
            when W_Add | W_Sub =>
               M.Load_Immediate (0, 0);
               St (0, SC);
               declare
                  procedure B is
                  begin
                     Limb_Addr (2, SA, 0, 3);
                     M.Load_Field (4, 2, 0, Word);
                     Limb_Addr (2, SB, 0, 3);
                     M.Load_Field (5, 2, 0, Word);
                     if Op = W_Add then
                        M.Arith (Add, 4, 4, 5, Word);
                        M.Compare_And_Set (6, 4, 5, Lo);
                        Ld (5, SC);
                        M.Arith (Add, 4, 4, 5, Word);
                        M.Compare_And_Set (3, 4, 5, Lo);
                     else
                        M.Compare_And_Set (6, 4, 5, Lo);
                        M.Arith (Sub, 4, 4, 5, Word);
                        Ld (5, SC);
                        M.Compare_And_Set (3, 4, 5, Lo);
                        M.Arith (Sub, 4, 4, 5, Word);
                     end if;
                     M.Arith (Bit_Or, 6, 6, 3, Word);
                     St (6, SC);
                     Limb_Addr (2, SO, 0, 3);
                     M.Store_Field (4, 2, 0, Word);
                  end B;
               begin
                  Each (B'Access);
               end;
            when W_And | W_Or | W_Xor | W_Not =>
               declare
                  procedure B is
                  begin
                     Limb_Addr (2, SA, 0, 3);
                     M.Load_Field (4, 2, 0, Word);
                     if Op = W_Not then
                        M.Unary (Bit_Not, 4, 4);
                     else
                        Limb_Addr (2, SB, 0, 3);
                        M.Load_Field (5, 2, 0, Word);
                        M.Arith ((case Op is
                                    when W_And => Bit_And,
                                    when W_Or  => Bit_Or,
                                    when others => Bit_Xor), 4, 4, 5, Word);
                     end if;
                     Limb_Addr (2, SO, 0, 3);
                     M.Store_Field (4, 2, 0, Word);
                  end B;
               begin
                  Each (B'Access);
               end;
            when W_Neg =>
               Load_Buf (BA, SA);
               Neg_Buf (BA);
               Store_Buf (SO, BA);
            when W_Mul =>
               --  BQ := 0; i마다 j < n - i: BQ[i+j] += a[i]·b[j] (자리올림)
               Clear_Buf (BQ);
               declare
                  Outer, Outer_Done : constant Label := M.New_Label;
               begin
                  M.Load_Immediate (0, 0);
                  St (0, SJ);   --  SJ = i
                  M.Place (Outer);
                  Ld (0, SJ);
                  Ld (1, SN);
                  M.Compare_And_Branch (0, 1, Hs, Outer_Done);
                  M.Load_Immediate (0, 0);
                  St (0, SC);
                  declare
                     Inner, Inner_Done : constant Label := M.New_Label;
                  begin
                     M.Load_Immediate (0, 0);
                     St (0, SI);   --  SI = j
                     M.Place (Inner);
                     Ld (0, SI);
                     Ld (1, SJ);
                     M.Arith (Add, 1, 0, 1, Word);   --  k = i + j
                     Ld (2, SN);
                     M.Compare_And_Branch (1, 2, Hs, Inner_Done);
                     --  a[i] · b[j]
                     Ld (1, SJ);
                     Limb_Addr (2, SA, 1, 3);
                     M.Load_Field (4, 2, 0, Word);
                     Limb_Addr (2, SB, 0, 3);
                     M.Load_Field (5, 2, 0, Word);
                     M.Arith (Mul_High, 6, 4, 5, (8, False));
                     M.Arith (Mul, 4, 4, 5, Word);
                     --  t = BQ[k] + lo + carry
                     Ld (0, SI);
                     Ld (1, SJ);
                     M.Arith (Add, 1, 0, 1, Word);
                     Buf_Addr (2, BQ, 1, 3);
                     M.Load_Field (5, 2, 0, Word);
                     M.Arith (Add, 5, 5, 4, Word);
                     M.Compare_And_Set (3, 5, 4, Lo);
                     M.Arith (Add, 6, 6, 3, Word);
                     Ld (4, SC);
                     M.Arith (Add, 5, 5, 4, Word);
                     M.Compare_And_Set (3, 5, 4, Lo);
                     M.Arith (Add, 6, 6, 3, Word);
                     St (6, SC);
                     M.Store_Field (5, 2, 0, Word);
                     Ld (0, SI);
                     M.Add_Immediate (0, 0, 1);
                     St (0, SI);
                     M.Jump (Inner);
                     M.Place (Inner_Done);
                  end;
                  Ld (0, SJ);
                  M.Add_Immediate (0, 0, 1);
                  St (0, SJ);
                  M.Jump (Outer);
                  M.Place (Outer_Done);
               end;
               Store_Buf (SO, BQ);
            when W_Cmp_U | W_Cmp_S =>
               declare
                  Down, Less, More : constant Label := M.New_Label;
                  First : constant Natural := SJ;  --  맨 위 limb인가
               begin
                  M.Load_Immediate (0, 1);
                  St (0, First);
                  Ld (0, SN);
                  St (0, SI);
                  M.Place (Down);
                  Ld (0, SI);
                  M.Load_Immediate (4, 0);
                  M.Test_And_Branch (0, 0, True, Done);
                  M.Load_Immediate (1, 1);
                  M.Arith (Sub, 0, 0, 1, Word);
                  St (0, SI);
                  Limb_Addr (2, SA, 0, 3);
                  M.Load_Field (4, 2, 0, Word);
                  Limb_Addr (2, SB, 0, 3);
                  M.Load_Field (5, 2, 0, Word);
                  if Op = W_Cmp_S then
                     declare
                        Unsigned_L : constant Label := M.New_Label;
                     begin
                        Ld (6, First);
                        M.Test_And_Branch (6, 0, True, Unsigned_L);
                        M.Load_Immediate (6, 0);
                        St (6, First);
                        M.Compare_And_Branch (4, 5, Lt, Less);
                        M.Compare_And_Branch (4, 5, Gt, More);
                        M.Jump (Down);
                        M.Place (Unsigned_L);
                     end;
                  end if;
                  M.Compare_And_Branch (4, 5, Lo, Less);
                  M.Compare_And_Branch (4, 5, Hi, More);
                  M.Jump (Down);
                  M.Place (Less);
                  M.Load_Immediate (4, Interfaces.Unsigned_64'Last);
                  M.Jump (Done);
                  M.Place (More);
                  M.Load_Immediate (4, 1);
               end;
            when W_Div_U | W_Div_S =>
               --  0으로 나누면 몫 0, 나머지는 피제수 (64비트와 같다)
               declare
                  Nonzero : constant Label := M.New_Label;
                  Neg_A, Neg_B : Natural;
               begin
                  Neg_A := SR;   --  다시 쓰지 않도록 나머지 자리 포인터는
                  pragma Unreferenced (Neg_A);
                  Load_Buf (BA, SA);
                  Load_Buf (BB, SB);
                  declare
                     procedure B is
                     begin
                        Buf_Addr (2, BB, 0, 3);
                        M.Load_Field (4, 2, 0, Word);
                        Ld (5, SC);
                        M.Arith (Bit_Or, 5, 5, 4, Word);
                        St (5, SC);
                     end B;
                  begin
                     M.Load_Immediate (0, 0);
                     St (0, SC);
                     Each (B'Access);
                  end;
                  Ld (5, SC);
                  M.Test_And_Branch (5, 0, False, Nonzero);
                  Clear_Buf (BQ);
                  Store_Buf (SO, BQ);
                  Store_Buf (SR, BA);
                  M.Jump (Done);
                  M.Place (Nonzero);
                  if Op = W_Div_S then
                     --  부호를 SJ (a)와 BQ 위치 밖의 자리에 둔다: SI는 Each가 쓴다
                     Neg_B := 0;
                     pragma Unreferenced (Neg_B);
                     Sign_Of (BA, 6);
                     M.Store_Frame (6, SB, Word);   --  SB: a의 부호 (b는 BB에)
                     Sign_Of (BB, 6);
                     M.Store_Frame (6, SA, Word);   --  SA: b의 부호
                     declare
                        Pos_A, Pos_B : constant Label := M.New_Label;
                     begin
                        Ld (6, SB);
                        M.Test_And_Branch (6, 0, True, Pos_A);
                        Neg_Buf (BA);
                        M.Place (Pos_A);
                        Ld (6, SA);
                        M.Test_And_Branch (6, 0, True, Pos_B);
                        Neg_Buf (BB);
                        M.Place (Pos_B);
                     end;
                  end if;
                  Unsigned_Divide;
                  if Op = W_Div_S then
                     declare
                        Q_Pos, R_Pos : constant Label := M.New_Label;
                     begin
                        Ld (6, SB);
                        Ld (5, SA);
                        M.Arith (Bit_Xor, 6, 6, 5, Word);
                        M.Test_And_Branch (6, 0, True, Q_Pos);
                        Neg_Buf (BQ);
                        M.Place (Q_Pos);
                        Ld (6, SB);
                        M.Test_And_Branch (6, 0, True, R_Pos);
                        Neg_Buf (BR);
                        M.Place (R_Pos);
                     end;
                  end if;
                  Store_Buf (SO, BQ);
                  Store_Buf (SR, BR);
               end;
            when W_Shl | W_Shr_U | W_Shr_S =>
               --  x2는 셀 수가 아니라 횟수 (0 .. 64n, 64n이면 모두 밀려난다)
               declare
                  procedure B is
                     --  limb I의 새 값: 왼쪽이면 a[I-q] << r | a[I-q-1] >> (64-r)
                     Zero_L, Have : constant Label := M.New_Label;

                     --  limb (I + D)를 R에, 범위 밖이면 채움 값
                     procedure Get (R : Temp; D : Integer) is
                        Inside, Got : constant Label := M.New_Label;
                     begin
                        Ld (0, SI);
                        Ld (1, SB);
                        M.Load_Immediate (3, 6);
                        M.Arith (Shift_Right_Logical, 1, 1, 3, Word);   --  q
                        if Op = W_Shl then
                           M.Arith (Sub, 0, 0, 1, Word);
                           if D /= 0 then
                              M.Load_Immediate (3, 1);
                              M.Arith (Sub, 0, 0, 3, Word);
                           end if;
                        else
                           M.Arith (Add, 0, 0, 1, Word);
                           if D /= 0 then
                              M.Add_Immediate (0, 0, 1);
                           end if;
                        end if;
                        Ld (1, SN);
                        M.Compare_And_Branch (0, 1, Lo, Inside);
                        --  범위 밖 (음수는 부호 없이 크다)
                        if Op = W_Shr_S then
                           Ld (R, SC);   --  부호로 채운 limb
                        else
                           M.Load_Immediate (R, 0);
                        end if;
                        M.Jump (Got);
                        M.Place (Inside);
                        Limb_Addr (2, SA, 0, 3);
                        M.Load_Field (R, 2, 0, Word);
                        M.Place (Got);
                     end Get;
                  begin
                     Ld (4, SB);
                     Ld (5, SN);
                     M.Load_Immediate (6, 6);
                     M.Arith (Shift_Left, 5, 5, 6, Word);
                     M.Compare_And_Branch (4, 5, Hs, Zero_L);
                     Get (4, 0);
                     Ld (5, SB);
                     M.Load_Immediate (6, 63);
                     M.Arith (Bit_And, 5, 5, 6, Word);   --  r
                     M.Arith ((if Op = W_Shl then Shift_Left
                               else Shift_Right_Logical), 4, 4, 5, Word);
                     M.Test_And_Branch (5, 0, True, Have);
                     M.Store_Frame (4, SJ, Word);
                     Get (6, 1);
                     Ld (5, SB);
                     M.Load_Immediate (3, 63);
                     M.Arith (Bit_And, 5, 5, 3, Word);
                     M.Load_Immediate (3, 64);
                     M.Arith (Sub, 5, 3, 5, Word);
                     M.Arith ((if Op = W_Shl then Shift_Right_Logical
                               else Shift_Left), 6, 6, 5, Word);
                     Ld (4, SJ);
                     M.Arith (Bit_Or, 4, 4, 6, Word);
                     M.Jump (Have);
                     M.Place (Zero_L);
                     if Op = W_Shr_S then
                        Ld (4, SC);
                     else
                        M.Load_Immediate (4, 0);
                     end if;
                     M.Place (Have);
                     Ld (0, SI);
                     Limb_Addr (2, SO, 0, 3);
                     M.Store_Field (4, 2, 0, Word);
                  end B;
               begin
                  --  SC: 부호로 채운 limb (오른쪽 산술 시프트)
                  Ld (0, SN);
                  M.Load_Immediate (1, 1);
                  M.Arith (Sub, 0, 0, 1, Word);
                  Limb_Addr (2, SA, 0, 3);
                  M.Load_Field (4, 2, 0, Word);
                  M.Load_Immediate (5, 63);
                  M.Arith (Shift_Right_Arith, 4, 4, 5, Word);
                  St (4, SC);
                  --  결과를 새 자리에 쓰면 원본을 덮지 않는다: 왼쪽은 위에서,
                  --  오른쪽은 아래에서부터 쓰면 겹쳐도 된다. 여기서는 결과
                  --  자리가 따로라 차례는 상관없다.
                  Each (B'Access);
               end;
         end case;
         M.Place (Done);
         if Op in W_Cmp_U | W_Cmp_S then
            M.Move_To_Result (4);
         end if;
         M.End_Function;
      end Emit_Wide;

      --  R := 넓은 정수의 Op. A·B의 주소는 R, R + 1 (B가 없으면 R + 1은
      --  쓰지 않는다). 결과는 Node_Temps (N)에, 비교는 0/1을 R에.
      procedure Wide_Call (Op : Wide_Op; T : Type_Id; R : Temp;
                           Out_Slot_Of : Natural; Rem_Slot : Natural := 0) is
      begin
         Wide_Wanted (Op) := True;
         for K in 0 .. Integer (R) - 1 loop
            M.Save_Temp (Temp (K));
         end loop;
         M.Move_To_Argument (1, R);
         M.Move_To_Argument (2, R + 1);
         if Out_Slot_Of /= 0 then
            Frame_Addr (R + 2, Out_Slot_Of);
         else
            M.Load_Immediate (R + 2, 0);
         end if;
         M.Move_To_Argument (0, R + 2);
         M.Load_Immediate (R + 2, Interfaces.Unsigned_64
                                    (Types.Get (T).Cells / 8));
         M.Move_To_Argument (3, R + 2);
         if Rem_Slot /= 0 then
            Frame_Addr (R + 2, Rem_Slot);
            M.Move_To_Argument (4, R + 2);
         end if;
         M.Call (Asm_Symbol (Wide_Label (Op)));
         if Out_Slot_Of = 0 then
            M.Move_From_Result (R);
         end if;
         for K in reverse 0 .. Integer (R) - 1 loop
            M.Restore_Temp (Temp (K));
         end loop;
      end Wide_Call;

      --  넓은 정수의 이항 연산 (§6.5, §6.6, §6.7)
      --  kwide.kr의 서브루틴으로 (포화·확장 연산, 부동소수점 변환)
      procedure Wide_Runtime_Binary (N : Node_Id; R : Temp; Name : String;
                                     T, RT : Type_Id);
      procedure Wide_Float_Cast (N : Node_Id; R : Temp);

      procedure Wide_Binary (N : Node_Id; R : Temp) is
         Rec : constant Node := Get (N);
         T   : constant Type_Id := Type_Of (Rec.A);
         Sg  : constant Boolean := Types.Get (T).Signed;
         Op  : constant Token_Kind := Base_Op (Rec.Op);
         W   : constant Natural := 8 * Types.Get (T).Cells;
      begin
         Check_Temp (N, R + 3);
         Value (Rec.A, R);
         Value (Rec.B, R + 1);
         case Op is
            when P_Plus | P_Minus | P_Star | P_Amp | P_Pipe | P_Caret =>
               Wide_Call ((case Op is
                             when P_Plus  => W_Add,
                             when P_Minus => W_Sub,
                             when P_Star  => W_Mul,
                             when P_Amp   => W_And,
                             when P_Pipe  => W_Or,
                             when others  => W_Xor), T, R, Node_Temps (N));
               Frame_Addr (R, Node_Temps (N));
            when P_Slash =>
               Wide_Call ((if Sg then W_Div_S else W_Div_U), T, R,
                          Node_Temps (N), Wide_Scratch (N));
               Frame_Addr (R, Node_Temps (N));
            when P_Percent =>
               Wide_Call ((if Sg then W_Div_S else W_Div_U), T, R,
                          Wide_Scratch (N), Node_Temps (N));
               Frame_Addr (R, Node_Temps (N));
            when P_Plus_Pipe | P_Minus_Pipe | P_Star_Pipe | P_Slash_Pipe
               | P_Plus_At | P_Star_At =>
               --  포화 (§6.5.2)·확장 (§6.5.3): kwide.kr
               Wide_Runtime_Binary
                 (N, R,
                  "kw_" & (case Op is
                             when P_Plus_Pipe  => "sadd",
                             when P_Minus_Pipe => "ssub",
                             when P_Star_Pipe  => "smul",
                             when P_Slash_Pipe => "sdiv",
                             when P_Plus_At    => "wadd",
                             when others       => "wmul")
                  & "_" & (if Sg then "s" else "u")
                  & Img (Types.Get (T).Cells),
                  T, Type_Of (N));
            when P_Eq_Eq | P_Ne | P_Lt | P_Gt | P_Le | P_Ge =>
               Wide_Call ((if Sg then W_Cmp_S else W_Cmp_U), T, R, 0);
               M.Load_Immediate (R + 1, 0);
               M.Compare_And_Set
                 (R, R, R + 1, (case Op is
                                  when P_Eq_Eq => Eq, when P_Ne => Ne,
                                  when P_Lt => Lt, when P_Gt => Gt,
                                  when P_Le => Le, when others => Ge));
            when P_Shl | P_Shr =>
               --  횟수: 음수면 반대 방향, W 이상이면 W (§6.6.2)
               declare
                  Left    : constant Boolean := Op = P_Shl;
                  Rev, Go : constant Label := M.New_Label;
                  Cells   : constant Natural := Types.Get (T).Cells;
                  procedure Clamp_Count is
                     Small : constant Label := M.New_Label;
                  begin
                     --  R + 1: 횟수의 주소 → 값 (0 .. W)
                     M.Load_Immediate (R + 3, 0);
                     for K in 1 .. Cells / 8 - 1 loop
                        M.Load_Field (R + 2, R + 1, 8 * K, Word);
                        M.Arith (Bit_Or, R + 3, R + 3, R + 2, Word);
                     end loop;
                     M.Load_Field (R + 1, R + 1, 0, Word);
                     M.Load_Immediate (R + 2, Interfaces.Unsigned_64 (W));
                     M.Test_And_Branch (R + 3, 0, True, Small);
                     M.Move (R + 1, R + 2);
                     M.Place (Small);
                     declare
                        Fit : constant Label := M.New_Label;
                     begin
                        M.Compare_And_Branch (R + 1, R + 2, Ls, Fit);
                        M.Move (R + 1, R + 2);
                        M.Place (Fit);
                     end;
                  end Clamp_Count;
                  function Dir (L : Boolean) return Wide_Op is
                    (if L then W_Shl elsif Sg then W_Shr_S else W_Shr_U);
               begin
                  if Sg then
                     M.Load_Field (R + 2, R + 1, Cells - 8, Word);
                     M.Load_Immediate (R + 3, 0);
                     M.Compare_And_Branch (R + 2, R + 3, Lt, Rev);
                  end if;
                  Clamp_Count;
                  Wide_Call (Dir (Left), T, R, Node_Temps (N));
                  M.Jump (Go);
                  M.Place (Rev);
                  if Sg then
                     --  |횟수|: 부정을 따로 둔 자리에
                     M.Save_Temp (R);
                     M.Move (R, R + 1);
                     Wide_Call (W_Neg, T, R, Wide_Scratch (N));
                     M.Restore_Temp (R);
                     Frame_Addr (R + 1, Wide_Scratch (N));
                     Clamp_Count;
                     Wide_Call (Dir (not Left), T, R, Node_Temps (N));
                  end if;
                  M.Place (Go);
                  Frame_Addr (R, Node_Temps (N));
               end;
            when others =>
               Unimplemented (N, "'" & Spelling (Rec.Op) & "' on integers"
                              & " wider than 64 bits (§5.3.2)");
         end case;
      end Wide_Binary;

      --  넓은 정수 리터럴: limb를 제자리에 (2의 보수)
      procedure Wide_Literal (N : Node_Id; R : Temp) is
         use Ada.Numerics.Big_Numbers.Big_Integers;
         T     : constant Type_Id := Type_Of (N);
         Cells : constant Natural := Types.Get (T).Cells;
         V     : Big_Integer :=
           (if Is_Float (T) then Check.Literal_Bits (N)
            else Check.Int_Value (N));
      begin
         Check_Temp (N, R + 1);
         if V < 0 then
            V := V + To_Big_Integer (2) ** (8 * Cells);
         end if;
         Frame_Addr (R, Node_Temps (N));
         for K in 0 .. Cells / 8 - 1 loop
            M.Load_Immediate
              (R + 1, Interfaces.Unsigned_64'Value
                        (To_String (V mod To_Big_Integer (2) ** 64)));
            M.Store_Field (R + 1, R, 8 * K, Word);
            V := V / To_Big_Integer (2) ** 64;
         end loop;
      end Wide_Literal;

      --  정수 사이의 cast에서 한쪽이 넓다 (§6.9.2): 낮은 쪽을 옮기고 위는
      --  부호나 0으로 채운다. R은 원천 값(넓으면 주소).
      procedure Wide_Cast (N : Node_Id; R : Temp) is
         Rec : constant Node := Get (N);
         S   : constant Type_Id := Type_Of (Rec.A);
         T   : constant Type_Id := Type_Of (N);
      begin
         Check_Temp (N, R + 3);
         Value (Rec.A, R);
         if not Is_Wide (T) then
            --  넓은 것에서 좁은 것으로: 낮은 limb을 감싼다
            M.Load_Field (R, R, 0, Word);
            M.Normalize (R, Shape (N, T));
            return;
         end if;
         declare
            SC : constant Natural :=
              (if Is_Wide (S) then Types.Get (S).Cells / 8 else 1);
            TC : constant Natural := Types.Get (T).Cells / 8;
            Signed_Src : constant Boolean := Types.Get (S).Signed;
         begin
            Frame_Addr (R + 1, Node_Temps (N));
            if Is_Wide (S) then
               for K in 0 .. Natural'Min (SC, TC) - 1 loop
                  M.Load_Field (R + 2, R, 8 * K, Word);
                  M.Store_Field (R + 2, R + 1, 8 * K, Word);
               end loop;
               M.Load_Field (R + 2, R, 8 * (SC - 1), Word);
            else
               M.Store_Field (R, R + 1, 0, Word);
               M.Move (R + 2, R);
            end if;
            --  채움: 부호 있는 원천이면 맨 위 limb의 부호
            if Signed_Src then
               M.Load_Immediate (R + 3, 63);
               M.Arith (Shift_Right_Arith, R + 2, R + 2, R + 3, Word);
            else
               M.Load_Immediate (R + 2, 0);
            end if;
            for K in SC .. TC - 1 loop
               M.Store_Field (R + 2, R + 1, 8 * K, Word);
            end loop;
            M.Move (R, R + 1);
         end;
      end Wide_Cast;

      ------------------------------------------------------------------
      --  binary128 (fe15s112): 값은 16셀 집합체, 연산은 Kurt로 쓴 런타임
      --  단위의 서브루틴 (runtime/kfloat128.kr)

      function Is_Wide_Float (T : Type_Id) return Boolean is
        (Kind (T) = Ty_Float and then Types.Get (T).Cells > 8);

      procedure Need_Quad (T : Type_Id; At_N : Node_Id) is
      begin
         if Types.Get (T).Exp_Bits not in 15 | 19 then
            Unimplemented (At_N, "this floating radix point format (§5.4)");
         end if;
      end Need_Quad;

      --  런타임 서브루틴의 접두사: binary128은 kq_, binary256은 ko_
      function Pfx (T : Type_Id) return String is
        (if Types.Get (T).Exp_Bits = 15 then "kq_" else "ko_");

      procedure Call_Runtime (Name : String; At_N : Node_Id) is
         S : constant Symbol_Id := Check.Runtime_Fn (Name);
      begin
         if S = No_Symbol then
            Unimplemented (At_N, "the runtime subroutine " & Name);
         end if;
         M.Call (Link_Symbol (S));
      end Call_Runtime;

      --  16셀 값(주소가 A에)을 인자 레지스터 K, K + 1에. Spare를 쓴다.
      procedure Put_16 (A : Temp; K : Natural; Spare : Temp) is
      begin
         M.Load_Field (Spare, A, 0, Word);
         M.Move_To_Argument (K, Spare);
         M.Load_Field (Spare, A, 8, Word);
         M.Move_To_Argument (K + 1, Spare);
      end Put_16;

      --  x0:x1의 16셀 결과를 자리 Slot에, 그 주소를 R에
      procedure Take_16 (Slot : Natural; R : Temp) is
      begin
         Frame_Addr (R, Slot);
         M.Move_From_Argument (R + 1, 0);
         M.Store_Field (R + 1, R, 0, Word);
         M.Move_From_Argument (R + 1, 1);
         M.Store_Field (R + 1, R, 8, Word);
      end Take_16;

      --  넓은 부동소수점 값(주소가 A에)을 인자로: 16셀은 레지스터 둘,
      --  32셀은 주소 (16셀을 넘는 집합체, 받는 쪽이 복사한다)
      procedure Put_Wide (T : Type_Id; A : Temp; K : in out Natural;
                          Spare : Temp) is
      begin
         if KSA.Size (T) = 16 then
            Put_16 (A, K, Spare);
            K := K + 2;
         else
            M.Move_To_Argument (K, A);
            K := K + 1;
         end if;
      end Put_Wide;

      --  32셀 결과는 x8이 가리키는 자리로 (부르기 전에)
      procedure Result_Wide (T : Type_Id; N : Node_Id; Spare : Temp) is
      begin
         if KSA.Size (T) > 16 then
            Frame_Addr (Spare, Node_Temps (N));
            M.Move_To_Argument (8, Spare);
         end if;
      end Result_Wide;

      procedure Take_Wide (T : Type_Id; N : Node_Id; R : Temp) is
      begin
         if KSA.Size (T) = 16 then
            Take_16 (Node_Temps (N), R);
         else
            Frame_Addr (R, Node_Temps (N));
         end if;
      end Take_Wide;

      procedure Save_Below (R : Temp) is
      begin
         for K in 0 .. Integer (R) - 1 loop
            M.Save_Temp (Temp (K));
         end loop;
      end Save_Below;

      procedure Restore_Below (R : Temp) is
      begin
         for K in reverse 0 .. Integer (R) - 1 loop
            M.Restore_Temp (Temp (K));
         end loop;
      end Restore_Below;

      procedure Quad_Binary (N : Node_Id; R : Temp) is
         Rec : constant Node := Get (N);
         Op  : constant Token_Kind := Base_Op (Rec.Op);
         T   : constant Type_Id := Type_Of (Rec.A);
         K   : Natural := 0;
      begin
         Need_Quad (T, N);
         Check_Temp (N, R + 2);
         Value (Rec.A, R);
         Value (Rec.B, R + 1);
         Save_Below (R);
         Put_Wide (T, R, K, R + 2);
         Put_Wide (T, R + 1, K, R + 2);
         case Op is
            when P_Plus | P_Minus | P_Star | P_Slash | P_Percent =>
               Result_Wide (T, N, R);
               Call_Runtime (Pfx (T) & (case Op is
                                          when P_Plus  => "add",
                                          when P_Minus => "sub",
                                          when P_Star  => "mul",
                                          when P_Slash => "div",
                                          when others  => "rem"), N);
               Take_Wide (T, N, R);
            when P_Eq_Eq | P_Ne | P_Lt | P_Gt | P_Le | P_Ge =>
               Call_Runtime (Pfx (T) & "cmp", N);
               M.Move_From_Result (R);
               M.Normalize (R, (1, True));
               M.Load_Immediate (R + 1, 0);
               M.Compare_And_Set
                 (R, R, R + 1, (case Op is
                                  when P_Eq_Eq => Eq, when P_Ne => Ne,
                                  when P_Lt => Lt, when P_Gt => Gt,
                                  when P_Le => Le, when others => Ge));
            when others =>
               Unimplemented (N, "'" & Spelling (Rec.Op) & "' on "
                              & Types.Image (T));
         end case;
         Restore_Below (R);
      end Quad_Binary;

      --  cast의 한쪽이 넓은 부동소수점 (§6.9.3–§6.9.5)
      procedure Quad_Cast (N : Node_Id; R : Temp) is
         Rec : constant Node := Get (N);
         S   : constant Type_Id := Type_Of (Rec.A);
         T   : constant Type_Id := Type_Of (N);
         K   : Natural := 0;
         function TE (X : Type_Id) return Natural is (Types.Get (X).Exp_Bits);
         function TS (X : Type_Id) return Natural is (Types.Get (X).Sig_Bits);
         procedure Imm_Arg (V : Natural) is
         begin
            M.Load_Immediate (R + 1, Interfaces.Unsigned_64 (V));
            M.Move_To_Argument (K, R + 1);
            K := K + 1;
         end Imm_Arg;
      begin
         Check_Temp (N, R + 2);
         Value (Rec.A, R);
         if Is_Wide_Float (S) then
            Need_Quad (S, N);
         end if;
         if Is_Wide_Float (T) then
            Need_Quad (T, N);
         end if;
         if Is_Wide_Float (S) and then Is_Wide_Float (T)
           and then Types.Get (S).Cells /= Types.Get (T).Cells
         then
            --  binary128 ↔ binary256 (§6.9.5)
            Save_Below (R);
            Put_Wide (S, R, K, R + 1);
            Result_Wide (T, N, R + 1);
            Call_Runtime ((if Types.Get (T).Cells = 32 then "ko_from_q"
                           else "ko_to_q"), N);
            Take_Wide (T, N, R);
            Restore_Below (R);
            return;
         elsif Is_Wide_Float (S) and then Is_Wide_Float (T) then
            Frame_Addr (R + 1, Node_Temps (N));
            M.Copy_Memory (R + 1, R, KSA.Size (T));
            M.Move (R, R + 1);
            return;
         end if;
         Save_Below (R);
         if Is_Wide_Float (T) then
            if Is_Float (S) then
               M.Move_To_Argument (0, R);
               K := 1;
               Imm_Arg (TE (S));
               Imm_Arg (TS (S));
               Result_Wide (T, N, R + 1);
               Call_Runtime (Pfx (T) & "from_small", N);
            elsif Is_Wide (S) then
               --  128비트는 레지스터 둘, 256비트는 주소
               if Types.Get (S).Cells = 16 then
                  Put_16 (R, 0, R + 1);
               else
                  M.Move_To_Argument (0, R);
               end if;
               Result_Wide (T, N, R + 1);
               Call_Runtime (Pfx (T) & "from_"
                             & (if Types.Get (S).Signed then "s" else "u")
                             & (if Types.Get (S).Cells = 16 then "128"
                                else "32"), N);
            else
               M.Move_To_Argument (0, R);
               Result_Wide (T, N, R + 1);
               Call_Runtime (Pfx (T) & (if Types.Get (S).Signed
                                        then "from_s64" else "from_u64"), N);
            end if;
            Take_Wide (T, N, R);
         else
            Put_Wide (S, R, K, R + 1);
            if Is_Float (T) then
               Imm_Arg (TE (T));
               Imm_Arg (TS (T));
               Call_Runtime (Pfx (S) & "to_small", N);
               M.Move_From_Result (R);
               M.Normalize (R, (Types.Get (T).Cells, False));
            elsif Is_Wide (T) then
               Imm_Arg ((if Types.Get (T).Signed then 1 else 0));
               if Types.Get (T).Cells = 16 then
                  Call_Runtime (Pfx (S) & "to_i128", N);
                  Take_16 (Node_Temps (N), R);
               else
                  Frame_Addr (R + 1, Node_Temps (N));
                  M.Move_To_Argument (8, R + 1);
                  Call_Runtime (Pfx (S) & "to_i256", N);
                  Frame_Addr (R, Node_Temps (N));
               end if;
            else
               Imm_Arg (8 * Types.Get (T).Cells);
               Imm_Arg ((if Types.Get (T).Signed then 1 else 0));
               Call_Runtime (Pfx (S) & "to_i64", N);
               M.Move_From_Result (R);
               M.Normalize (R, Shape (N, T));
            end if;
         end if;
         Restore_Below (R);
      end Quad_Cast;

      procedure Wide_Runtime_Binary (N : Node_Id; R : Temp; Name : String;
                                     T, RT : Type_Id) is
         K : Natural := 0;
      begin
         --  피연산자의 주소는 R, R + 1에 있다
         Check_Temp (N, R + 2);
         Save_Below (R);
         Put_Wide (T, R, K, R + 2);
         Put_Wide (T, R + 1, K, R + 2);
         Result_Wide (RT, N, R);
         Call_Runtime (Name, N);
         Take_Wide (RT, N, R);
         Restore_Below (R);
      end Wide_Runtime_Binary;

      --  64비트를 넘는 정수와 64비트 이하 부동소수점 사이 (§6.9.3, §6.9.4)
      procedure Wide_Float_Cast (N : Node_Id; R : Temp) is
         Rec : constant Node := Get (N);
         S   : constant Type_Id := Type_Of (Rec.A);
         T   : constant Type_Id := Type_Of (N);
         K   : Natural := 0;
         procedure Imm_Arg (V : Natural) is
         begin
            M.Load_Immediate (R + 1, Interfaces.Unsigned_64 (V));
            M.Move_To_Argument (K, R + 1);
            K := K + 1;
         end Imm_Arg;
      begin
         Check_Temp (N, R + 2);
         Value (Rec.A, R);
         Save_Below (R);
         if Is_Wide (S) then
            Put_Wide (S, R, K, R + 1);
            Imm_Arg (Types.Get (T).Exp_Bits);
            Imm_Arg (Types.Get (T).Sig_Bits);
            Call_Runtime ("kw_" & (if Types.Get (S).Signed then "s" else "u")
                          & Img (Types.Get (S).Cells) & "_to_f", N);
            M.Move_From_Result (R);
            M.Normalize (R, (Types.Get (T).Cells, False));
         else
            M.Move_To_Argument (0, R);
            K := 1;
            Imm_Arg (Types.Get (S).Exp_Bits);
            Imm_Arg (Types.Get (S).Sig_Bits);
            Imm_Arg ((if Types.Get (T).Signed then 1 else 0));
            Result_Wide (T, N, R + 1);
            Call_Runtime ("kw_f_to_" & Img (Types.Get (T).Cells), N);
            Take_Wide (T, N, R);
         end if;
         Restore_Below (R);
      end Wide_Float_Cast;

      --  다형 본문의 수 연산 (§9.5.2): 산술 디스크립터로 수 타입을 가려 그
      --  타입의 연산을 하는 보조 루틴 kpoly_N을 부른다. (x0 결과 자리,
      --  x1·x2 피연산자의 자리, x3 산술 디스크립터). 비교는 x0에 0/1.
      function Poly_Label (Op : Token_Kind) return String is
        ("kpoly_" & Img (Token_Kind'Pos (Base_Op (Op))));

      procedure Poly_Arith (N : Node_Id; R : Temp) is
         Rec  : constant Node := Get (N);
         T    : constant Type_Id := Type_Of (Rec.A);
         Cmp  : constant Boolean :=
           Rec.Op in P_Eq_Eq | P_Ne | P_Lt | P_Gt | P_Le | P_Ge;
      begin
         if Rec.Op in P_Plus_At | P_Star_At then
            Unimplemented (N, "widening operations in a lowered body");
         end if;
         if not Poly_Ops.Contains (Token_Kind'Pos (Base_Op (Rec.Op))) then
            Poly_Ops.Append (Token_Kind'Pos (Base_Op (Rec.Op)));
         end if;
         Check_Temp (N, R + 2);
         Value (Rec.A, R);
         Value (Rec.B, R + 1);
         for K in 0 .. Integer (R) - 1 loop
            M.Save_Temp (Temp (K));
         end loop;
         M.Move_To_Argument (1, R);
         M.Move_To_Argument (2, R + 1);
         if Cmp then
            M.Load_Immediate (R + 2, 0);
         else
            Frame_Addr (R + 2, Node_Temps (N));
         end if;
         M.Move_To_Argument (0, R + 2);
         Bound_Desc (T, -2, R + 2, N);
         M.Move_To_Argument (3, R + 2);
         M.Call (Asm_Symbol (Poly_Label (Rec.Op)));
         if Cmp then
            M.Move_From_Result (R);
         else
            Frame_Addr (R, Node_Temps (N));
         end if;
         for K in reverse 0 .. Integer (R) - 1 loop
            M.Restore_Temp (Temp (K));
         end loop;
      end Poly_Arith;

      Poly_Cast_Needed : Boolean := False;

      function Num_Name (I : Positive) return String is
        (case I is
           when 1 => "ui1", when 2 => "ui2", when 3 => "ui4",
           when 4 => "ui8", when 5 => "si1", when 6 => "si2",
           when 7 => "si4", when 8 => "si8", when 9 => "fe5s10",
           when 10 => "fe8s7", when 11 => "fe8s23",
           when others => "fe11s52");

      --  산술 디스크립터 (Temp D가 가리킨다)가 X의 것이 아니면 Next로
      procedure Unless_Arith (D : Temp; X : Type_Id; Next : Label;
                              S1, S2 : Temp) is
         XR  : constant Type_Rec := Types.Get (X);
         Cls : constant Natural :=
           (if XR.Kind = Ty_Float then 3 elsif XR.Signed then 1 else 0);
      begin
         M.Load_Field (S1, D, 0, (1, False));
         M.Load_Immediate (S2, Interfaces.Unsigned_64 (Cls));
         M.Compare_And_Branch (S1, S2, Ne, Next);
         M.Load_Field (S1, D, 2, (1, False));
         M.Load_Immediate
           (S2, Interfaces.Unsigned_64
                  (if XR.Kind = Ty_Float then XR.Exp_Bits else 0));
         M.Compare_And_Branch (S1, S2, Ne, Next);
         M.Load_Field (S1, D, 3, (1, False));
         M.Load_Immediate
           (S2, Interfaces.Unsigned_64
                  (if XR.Kind = Ty_Float then XR.Sig_Bits else 8 * XR.Cells));
         M.Compare_And_Branch (S1, S2, Ne, Next);
      end Unless_Arith;

      --  산술 디스크립터를 Dst에: 열린 타입이면 받은 것, 아니면 정적
      procedure Arith_Into (T : Type_Id; Dst : Temp; At_N : Node_Id) is
      begin
         if Types.Is_Open (T) then
            Bound_Desc (T, -2, Dst, At_N);
         else
            M.Data_Address (Dst, Arith_Desc (T));
         end if;
      end Arith_Into;

      --  다형 수 변환 (§6.9): kpoly_cast (x0 결과 자리, x1 원천 자리,
      --  x2 원천의 산술 디스크립터, x3 대상의 산술 디스크립터)
      procedure Poly_Cast (N : Node_Id; R : Temp) is
         Rec : constant Node := Get (N);
         ST  : constant Type_Id := Type_Of (Rec.A);
         T   : constant Type_Id := Type_Of (N);
      begin
         Poly_Cast_Needed := True;
         Check_Temp (N, R + 2);
         Value (Rec.A, R);
         if not Types.Is_Open (ST) then
            Frame_Addr (R + 1, Lowered_Args (N));
            M.Store_Field (R, R + 1, 0, Shape (N, ST));
            M.Move (R, R + 1);
         end if;
         for K in 0 .. Integer (R) - 1 loop
            M.Save_Temp (Temp (K));
         end loop;
         M.Move_To_Argument (1, R);
         Frame_Addr (R + 1, Node_Temps (N));
         M.Move_To_Argument (0, R + 1);
         Arith_Into (ST, R + 1, N);
         M.Move_To_Argument (2, R + 1);
         Arith_Into (T, R + 1, N);
         M.Move_To_Argument (3, R + 1);
         M.Call (Asm_Symbol ("kpoly_cast"));
         for K in reverse 0 .. Integer (R) - 1 loop
            M.Restore_Temp (Temp (K));
         end loop;
         Frame_Addr (R, Node_Temps (N));
         if not Types.Is_Open (T) then
            M.Load_Field (R, R, 0, Shape (N, T));
         end if;
      end Poly_Cast;

      procedure Emit_Poly_Cast is
         Done : constant Label := M.New_Label;
         S0, S1, S2, S3 : Natural;
      begin
         Frame_Top := 0;
         S0 := Allocate_Slot (8, 8);
         S1 := Allocate_Slot (8, 8);
         S2 := Allocate_Slot (8, 8);
         S3 := Allocate_Slot (8, 8);
         M.Begin_Function (Asm_Symbol ("kpoly_cast"), Global => False,
                           Frame_Size => KSA.Round_Up (Frame_Top, 16));
         M.Store_Incoming (0, S0, Word);
         M.Store_Incoming (1, S1, Word);
         M.Store_Incoming (2, S2, Word);
         M.Store_Incoming (3, S3, Word);
         for I in 1 .. 12 loop
            declare
               SX   : constant Type_Id := Types.Builtin (Num_Name (I));
               Next : constant Label := M.New_Label;
            begin
               M.Load_Frame (0, S2, Word);
               Unless_Arith (0, SX, Next, 1, 2);
               for J in 1 .. 12 loop
                  declare
                     DX    : constant Type_Id := Types.Builtin (Num_Name (J));
                     Next2 : constant Label := M.New_Label;
                  begin
                     M.Load_Frame (0, S3, Word);
                     Unless_Arith (0, DX, Next2, 1, 2);
                     M.Load_Frame (0, S1, Word);
                     M.Load_Field (0, 0, 0, Shape (No_Node, SX));
                     if Is_Float (SX) or else Is_Float (DX) then
                        Convert (SX, DX, 0, No_Node);
                     else
                        M.Normalize (0, Shape (No_Node, DX));
                     end if;
                     M.Load_Frame (1, S0, Word);
                     M.Store_Field (0, 1, 0, Shape (No_Node, DX));
                     M.Jump (Done);
                     M.Place (Next2);
                  end;
               end loop;
               M.Place (Next);
            end;
         end loop;
         M.Halt;
         M.Place (Done);
         M.End_Function;
      end Emit_Poly_Cast;

      procedure Emit_Poly_Op (Op : Token_Kind) is
         function Name_Of (I : Positive) return String is
           (case I is
              when 1 => "ui1", when 2 => "ui2", when 3 => "ui4",
              when 4 => "ui8", when 5 => "si1", when 6 => "si2",
              when 7 => "si4", when 8 => "si8", when 9 => "fe5s10",
              when 10 => "fe8s7", when 11 => "fe8s23",
              when others => "fe11s52");
         Cmp  : constant Boolean :=
           Op in P_Eq_Eq | P_Ne | P_Lt | P_Gt | P_Le | P_Ge;
         Done : constant Label := M.New_Label;
         S0, S1, S2, S3 : Natural;
      begin
         Frame_Top := 0;
         Spill_Slots.Clear;
         S0 := Allocate_Slot (8, 8);
         S1 := Allocate_Slot (8, 8);
         S2 := Allocate_Slot (8, 8);
         S3 := Allocate_Slot (8, 8);
         M.Begin_Function (Asm_Symbol (Poly_Label (Op)), Global => False,
                           Frame_Size => KSA.Round_Up (Frame_Top, 16));
         M.Store_Incoming (0, S0, Word);
         M.Store_Incoming (1, S1, Word);
         M.Store_Incoming (2, S2, Word);
         M.Store_Incoming (3, S3, Word);
         for I in 1 .. 12 loop
            declare
               X    : constant Type_Id := Types.Builtin (Name_Of (I));
               XR   : constant Type_Rec := Types.Get (X);
               Next : constant Label := M.New_Label;
               Cls  : constant Natural :=
                 (if XR.Kind = Ty_Float then 3 elsif XR.Signed then 1 else 0);
               Sh   : constant Scalar := (XR.Cells, XR.Signed);
            begin
               M.Load_Frame (0, S3, Word);
               M.Load_Field (1, 0, 0, (1, False));
               M.Load_Immediate (2, Interfaces.Unsigned_64 (Cls));
               M.Compare_And_Branch (1, 2, Ne, Next);
               M.Load_Field (1, 0, 2, (1, False));
               M.Load_Immediate
                 (2, Interfaces.Unsigned_64
                       (if XR.Kind = Ty_Float then XR.Exp_Bits else 0));
               M.Compare_And_Branch (1, 2, Ne, Next);
               M.Load_Field (1, 0, 3, (1, False));
               M.Load_Immediate
                 (2, Interfaces.Unsigned_64
                       (if XR.Kind = Ty_Float then XR.Sig_Bits
                        else 8 * XR.Cells));
               M.Compare_And_Branch (1, 2, Ne, Next);
               M.Load_Frame (0, S1, Word);
               M.Load_Field (0, 0, 0, Sh);
               M.Load_Frame (1, S2, Word);
               M.Load_Field (1, 1, 0, Sh);
               if Cmp then
                  if XR.Kind = Ty_Float then
                     Total_Key (X, 0, 2, 3);
                     Total_Key (X, 1, 2, 3);
                  end if;
                  M.Compare_And_Set
                    (0, 0, 1, Comparison (Op, XR.Kind = Ty_Int
                                             and then XR.Signed));
                  M.Move_To_Result (0);
               else
                  Binary_Op (Op, X, 0, No_Node);
                  M.Load_Frame (1, S0, Word);
                  M.Store_Field (0, 1, 0, Sh);
               end if;
               M.Jump (Done);
               M.Place (Next);
            end;
         end loop;
         M.Halt;
         M.Place (Done);
         M.End_Function;
      end Emit_Poly_Op;

      procedure Value (N : Node_Id; R : Temp) is
         Rec : constant Node := Get (N);
         T   : constant Type_Id := Type_Of (N);
      begin
         if Must_Rebase (N, R) then
            Rebased (N, R, Value'Access);
            return;
         end if;
         Check_Temp (N, R);
         if Rec.Kind = N_Instruct then
            for K in 0 .. Integer (R) - 1 loop
               M.Save_Temp (Temp (K));
            end loop;
            Gen_Instruct (N);
            for K in reverse 0 .. Integer (R) - 1 loop
               M.Restore_Temp (Temp (K));
            end loop;
            return;
         elsif Rec.Kind = N_Unary and then Is_Wide (T)
           and then Rec.Op in P_Minus | P_Bang
         then
            --  넓은 정수의 부정과 비트 반전
            Check_Temp (N, R + 2);
            Value (Rec.A, R);
            Wide_Call ((if Rec.Op = P_Minus then W_Neg else W_Not), T, R,
                       Node_Temps (N));
            Frame_Addr (R, Node_Temps (N));
            return;
         elsif Rec.Kind = N_Unary and then Is_Wide_Float (T)
           and then Rec.Op = P_Minus
         then
            --  부호 비트만 뒤집는다
            Check_Temp (N, R + 2);
            Value (Rec.A, R);
            Frame_Addr (R + 1, Node_Temps (N));
            M.Copy_Memory (R + 1, R, KSA.Size (T));
            M.Load_Field (R + 2, R + 1, KSA.Size (T) - 8, Word);
            M.Load_Immediate (R, Interfaces.Shift_Left (1, 63));
            M.Arith (Bit_Xor, R + 2, R + 2, R, Word);
            M.Store_Field (R + 2, R + 1, KSA.Size (T) - 8, Word);
            M.Move (R, R + 1);
            return;
         elsif Rec.Kind = N_Cast and then not Rec.Flags (F_Reinterpret)
           and then (Is_Wide_Float (T) or else Is_Wide_Float (Type_Of (Rec.A)))
         then
            Quad_Cast (N, R);
            return;
         elsif Rec.Kind = N_Cast and then not Rec.Flags (F_Reinterpret)
           and then (Is_Wide (T) or else Is_Wide (Type_Of (Rec.A)))
         then
            if Is_Float (T) or else Is_Float (Type_Of (Rec.A)) then
               Wide_Float_Cast (N, R);
            else
               Wide_Cast (N, R);
            end if;
            return;
         end if;
         if Rec.Kind = N_Unary and then Rec.Op = P_Star
           and then Kind (Type_Of (Rec.A)) = Ty_Ref
           and then Types.Get (Type_Of (Rec.A)).Mods.Atomic
           and then Is_Aggregate (T)
         then
            Unimplemented (N, "atomic accesses to composite values (§8.4)");
         end if;
         if R > 0 and then Spill_Slots.Contains (N) then
            --  문을 담은 구성은 Temp 0부터 쓴다: 살아 있는 임시값을
            --  프레임에 내려 둔다
            for K in 0 .. Natural (R) - 1 loop
               M.Store_Frame (Temp (K), Spill_Slots (N) - 8 * K, Word);
            end loop;
            Value (N, 0);
            M.Move (R, 0);
            for K in 0 .. Natural (R) - 1 loop
               M.Load_Frame (Temp (K), Spill_Slots (N) - 8 * K, Word);
            end loop;
            return;
         end if;
         if Rec.Flags (F_Target) and then Rec.Kind in N_If | N_Match
           and then N /= Raw_Target
         then
            --  express가 겨누는 if·match: 값은 모두 자리를 거친다 (§7.8)
            declare
               Done  : constant Label := M.New_Label;
               Slot  : constant Natural :=
                 (if Value_Slots.Contains (N) then Value_Slots (N) else 0);
               Saved : constant Node_Id := Raw_Target;
            begin
               Loops.Append
                 (Loop_Labels'(N, Done, Done, Natural (Live.Length), Slot,
                               M.Stack_Depth));
               Raw_Target := N;
               Value (N, R);
               Raw_Target := Saved;
               Loops.Delete_Last;
               Store_Result (T, R, Slot);
               M.Place (Done);
               Load_Result (T, R, Slot);
            end;
            return;
         end if;
         if Needs_Destroy (T) and then not Consumed.Contains (N) then
            Unimplemented (N, "this use of a value whose type has a"
                           & " destructor (§8.8)");
         end if;
         if N /= Raw_Node and then Is_Dyn_Decay (N) then
            --  &T → &dyn P: ptr, tyd, prd를 만든다 (§9.6)
            --  &[T; N] → &[T]: ptr, len을 만든다 (§8.2.5)
            declare
               Saved  : constant Node_Id := Raw_Node;
               Target : constant Type_Id := Types.Get (Raw_Type (N)).Target;
            begin
               Raw_Node := N;
               Value (N, R);
               Raw_Node := Saved;
               Check_Temp (N, R + 1);
               Frame_Addr (R + 1, Dyn_Temps (N));
               M.Store_Field (R, R + 1, 0, Word);
               if Kind (T) = Ty_Slice then
                  M.Load_Immediate
                    (R, Interfaces.Unsigned_64 (Types.Get (Target).Length));
                  M.Store_Field (R, R + 1, 8, Word);
               else
                  M.Data_Address (R, Type_Desc (Target));
                  M.Store_Field (R, R + 1, 8, Word);
                  M.Data_Address
                    (R, Proto_Desc
                          (Target, Types.Get (Types.Get (T).Target).Index));
                  M.Store_Field (R, R + 1, 16, Word);
               end if;
               M.Move (R, R + 1);
            end;
            return;
         end if;
         case Rec.Kind is
            when N_Int_Lit | N_Char_Lit | N_Float_Lit =>
               if Poly_Mode and then Types.Is_Open (T) then
                  --  si1 값을 그 타입으로 (§4.10.2)
                  Poly_Cast_Needed := True;
                  Check_Temp (N, R + 2);
                  M.Load_Immediate
                    (R, Interfaces.Unsigned_64'Value
                          (Ada.Numerics.Big_Numbers.Big_Integers.To_String
                             (Check.Int_Value (N))));
                  Frame_Addr (R + 1, Lowered_Args (N));
                  M.Store_Field (R, R + 1, 0, (1, True));
                  for K in 0 .. Integer (R) - 1 loop
                     M.Save_Temp (Temp (K));
                  end loop;
                  M.Move_To_Argument (1, R + 1);
                  Frame_Addr (R + 1, Node_Temps (N));
                  M.Move_To_Argument (0, R + 1);
                  Arith_Into (Types.Builtin ("si1"), R + 1, N);
                  M.Move_To_Argument (2, R + 1);
                  Arith_Into (T, R + 1, N);
                  M.Move_To_Argument (3, R + 1);
                  M.Call (Asm_Symbol ("kpoly_cast"));
                  for K in reverse 0 .. Integer (R) - 1 loop
                     M.Restore_Temp (Temp (K));
                  end loop;
                  Frame_Addr (R, Node_Temps (N));
               elsif Is_Wide (T) or else Is_Wide_Float (T) then
                  Wide_Literal (N, R);
               else
                  Literal (N, R);
               end if;

            when N_String_Lit =>
               String_Literal (N, R);

            when N_Intrinsic =>
               --  타입 질의 (§6.13.1): 열린 타입이면 실행 중 배치에서
               declare
                  Q : constant Type_Id := Raw_Type (Rec.A);
                  W : constant String := Idents.Image (Rec.Name);
               begin
                  if W = "bound" then
                     --  verdict[%void, void] (§6.13.2): Pass의 페이로드는
                     --  디스크립터의 주소
                     declare
                        B : constant Check.Bound_Result :=
                          Check.Bound_Query (N);
                        V : constant Positive := Side_Variant (T, B.Pass);
                     begin
                        Check_Temp (N, R + 2);
                        Frame_Addr (R, Node_Temps (N));
                        M.Load_Immediate (R + 1, Bits (Variant_Value (T, V)));
                        M.Store_Field
                          (R + 1, R, 0, Shape (N, KSA.Disc_Type (T)));
                        if B.Pass then
                           if B.Code = 0 then
                              Type_Desc_Into (Q, R + 1, N);
                           else
                              Bound_Desc (Q, B.Code, R + 1, N);
                           end if;
                           M.Store_Field
                             (R + 1, R, KSA.Variant_Field_Offset (T, V, 1),
                              Word);
                        end if;
                     end;
                  elsif not Dynamic_Size (Q) then
                     M.Load_Immediate
                       (R, Interfaces.Unsigned_64
                             (Check.Intrinsic_Value (N, Q)));
                  elsif W = "size" then
                     Size_Into (Q, R, N);
                  elsif W = "align" then
                     Align_Into (Q, R, N);
                  else
                     Field_Off_Into (Q, Rec.Index, R);
                  end if;
               end;

            when N_Name =>
               if Rec.Sym /= 0
                 and then Symbols.Get (Symbol_Id (Rec.Sym)).Kind = Sym_Dep
               then
                  --  의존 매개변수: 이 인스턴스의 인자 (§4.10)
                  declare
                     V : constant Type_Id :=
                       Sub (Type_Id (Symbols.Get (Symbol_Id (Rec.Sym)).Index));
                  begin
                     if Kind (V) /= Ty_Value and then Env_Dep.Contains (V)
                     then
                        M.Load_Frame (R, Env_Dep (V), Shape (N, T));
                     elsif Kind (V) /= Ty_Value then
                        Unimplemented (N, "this dependence parameter in a"
                                       & " lowered body (§4.10.2)");
                     else
                        M.Load_Immediate
                          (R, Interfaces.Unsigned_64'Mod
                                (Types.Get (V).Value));
                        M.Normalize (R, Shape (N, T));
                     end if;
                  end;
               elsif Rec.Sym /= 0
                 and then Symbols.Get (Symbol_Id (Rec.Sym)).Kind = Sym_Fn
               then
                  --  서브루틴을 가리키는 값 (§5.10)
                  if not Types.Get (Type_Id (Symbols.Get
                                               (Symbol_Id (Rec.Sym)).Ty))
                           .Generics.Is_Empty
                  then
                     --  제네릭 서브루틴: lowered 진입점 (§4.10.2)
                     if Symbols.Get (Symbol_Id (Rec.Sym)).Imported then
                        M.Import_Address
                          (R, Link_Symbol (Symbol_Id (Rec.Sym)));
                     else
                        M.Data_Address
                          (R, Asm_Symbol
                                (Lowered_Entry (Symbol_Id (Rec.Sym))));
                     end if;
                  elsif Helper
                    and then Symbols.Get (Symbol_Id (Rec.Sym)).Imported
                  then
                     M.Data_Address (R, Asm_Symbol ("kxe_forbidden"));
                  elsif Symbols.Get (Symbol_Id (Rec.Sym)).Imported then
                     M.Import_Address
                       (R, Link_Symbol (Symbol_Id (Rec.Sym)));
                  else
                     M.Data_Address (R, Link_Symbol (Symbol_Id (Rec.Sym)));
                  end if;
               elsif Is_Static (N) then
                  if Class_Of (T) /= Nothing then
                     Static_Object_Address (N, R);
                     if Class_Of (T) = Scalar_Class then
                        M.Load_Field (R, R, 0, Shape (N, T));
                     end if;
                  end if;
               elsif Is_Aggregate (T) then
                  Frame_Addr (R, Slot_Of (N));
               elsif Class_Of (T) = Scalar_Class then
                  M.Load_Frame (R, Slot_Of (N), Shape (N, T));
               end if;

            when N_Call =>
               Invoke (N, R, Want_Result => True);

            when N_Construct =>
               if Class_Of (T) /= Nothing then
                  Construct (N, R);
               else
                  Effect (N);
               end if;

            when N_Anon =>
               Construct_Anon (N, R);

            when N_Cas =>
               --  joint access (§8.6): 읽은 값과 성패를 verdict로
               declare
                  RT   : constant Type_Id :=
                    Types.Get (Type_Of (Rec.A)).Target;
                  S    : constant Scalar := Shape (N, RT);
               begin
                  Check_Temp (N, R + 3);
                  Value (Rec.A, R);
                  Value (Rec.B, R + 1);
                  Value (Rec.C, R + 2);
                  M.Move (R + 3, R + 1);
                  M.Compare_Swap (R + 1, R + 2, R, S.Size);
                  M.Normalize (R + 1, S);
                  M.Compare_And_Set (R + 3, R + 1, R + 3, Eq);
                  Frame_Addr (R, Node_Temps (N));
                  M.Store_Field (R + 3, R, 0, Shape (N, KSA.Disc_Type (T)));
                  M.Store_Field (R + 1, R, KSA.Variant_Field_Offset (T, 1, 1),
                                 S);
               end;

            when N_Fence =>
               null;

            when N_Trap =>
               M.Data_Address (R, Asm_Symbol ("ktrap"));

            when N_Const_Block =>
               --  번역 시점에 평가한 값 (§6.11)
               M.Data_Address (R, Root_Label (N));
               if Class_Of (T) = Scalar_Class then
                  M.Load_Field (R, R, 0, Shape (N, T));
               end if;

            when N_Eval_Cond =>
               --  도우미는 번역 기계에서 평가한다 (§6.11)
               declare
                  Lead : constant Boolean := Helper and then Rec.Op = K_Xlat;
               begin
                  if Lead then
                     Value (Rec.B, R);
                  elsif Rec.C /= No_Node then
                     Value (Rec.C, R);
                  end if;
               end;

            when N_Array_Con | N_Repeat =>
               if Rec.Kind = N_Array_Con and then Dynamic_Size (T) then
                  --  열린 원소 타입: 실행 중의 원소 크기로
                  declare
                     E_T : constant Type_Id := Types.Get (T).Target;
                  begin
                     Check_Temp (N, R + 4);
                     Frame_Addr (R, Node_Temps (N));
                     for I in 1 .. Rec.List.Count loop
                        Size_Into (E_T, R + 2, N);
                        M.Load_Immediate
                          (R + 1, Interfaces.Unsigned_64 (I - 1));
                        M.Arith (Mul, R + 1, R + 1, R + 2, Word);
                        M.Arith (Add, R + 1, R, R + 1, Word);
                        Store_Value (Item (Rec.List, I), R + 1, 0, R + 2);
                     end loop;
                  end;
               else
                  --  원소는 위치 × 원소 크기에 (§5.7, §6.2.5)
                  declare
                     E_T  : constant Type_Id := Types.Get (T).Target;
                     Size : constant Natural := KSA.Size (E_T);
                  begin
                     Check_Temp (N, R + 3);
                     Frame_Addr (R, Node_Temps (N));
                     if Rec.Kind = N_Array_Con then
                        for I in 1 .. Rec.List.Count loop
                           Store_Value (Item (Rec.List, I), R, (I - 1) * Size,
                                        R + 1);
                        end loop;
                     elsif Types.Get (T).Length = 0 or else Size = 0 then
                        Effect (Rec.A);
                     else
                        --  초기식을 한 번 평가해 모든 원소에 복사한다
                        declare
                           Again : constant Label := M.New_Label;
                        begin
                           Value (Rec.A, R + 1);
                           M.Move (R + 2, R);
                           M.Load_Immediate
                             (R + 3, Interfaces.Unsigned_64
                                       (Size * Types.Get (T).Length));
                           M.Arith (Add, R + 3, R + 2, R + 3, Word);
                           M.Place (Again);
                           if Is_Aggregate (E_T) then
                              M.Copy_Memory (R + 2, R + 1, Size);
                           else
                              M.Store_Field (R + 1, R + 2, 0, Shape (N, E_T));
                           end if;
                           M.Add_Immediate (R + 2, R + 2, Size);
                           M.Compare_And_Branch (R + 2, R + 3, Lo, Again);
                        end;
                     end if;
                  end;
               end if;
            when N_Unwritten =>
               if Is_Aggregate (T) then
                  Frame_Addr (R, Node_Temps (N));
               elsif Class_Of (T) = Scalar_Class then
                  M.Load_Frame (R, Node_Temps (N), Shape (N, T));
               end if;

            when N_Wild_Construct =>
               declare
                  V : constant Long_Long_Integer :=
                    Long_Long_Integer'Value (To_String (Rec.Text));
               begin
                  if Scalar_Variant (T) then
                     M.Load_Immediate (R, Bits (V));
                  else
                     Check_Temp (N, R + 1);
                     Frame_Addr (R, Node_Temps (N));
                     M.Zero_Memory (R, KSA.Size (T));
                     if KSA.Disc_Type (T) /= Void then
                        M.Load_Immediate (R + 1, Bits (V));
                        M.Store_Field
                          (R + 1, R, 0, Shape (N, KSA.Disc_Type (T)));
                     end if;
                  end if;
               end;

            when N_Unary =>
               case Rec.Op is
                  when P_Minus =>
                     Value (Rec.A, R);
                     if Is_Float (T) then
                        --  부호 비트만 뒤집는다
                        Check_Temp (N, R + 1);
                        M.Load_Immediate (R + 1, Sign_Mask (T));
                        M.Arith (Bit_Xor, R, R, R + 1, Word);
                     else
                        M.Unary (Neg, R, R);
                        M.Normalize (R, Shape (N, T));
                     end if;
                  when P_Plus =>
                     Value (Rec.A, R);
                  when P_Bang =>
                     if Is_Contract (T) then
                        Invert (N, R);
                     else
                        Value (Rec.A, R);
                        M.Unary (Bit_Not, R, R);
                        M.Normalize (R, Shape (N, T));
                     end if;
                  when P_Star =>
                     Value (Rec.A, R);
                     if Class_Of (T) = Scalar_Class then
                        M.Load_Field (R, R, 0, Shape (N, T));
                     end if;
                  when P_Amp | P_Dollar | P_Percent =>
                     if Object_Expr (Rec.A) then
                        Address (Rec.A, R);
                     elsif Is_Aggregate (Type_Of (Rec.A)) then
                        --  값이 이미 임시 자리에 있다
                        Value (Rec.A, R);
                     else
                        Check_Temp (N, R + 1);
                        Value (Rec.A, R);
                        Frame_Addr (R + 1, Node_Temps (N));
                        M.Store_Field
                          (R, R + 1, 0, Shape (Rec.A, Type_Of (Rec.A)));
                        M.Move (R, R + 1);
                     end if;
                  when others =>
                     Unimplemented (N, "this unary operator");
               end case;

            when N_Binary =>
               if Dynamic_Size (Type_Of (Rec.A))
                 and then Rec.Op not in K_And | K_Or | K_Xor
               then
                  Poly_Arith (N, R);
                  return;
               elsif Is_Wide (Type_Of (Rec.A))
                 and then Rec.Op not in K_And | K_Or | K_Xor
               then
                  Wide_Binary (N, R);
                  return;
               elsif Is_Wide_Float (Type_Of (Rec.A))
                 and then Rec.Op not in K_And | K_Or | K_Xor
               then
                  Quad_Binary (N, R);
                  return;
               end if;
               case Rec.Op is
                  when P_Eq_Eq | P_Ne | P_Lt | P_Gt | P_Le | P_Ge =>
                     Value (Rec.A, R);
                     Check_Temp (N, R + 1);
                     Value (Rec.B, R + 1);
                     if Is_Float (Type_Of (Rec.A)) then
                        Check_Temp (N, R + 3);
                        Total_Key (Type_Of (Rec.A), R, R + 2, R + 3);
                        Total_Key (Type_Of (Rec.A), R + 1, R + 2, R + 3);
                     end if;
                     M.Compare_And_Set
                       (R, R, R + 1,
                        Comparison (Rec.Op, Is_Signed (Type_Of (Rec.A))));
                  when K_And | K_Or =>
                     Success_Flag (N, R);
                  when K_Xor =>
                     --  두 피연산자 모두 평가하고 성공 여부를 비교
                     Check_Temp (N, R + 1);
                     Success_Flag (Rec.A, R);
                     Success_Flag (Rec.B, R + 1);
                     M.Arith (Bit_Xor, R, R, R + 1, (1, False));
                  when P_Plus_At | P_Star_At =>
                     Value (Rec.A, R);
                     Check_Temp (N, R + 1);
                     Value (Rec.B, R + 1);
                     Widening_Op (Rec.Op, Type_Of (Rec.A), R, Node_Temps (N),
                                  N);
                  when others =>
                     if Kind (T) = Ty_Slice then
                        --  비관리 slice 참조: .ptr만 옮기고 .len은 그대로
                        Value (Rec.A, R);
                        Check_Temp (N, R + 2);
                        Frame_Addr (R + 1, Node_Temps (N));
                        M.Copy_Memory (R + 1, R, 16);
                        M.Load_Field (R, R + 1, 0, Word);
                        M.Save_Temp (R + 1);
                        Value (Rec.B, R + 1);
                        Binary_Op
                          (Rec.Op, Types.Ref (Types.Get (T).Target,
                                              Types.Unmanaged),
                           R, N);
                        M.Restore_Temp (R + 1);
                        M.Store_Field (R, R + 1, 0, Word);
                        M.Move (R, R + 1);
                     else
                        Value (Rec.A, R);
                        Check_Temp (N, R + 1);
                        Value (Rec.B, R + 1);
                        Binary_Op (Rec.Op, T, R, N);
                     end if;
               end case;

            when N_Cast =>
               if Poly_Mode and then not Rec.Flags (F_Reinterpret)
                 and then (Types.Is_Open (T)
                           or else Types.Is_Open (Type_Of (Rec.A)))
               then
                  Poly_Cast (N, R);
               elsif Rec.Flags (F_Reinterpret) then
                  --  비트를 그대로 (§6.9.8)
                  declare
                     ST : constant Type_Id := Type_Of (Rec.A);
                  begin
                     case Class_Of (ST) is
                        when Nothing =>
                           Effect (Rec.A);
                        when Scalar_Class =>
                           Value (Rec.A, R);
                           if Is_Aggregate (T) then
                              Check_Temp (N, R + 1);
                              Frame_Addr (R + 1, Node_Temps (N));
                              M.Store_Field (R, R + 1, 0, Shape (N, ST));
                              M.Move (R, R + 1);
                           elsif Class_Of (T) = Scalar_Class then
                              M.Normalize (R, Shape (N, T));
                           end if;
                        when Aggregate_Class =>
                           Value (Rec.A, R);
                           if Class_Of (T) = Scalar_Class then
                              M.Load_Field (R, R, 0, Shape (N, T));
                           end if;
                     end case;
                  end;
               elsif Is_Variant (Type_Of (Rec.A)) then
                  Extract_Discriminant (N, R);
               elsif Is_Float (T) or else Is_Float (Type_Of (Rec.A)) then
                  Value (Rec.A, R);
                  Convert (Type_Of (Rec.A), T, R, N);
               else
                  Value (Rec.A, R);
                  if Is_Int (T) then
                     M.Normalize (R, Shape (N, T));
                  end if;
               end if;

            when N_Field =>
               declare
                  Base_T : constant Type_Id := Type_Of (Rec.A);
                  Target : constant Type_Id :=
                    (if Kind (Base_T) = Ty_Ref then Types.Get (Base_T).Target
                     else Base_T);
               begin
                  if Kind (Base_T) = Ty_Slice then
                     --  slice 참조의 .ptr, .len (§8.2.5)
                     Value (Rec.A, R);
                     M.Load_Field
                       (R, R, (if Idents.Image (Rec.Name) = "len" then 8
                               else 0), Word);
                  elsif Kind (Target) = Ty_Array then
                     if Idents.Image (Rec.Name) = "len" then
                        M.Load_Immediate
                          (R, Interfaces.Unsigned_64
                                (Types.Get (Target).Length));
                     elsif Kind (Base_T) = Ty_Ref then
                        --  참조를 거친 투영: 배열의 주소가 첫 원소의 주소
                        Value (Rec.A, R);
                     else
                        Address (Rec.A, R);
                     end if;
                  else
                     Address (N, R);
                     if Class_Of (T) = Scalar_Class then
                        M.Load_Field (R, R, 0, Shape (N, T));
                     end if;
                  end if;
               end;

            when N_Match =>
               Gen_Match (N, R, Want => True);

            when N_If =>
               if Pattern_If (N) then
                  Gen_If_Pattern (N, R, Want => True);
                  return;
               end if;
               declare
                  Else_L : constant Label := M.New_Label;
                  Done_L : constant Label := M.New_Label;

                  procedure Arm (E : Node_Id) is
                  begin
                     Value (E, R);
                     if Is_Aggregate (T) and then not Check.Diverges (E) then
                        Check_Temp (N, R + 2);
                        Frame_Addr (R + 1, Node_Temps (N));
                        Copy_Of (R + 1, R, T);
                     end if;
                     if Consumed.Contains (N) and then not Check.Diverges (E)
                     then
                        --  갈래의 값을 옮겼다 (§8.7)
                        Check_Temp (N, R + 2);
                        Release (E, R + 1);
                     end if;
                  end Arm;
               begin
                  Branch (Rec.A, Else_L, When_Pass => False, R => R);
                  Arm (Rec.B);
                  M.Jump (Done_L);
                  M.Place (Else_L);
                  Arm (Rec.C);
                  M.Place (Done_L);
                  if Is_Aggregate (T) then
                     Frame_Addr (R, Node_Temps (N));
                  end if;
               end;

            when N_Return | N_Break | N_Continue | N_Block | N_Airside
               | N_While | N_Loop | N_Assign | N_Express =>
               Effect (N);
               if Value_Slots.Contains (N) then
                  Load_Result (T, R, Value_Slots (N));
               elsif Rec.Kind = N_Airside and then Value_Slots.Contains (Rec.A)
               then
                  Load_Result (T, R, Value_Slots (Rec.A));
               end if;

            when others =>
               Unimplemented (N, "values of this expression");
         end case;
      end Value;

      procedure Branch
        (N : Node_Id; Target : Label; When_Pass : Boolean; R : Temp := 0)
      is
         Rec : constant Node := Get (N);
      begin
         if Rec.Kind = N_Binary
           and then Rec.Op in P_Eq_Eq | P_Ne | P_Lt | P_Gt | P_Le | P_Ge
           and then (Dynamic_Size (Type_Of (Rec.A))
                     or else Is_Wide (Type_Of (Rec.A))
                     or else (Kind (Type_Of (Rec.A)) = Ty_Float
                              and then Types.Get (Type_Of (Rec.A)).Cells > 8))
         then
            --  다형·넓은 정수 비교: 0/1을 얻어 가른다
            Value (N, R);
            M.Test_And_Branch (R, 0, not When_Pass, Target);
         elsif Rec.Kind = N_Binary
           and then Rec.Op in P_Eq_Eq | P_Ne | P_Lt | P_Gt | P_Le | P_Ge
         then
            declare
               C : constant Condition :=
                 Comparison (Rec.Op, Is_Signed (Type_Of (Rec.A)));
            begin
               Value (Rec.A, R);
               Check_Temp (N, R + 1);
               Value (Rec.B, R + 1);
               if Is_Float (Type_Of (Rec.A)) then
                  Check_Temp (N, R + 3);
                  Total_Key (Type_Of (Rec.A), R, R + 2, R + 3);
                  Total_Key (Type_Of (Rec.A), R + 1, R + 2, R + 3);
               end if;
               M.Compare_And_Branch
                 (R, R + 1, (if When_Pass then C else Negate (C)), Target);
            end;
         elsif Rec.Kind = N_Binary and then Rec.Op in K_And | K_Or then
            --  단락 평가 (§7.2.2)
            if (Rec.Op = K_And) = When_Pass then
               declare
                  Skip : constant Label := M.New_Label;
               begin
                  Branch (Rec.A, Skip, not When_Pass, R);
                  Branch (Rec.B, Target, When_Pass, R);
                  M.Place (Skip);
               end;
            else
               Branch (Rec.A, Target, When_Pass, R);
               Branch (Rec.B, Target, When_Pass, R);
            end if;
         elsif Rec.Kind = N_Unary and then Rec.Op = P_Bang
           and then Is_Contract (Type_Of (N))
         then
            --  반전한 값의 성패는 원래 값의 반대
            Branch (Rec.A, Target, not When_Pass, R);
         else
            Discriminant (N, R);
            Branch_On_Side (Type_Of (N), R, When_Pass, Target, N);
         end if;
      end Branch;

      --  inline instruct 블록 (§6.12)
      procedure Gen_Instruct (N : Node_Id) is
         Rec   : constant Node := Get (N);
         Text  : constant String := To_String (Rec.Text);
         Count : constant Natural := Rec.List.Count;
         Regs  : array (1 .. Count) of Unbounded_String;
         Seq   : Natural := 0;
         K     : Natural := 0;
         Out_T : Unbounded_String;
         Clobbers : array (1 .. 64) of Unbounded_String;
         NC    : Natural := 0;
         Text_Taken : array (0 .. 63) of Boolean := [others => False];

         function Item_Size (I : Positive) return Positive is
            IR : constant Node := Get (Item (Rec.List, I));
            S  : Natural := 1;
         begin
            if IR.A /= No_Node then
               S := Natural'Max (S, KSA.Size (Type_Of (IR.A)));
            end if;
            if IR.B /= No_Node then
               S := Natural'Max (S, KSA.Size (Type_Of (IR.B)));
            end if;
            return S;
         end Item_Size;

         --  'N 또는 '?의 차례 → 그 항목
         function Positional (Index : Natural) return Natural is
            Taken : array (1 .. Count) of Boolean := [others => False];
            Next  : Natural := 0;
         begin
            --  'N 대상이 먼저 제 색인을 갖고, '?는 남은 가장 낮은 색인
            for I in 1 .. Count loop
               declare
                  Tg : constant String :=
                    To_String (Get (Item (Rec.List, I)).Text);
               begin
                  if Tg'Length > 1 and then Tg (Tg'First + 1) in '0' .. '9'
                    and then Natural'Value (Tg (Tg'First + 1 .. Tg'Last))
                             = Index
                  then
                     return I;
                  end if;
               end;
            end loop;
            for I in 1 .. Count loop
               declare
                  Tg : constant String :=
                    To_String (Get (Item (Rec.List, I)).Text);
               begin
                  if Tg = "'?" then
                     --  이 '?의 색인: 'N이 쓰지 않은 것 가운데 Next번째
                     loop
                        exit when not (for some J in 1 .. Count =>
                                         To_String (Get (Item (Rec.List, J))
                                                      .Text)'Length > 1
                                         and then To_String
                                           (Get (Item (Rec.List, J)).Text)
                                           (2) in '0' .. '9'
                                         and then Natural'Value
                                           (To_String (Get (Item (Rec.List, J))
                                                         .Text)
                                              (2 .. To_String
                                                 (Get (Item (Rec.List, J))
                                                    .Text)'Last)) = Next);
                        Next := Next + 1;
                     end loop;
                     if Next = Index then
                        return I;
                     end if;
                     Next := Next + 1;
                  end if;
               end;
            end loop;
            pragma Unreferenced (Taken);
            return 0;
         end Positional;
      begin
         --  레지스터를 정한다
         for I in 1 .. Count loop
            declare
               IR : constant Node := Get (Item (Rec.List, I));
               Tg : constant String := To_String (IR.Text);
            begin
               if Idents.Image (IR.Name) = "clobber" then
                  declare
                     J : Natural := Tg'First;
                  begin
                     while J <= Tg'Last loop
                        declare
                           E : Natural := J;
                        begin
                           while E <= Tg'Last and then Tg (E) /= ' ' loop
                              E := E + 1;
                           end loop;
                           if E > J then
                              if not M.Is_Mill_Register (Tg (J .. E - 1)) then
                                 Unimplemented
                                   (N, "the mill identifier "
                                    & Tg (J .. E - 1) & " (§6.12)");
                              end if;
                              NC := NC + 1;
                              Clobbers (NC) :=
                                To_Unbounded_String (Tg (J .. E - 1));
                           end if;
                           J := E + 1;
                        end;
                     end loop;
                  end;
               elsif Tg (Tg'First) /= ''' then
                  if not M.Is_Mill_Register (Tg) then
                     Unimplemented (N, "the mill identifier " & Tg
                                    & " (§6.12)");
                  end if;
                  Regs (I) := To_Unbounded_String (Tg);
               else
                  if K > 25 then
                     Unimplemented (N, "more than 26 operands of an"
                                    & " instruct block");
                  end if;
                  Regs (I) := To_Unbounded_String
                    (M.Operand_Register (K, Item_Size (I)));
                  if K >= 16 then
                     --  callee-saved 레지스터: 블록 앞뒤로 지킨다
                     NC := NC + 1;
                     Clobbers (NC) := To_Unbounded_String
                       (M.Operand_Register (K, 8));
                  end if;
                  K := K + 1;
               end if;
            end;
         end loop;
         --  명령 텍스트: escape를 풀고 Kurt operand를 레지스터로
         declare
            J        : Natural := Text'First;
            Inline_N : Natural := 0;
         begin
            while J <= Text'Last loop
               if Text (J) = '\' and then J < Text'Last then
                  Append (Out_T, Text (J + 1));
                  J := J + 2;
               elsif Text (J) = '''
                 and then (J = Text'First
                           or else not (Text (J - 1) in 'a' .. 'z' | 'A' .. 'Z'
                                        | '0' .. '9' | '_'))
               then
                  declare
                     E : Natural := J + 1;
                     Target : Natural := 0;
                  begin
                     if E <= Text'Last and then Text (E) = '(' then
                        --  '(expr): 검사가 접은 값을 십진수로 (§6.12)
                        declare
                           Depth : Natural := 0;
                           Vs    : constant String :=
                             To_String (Get (Rec.C).Text);
                           C     : Natural := Vs'First;
                        begin
                           loop
                              exit when E > Text'Last;
                              if Text (E) = '(' then
                                 Depth := Depth + 1;
                              elsif Text (E) = ')' then
                                 Depth := Depth - 1;
                                 exit when Depth = 0;
                              end if;
                              E := E + 1;
                           end loop;
                           Inline_N := Inline_N + 1;
                           for K in 1 .. Inline_N - 1 loop
                              while Vs (C) /= ',' loop
                                 C := C + 1;
                              end loop;
                              C := C + 1;
                           end loop;
                           while Vs (C) /= ',' loop
                              Append (Out_T, Vs (C));
                              C := C + 1;
                           end loop;
                           J := E + 1;
                           goto Next_Char;
                        end;
                     elsif E <= Text'Last and then Text (E) = '?' then
                        --  텍스트에서 앞선 피연산자가 쓰지 않은 가장 낮은
                        --  색인 (§6.12)
                        Seq := 0;
                        while Text_Taken (Seq) loop
                           Seq := Seq + 1;
                        end loop;
                        Text_Taken (Seq) := True;
                        Target := Positional (Seq);
                        E := E + 1;
                     else
                        while E <= Text'Last
                          and then Text (E) in 'a' .. 'z' | 'A' .. 'Z'
                                             | '0' .. '9' | '_'
                        loop
                           E := E + 1;
                        end loop;
                        declare
                           Op : constant String := Text (J .. E - 1);
                        begin
                           if Op (Op'First + 1) in '0' .. '9' then
                              Text_Taken
                                (Natural'Value (Op (Op'First + 1 .. Op'Last)))
                                := True;
                              Target := Positional
                                (Natural'Value (Op (Op'First + 1 .. Op'Last)));
                           else
                              for I in 1 .. Count loop
                                 if To_String (Get (Item (Rec.List, I)).Text)
                                    = Op
                                 then
                                    Target := I;
                                 end if;
                              end loop;
                           end if;
                        end;
                     end if;
                     if Target = 0 then
                        raise Program_Error;
                     end if;
                     Append (Out_T, Regs (Target));
                     J := E;
                  end;
               else
                  Append (Out_T, Text (J));
                  J := J + 1;
               end if;
               <<Next_Char>>
            end loop;
         end;
         --  in 값을 먼저 프레임에 (제약 절의 차례로, 6.12)
         for I in 1 .. Count loop
            declare
               IR : constant Node := Get (Item (Rec.List, I));
            begin
               if IR.A /= No_Node then
                  Value (IR.A, 0);
                  M.Store_Frame (0, Instruct_Slots (Item (Rec.List, I)),
                                 Word);
               end if;
            end;
         end loop;
         for C in 1 .. NC loop
            M.Push_Named (To_String (Clobbers (C)));
         end loop;
         for I in 1 .. Count loop
            declare
               IR : constant Node := Get (Item (Rec.List, I));
            begin
               if IR.A /= No_Node then
                  M.Load_Frame_Named
                    (To_String (Regs (I)), Instruct_Slots (Item (Rec.List, I)),
                     Word);
               end if;
            end;
         end loop;
         declare
            Words : Host_Asm.Word_Vectors.Vector;
            Ok    : Boolean;
            Why   : Unbounded_String;
         begin
            Host_Asm.Assemble (To_String (Out_T), Words, Ok, Why);
            if not Ok and then Index (Why, "refers to symbols") > 0 then
               Unimplemented (N, To_String (Why) & " (§6.12)");
            elsif not Ok then
               --  명령 텍스트는 그 환경의 문법을 따라야 한다 (§6.12)
               Diagnostics.Error
                 (Get (N).Pos, "the instruction text does not follow the"
                  & " syntax of the environment: " & To_String (Why));
               raise Stop;
            end if;
            for W of Words loop
               M.Raw_Word (W);
            end loop;
         end;
         for I in 1 .. Count loop
            declare
               IR : constant Node := Get (Item (Rec.List, I));
            begin
               if IR.B /= No_Node then
                  M.Store_Frame_Named
                    (To_String (Regs (I)), Slot_Of (IR.B),
                     Shape (IR.B, Type_Of (IR.B)));
               end if;
            end;
         end loop;
         for C in reverse 1 .. NC loop
            M.Pop_Named (To_String (Clobbers (C)));
         end loop;
      end Gen_Instruct;

      function Simple_Place (E : Node_Id) return Boolean is
        (case Kind (E) is
            when N_Name  => True,
            when N_Field => Simple_Place (Get (E).A),
            when N_Unary => Get (E).Op = P_Star
                            and then Kind (Get (E).A) = N_Name,
            when others  => False);

      procedure Assign (N : Node_Id) is
         Rec   : constant Node := Get (N);
         Place : constant Node := Get (Rec.A);
         T     : constant Type_Id := Type_Of (Rec.A);
      begin
         if Compound_Bins.Contains (N) then
            --  a op= b: 앞 피연산자를 두 번 읽으므로 부작용 없는 자리만
            if not Simple_Place (Rec.A) then
               Unimplemented (N, "'" & Spelling (Rec.Op) & "' through this"
                              & " place on integers wider than 64 bits");
            end if;
            Value (Node_Id (Compound_Bins.Element (N)), 0);
            Address (Rec.A, 1);
            M.Copy_Memory (1, 0, KSA.Size (T));
            return;
         elsif Is_Wide (T) and then Rec.Op /= P_Eq then
            --  넓은 정수의 복합 대입: 따로 둔 자리에 계산해 옮긴다
            declare
               Op : constant Token_Kind := Base_Op (Rec.Op);
               Sg : constant Boolean := Types.Get (T).Signed;
            begin
               if Op not in P_Plus | P_Minus | P_Star | P_Slash | P_Percent
                            | P_Amp | P_Pipe | P_Caret
               then
                  Unimplemented (N, "'" & Spelling (Rec.Op) & "' on"
                                 & " integers wider than 64 bits (§5.3.2)");
               end if;
               Check_Temp (N, 4);
               Address (Rec.A, 0);
               M.Move (1, 0);
               Value (Rec.B, 2);
               case Op is
                  when P_Slash =>
                     Wide_Call ((if Sg then W_Div_S else W_Div_U), T, 1,
                                Node_Temps (N), Wide_Scratch (N));
                  when P_Percent =>
                     Wide_Call ((if Sg then W_Div_S else W_Div_U), T, 1,
                                Wide_Scratch (N), Node_Temps (N));
                  when others =>
                     Wide_Call ((case Op is
                                   when P_Plus  => W_Add,
                                   when P_Minus => W_Sub,
                                   when P_Star  => W_Mul,
                                   when P_Amp   => W_And,
                                   when P_Pipe  => W_Or,
                                   when others  => W_Xor), T, 1,
                                Node_Temps (N));
               end case;
               Frame_Addr (1, Node_Temps (N));
               M.Copy_Memory (0, 1, KSA.Size (T));
            end;
            return;
         end if;
         if Place.Kind = N_Unary and then Place.Op = P_Star
           and then Kind (Type_Of (Place.A)) = Ty_Ref
           and then Types.Get (Type_Of (Place.A)).Mods.Atomic
           and then Is_Aggregate (T)
         then
            Unimplemented (N, "atomic accesses to composite values (§8.4)");
         end if;
         if Needs_Destroy (T) then
            --  저장은 있던 값을 먼저 소멸한다. 비관리 참조를 거친 저장은
            --  아무것도 소멸하지 않는다 (§8.7).
            if Kind (Rec.B) = N_Unwritten or else Rec.Op /= P_Eq then
               Unimplemented (N, "this assignment to an object whose type has"
                              & " a destructor (§8.8)");
            end if;
            Check_Temp (N, 3);
            Address (Rec.A, 0);
            Consume (Rec.B);
            Value (Rec.B, 1);
            Release (Rec.B, 2);
            if Owns_Flag (Rec.A) then
               Destroy_If_Live (Place.Sym, 2);
            elsif not Through_Unmanaged (Rec.A) then
               Destroy_Object (T, 0, 2);
            end if;
            if Is_Aggregate (T) then
               Copy_Of (0, 1, T);
            else
               M.Store_Field (1, 0, 0, Shape (Rec.A, T));
            end if;
            if Owns_Flag (Rec.A) then
               Set_Flag (Place.Sym, True, 2);
            end if;
            return;
         end if;
         if Kind (Rec.B) = N_Unwritten then
            --  객체는 정하되 쓰지 않는다 (§6.2.7)
            if (Place.Kind /= N_Name or else Is_Static (Rec.A))
              and then Class_Of (T) /= Nothing
            then
               Address (Rec.A, 0);
            end if;
         elsif Kind (T) = Ty_Slice and then Rec.Op /= P_Eq then
            --  비관리 slice 참조의 .ptr을 옮긴다 (§8.5)
            Check_Temp (N, 4);
            Address (Rec.A, 0);
            M.Load_Field (1, 0, 0, Word);
            Value (Rec.B, 2);
            Binary_Op (Rec.Op, Types.Ref (Types.Get (T).Target,
                                          Types.Unmanaged), 1, N);
            M.Store_Field (1, 0, 0, Word);
         elsif Is_Aggregate (T) then
            --  객체를 정하고, 오른쪽을 평가하고, 복사한다 (§6.8.1)
            Address (Rec.A, 0);
            Value (Rec.B, 1);
            Copy_Of (0, 1, T);
         elsif Class_Of (T) = Nothing then
            Effect (Rec.B);
         elsif Place.Kind = N_Name and then not Is_Static (Rec.A) then
            declare
               S : constant Scalar := Shape (Rec.A, T);
            begin
               if Rec.Op = P_Eq then
                  Value (Rec.B, 0);
               else
                  M.Load_Frame (0, Slot_Of (Rec.A), S);
                  Value (Rec.B, 1);
                  Binary_Op (Rec.Op, T, 0, N);
               end if;
               M.Store_Frame (0, Slot_Of (Rec.A), S);
            end;
         else
            declare
               S : constant Scalar := Shape (Rec.A, T);
            begin
               Address (Rec.A, 0);
               if Rec.Op = P_Eq then
                  Value (Rec.B, 1);
               else
                  M.Load_Field (1, 0, 0, S);
                  Check_Temp (N, 2);
                  Value (Rec.B, 2);
                  Binary_Op (Rec.Op, T, 1, N);
               end if;
               M.Store_Field (1, 0, 0, S);
            end;
         end if;
      end Assign;

      procedure Effect (N : Node_Id) is
         Rec : constant Node := Get (N);
      begin
         if Rec.Flags (F_Target) and then Rec.Kind in N_If | N_Match
           and then N /= Raw_Target
         then
            declare
               Done  : constant Label := M.New_Label;
               Slot  : constant Natural :=
                 (if Value_Slots.Contains (N) then Value_Slots (N) else 0);
               Saved : constant Node_Id := Raw_Target;
            begin
               Loops.Append
                 (Loop_Labels'(N, Done, Done, Natural (Live.Length), Slot,
                               M.Stack_Depth));
               Raw_Target := N;
               Effect (N);
               Raw_Target := Saved;
               Loops.Delete_Last;
               M.Place (Done);
            end;
            return;
         end if;
         if Rec.Kind in N_Call | N_Construct | N_Anon | N_Name
           and then Needs_Destroy (Type_Of (N))
         then
            --  버리는 값: 그 임시 객체를 곧 소멸한다 (§2.2.6)
            if Rec.Kind = N_Name then
               if not Owns_Flag (N) then
                  Unimplemented (N, "transfers of values whose types have"
                                 & " destructors from this object (§8.8)");
               end if;
               Destroy_If_Live (Rec.Sym, 0);
            else
               Consumed.Include (N);
               Value (N, 0);
               if not Is_Aggregate (Type_Of (N)) then
                  M.Store_Frame (0, Drop_Temps (N), Shape (N, Type_Of (N)));
                  Frame_Addr (0, Drop_Temps (N));
               end if;
               Destroy_Object (Type_Of (N), 0, 0);
            end if;
            return;
         end if;
         case Rec.Kind is
            when N_Assign =>
               Assign (N);

            when N_Call =>
               Invoke (N, 0, Want_Result => False);

            when N_Block =>
               declare
                  Mark : constant Natural := Natural (Live.Length);
                  Done : constant Label := M.New_Label;
               begin
                  if Rec.Flags (F_Target) then
                     Loops.Append
                       (Loop_Labels'(N, Done, Done, Mark,
                         (if Value_Slots.Contains (N) then Value_Slots (N)
                          else 0), M.Stack_Depth));
                  end if;
                  for I in 1 .. Rec.List.Count loop
                     declare
                        Item_N : constant Node_Id := Item (Rec.List, I);
                        T      : constant Type_Id := Type_Of (Item_N);
                        B      : constant Node_Id :=
                          (if Kind (Item_N) = N_Let then Get (Item_N).B
                           else No_Node);
                     begin
                        if Kind (Item_N) /= N_Let then
                           Effect (Item_N);
                        elsif Get (Item_N).P /= No_Node then
                           Gen_Let_Pattern (Item_N);
                        elsif B = No_Node or else Kind (B) = N_Unwritten then
                           --  지연 초기화, 또는 쓰지 않는 unwritten
                           null;
                        elsif Is_Aggregate (T) then
                           Consume (B);
                           Value (B, 0);
                           Frame_Addr (1, Slot_Of (Item_N));
                           Copy_Of (1, 0, T);
                           Release (B, 0);
                        elsif Class_Of (T) = Scalar_Class then
                           Consume (B);
                           Value (B, 0);
                           M.Store_Frame
                             (0, Slot_Of (Item_N), Shape (Item_N, T));
                           Release (B, 0);
                        else
                           Effect (B);
                        end if;
                        if Kind (Item_N) = N_Let
                          and then Flag_Slots.Contains (Get (Item_N).Sym)
                        then
                           --  초기식(unwritten 포함)이 있으면 초기화됐다
                           Set_Flag (Get (Item_N).Sym, B /= No_Node, 0);
                           Live.Append (Get (Item_N).Sym);
                        end if;
                     end;
                  end loop;
                  --  범위를 떠난다: 선언의 역순으로 (§2.2.6)
                  Destroy_Down_To (Mark, 0);
                  Live.Set_Length (Ada.Containers.Count_Type (Mark));
                  if Rec.Flags (F_Target) then
                     Loops.Delete_Last;
                     M.Place (Done);
                  end if;
               end;

            when N_Airside =>
               Effect (Rec.A);

            when N_Match =>
               Gen_Match (N, 0, Want => False);

            when N_If =>
               if Pattern_If (N) then
                  Gen_If_Pattern (N, 0, Want => False);
                  return;
               end if;
               declare
                  Else_L : constant Label := M.New_Label;
                  Done_L : constant Label := M.New_Label;
               begin
                  Branch (Rec.A, Else_L, When_Pass => False);
                  Effect (Rec.B);
                  if Rec.C /= No_Node then
                     M.Jump (Done_L);
                     M.Place (Else_L);
                     Effect (Rec.C);
                     M.Place (Done_L);
                  else
                     M.Place (Else_L);
                  end if;
               end;

            when N_While | N_Loop =>
               declare
                  Head   : constant Label := M.New_Label;
                  Has_C  : constant Boolean :=
                    Rec.Kind = N_While and then Rec.List.Count > 0;
                  L      : constant Loop_Labels :=
                    (N, (if Has_C then M.New_Label else Head), M.New_Label,
                     Natural (Live.Length),
                     (if Value_Slots.Contains (N) then Value_Slots (N)
                      else 0), M.Stack_Depth);
                  Else_L : constant Label :=
                    (if Rec.Kind = N_While and then Rec.C /= No_Node
                     then M.New_Label else L.Exit_L);
               begin
                  Loops.Append (L);
                  M.Place (Head);
                  if Rec.Kind = N_While
                    and then (Rec.P /= No_Node or else Rec.D /= No_Node)
                  then
                     declare
                        ST   : constant Type_Id := Type_Of (Rec.A);
                        Slot : constant Natural := Scrut_Slots (N);
                     begin
                        Save_Scrutinee (Rec.A, Slot, 0);
                        Load_Scrutinee (ST, Slot, 0, N);
                        if Rec.Flags (F_Let) then
                           Match_Pattern (Rec.P, ST, 0, Is_Aggregate (ST),
                                          Else_L);
                        else
                           Test_Variant (ST, Side_Variant (ST, True), 0,
                                         Is_Aggregate (ST), Else_L, N);
                           Bind_Payload (Rec.P, ST, True, Slot, 0);
                        end if;
                     end;
                     Effect (Rec.B);
                  elsif Rec.Kind = N_While then
                     Branch (Rec.A, Else_L, When_Pass => False);
                     Effect (Rec.B);
                  else
                     Effect (Rec.A);
                  end if;
                  if Has_C then
                     --  continuation: 그 안의 continue는 조건식으로 간다
                     M.Place (L.Continue_L);
                     declare
                        E : Loop_Labels := Loops.Last_Element;
                     begin
                        E.Continue_L := Head;
                        Loops.Replace_Element (Loops.Last_Index, E);
                     end;
                     Effect (Item (Rec.List, 1));
                  end if;
                  M.Jump (Head);
                  Loops.Delete_Last;
                  if Else_L /= L.Exit_L then
                     --  else 갈래 (§7.5.1)
                     M.Place (Else_L);
                     if Rec.D /= No_Node then
                        declare
                           ST   : constant Type_Id := Type_Of (Rec.A);
                           Slot : constant Natural := Scrut_Slots (N);
                        begin
                           if Rec.Flags (F_Let) then
                              Load_Scrutinee (ST, Slot, 0, N);
                              Bind_Portion (Get (Rec.D).Sym, ST, 0,
                                            Is_Aggregate (ST), Rec.D);
                           else
                              Bind_Payload (Rec.D, ST, False, Slot, 0);
                           end if;
                        end;
                     end if;
                     if L.Slot /= 0 then
                        Consume (Rec.C);
                        Value (Rec.C, 0);
                        Release (Rec.C, 1);
                        Store_Result (Type_Of (N), 0, L.Slot);
                     else
                        Effect (Rec.C);
                     end if;
                  end if;
                  M.Place (L.Exit_L);
               end;

            when N_Break | N_Express =>
               declare
                  L : constant Loop_Labels := Find_Loop (Node_Id (Rec.Sym));
               begin
                  if Rec.A /= No_Node then
                     --  공급하는 값 (§7.7, §7.8)
                     if L.Slot /= 0 then
                        Consume (Rec.A);
                        Value (Rec.A, 0);
                        Release (Rec.A, 1);
                        Store_Result (Type_Of (L.Node), 0, L.Slot);
                     else
                        Effect (Rec.A);
                     end if;
                  end if;
                  Destroy_Down_To (L.Depth, 0);
                  --  식 가운데서 밀어 둔 셀은 버린다
                  M.Drop_Stack (M.Stack_Depth - L.Sp);
                  M.Jump (L.Exit_L);
               end;
            when N_Continue =>
               Destroy_Down_To (Find_Loop (Node_Id (Rec.Sym)).Depth, 0);
               M.Drop_Stack (M.Stack_Depth - Find_Loop (Node_Id (Rec.Sym)).Sp);
               M.Jump (Find_Loop (Node_Id (Rec.Sym)).Continue_L);

            when N_Return =>
               if Lowered_Body_Mode then
                  --  zone 1이 가리키는 자리에 쓴다 (§4.10.2)
                  if Rec.A /= No_Node then
                     declare
                        T : constant Type_Id := Type_Of (Rec.A);
                     begin
                        Consume (Rec.A);
                        case Class_Of (T) is
                           when Aggregate_Class =>
                              Value (Rec.A, 0);
                              Release (Rec.A, 1);
                              M.Load_Frame (1, Out_Slot, Word);
                              Copy_Of (1, 0, T);
                           when Scalar_Class =>
                              Value (Rec.A, 0);
                              Release (Rec.A, 1);
                              M.Load_Frame (1, Out_Slot, Word);
                              M.Store_Field (0, 1, 0, Shape (Rec.A, T));
                           when Nothing =>
                              Effect (Rec.A);
                        end case;
                     end;
                  end if;
                  Destroy_Down_To (0, 0);
                  Destroy_Params (0);
                  M.Jump_To_Return;
                  return;
               end if;
               declare
                  Drops : constant Boolean :=
                    not Live.Is_Empty or else not Params_Live.Is_Empty;
               begin
                  if Rec.A /= No_Node then
                     declare
                        T        : constant Type_Id := Type_Of (Rec.A);
                        Regs     : Natural;
                        Indirect : Boolean;
                     begin
                        Convention.Return_Location
                          (KSA.Size (T), Is_Aggregate (T), Regs, Indirect);
                        if Hfa_Count (T) > 0 then
                           Indirect := False;
                        end if;
                        Consume (Rec.A);
                        if Is_Aggregate (T) then
                           Value (Rec.A, 0);
                           Release (Rec.A, 1);
                           if Indirect then
                              M.Load_Frame (1, Result_Slot, Word);
                              Copy_Of (1, 0, T);
                           elsif Drops then
                              --  소멸하는 동안 둘 곳으로 (§2.2.6)
                              Frame_Addr (1, Ret_Slot);
                              Copy_Of (1, 0, T);
                           end if;
                        elsif Class_Of (T) = Scalar_Class then
                           Value (Rec.A, 0);
                           Release (Rec.A, 1);
                           if Drops then
                              M.Store_Frame (0, Ret_Slot, Word);
                           end if;
                        else
                           Effect (Rec.A);
                        end if;
                        Destroy_Down_To (0, 0);
                        Destroy_Params (0);
                        if Hfa_Count (T) > 0 then
                           if Drops then
                              Frame_Addr (0, Ret_Slot);
                           end if;
                           for K in 0 .. Hfa_Count (T) - 1 loop
                              M.Load_Field
                                (1, 0, K * KSA.Size (Hfa_Elem (T)),
                                 Shape (Rec.A, Hfa_Elem (T)));
                              M.Move_To_Fp_Argument
                                (K, 1, Reg_Bits (Hfa_Elem (T)));
                           end loop;
                        elsif Is_Aggregate (T) and then not Indirect then
                           if Drops then
                              Frame_Addr (0, Ret_Slot);
                           end if;
                           for K in 0 .. Regs - 1 loop
                              M.Load_Bytes
                                (1, 0, 8 * K,
                                 Natural'Min (8, KSA.Size (T) - 8 * K));
                              M.Move_To_Argument (K, 1);
                           end loop;
                        elsif Class_Of (T) = Scalar_Class then
                           if Drops then
                              M.Load_Frame (0, Ret_Slot, Word);
                           end if;
                           if Is_Float (T) and then not Is_Aggregate (T)
                             and then Convention.Hard_Float
                           then
                              M.Move_To_Fp_Argument (0, 0, Reg_Bits (T));
                           else
                              M.Move_To_Result (0);
                           end if;
                        end if;
                     end;
                  else
                     Destroy_Down_To (0, 0);
                     Destroy_Params (0);
                  end if;
               end;
               M.Jump_To_Return;

            when N_Int_Lit | N_Char_Lit | N_String_Lit | N_Name =>
               null;

            when N_Const_Block =>
               null;   --  번역 시점에 평가했다
            when N_Instruct =>
               Gen_Instruct (N);
            when N_Fence =>
               --  번역 순서 펜스는 이 구현이 τ 연산을 옮기지 않으므로 할
               --  일이 없다 (§8.4.2)
               if Rec.Op = K_Guard then
                  M.Fence ((Relay_Loads  => Rec.Sym / 1 mod 2 = 1,
                            Relay_Stores => Rec.Sym / 2 mod 2 = 1,
                            Hold_Loads   => Rec.Sym / 4 mod 2 = 1,
                            Hold_Stores  => Rec.Sym / 8 mod 2 = 1));
               end if;
            when N_Cas =>
               Value (N, 0);
            when N_Eval_Cond =>
               if Helper and then Rec.Op = K_Xlat then
                  Effect (Rec.B);
               elsif Rec.C /= No_Node then
                  Effect (Rec.C);
               end if;
            when N_Array_Con =>
               for I in 1 .. Rec.List.Count loop
                  Effect (Item (Rec.List, I));
               end loop;
            when N_Repeat =>
               Effect (Rec.A);

            when N_Construct =>
               if Class_Of (Type_Of (N)) = Nothing then
                  for I in 1 .. Rec.List.Count loop
                     declare
                        It : constant Node_Id := Item (Rec.List, I);
                     begin
                        Effect (if Kind (It) = N_Field_Init then Get (It).A
                                else It);
                     end;
                  end loop;
               else
                  Value (N, 0);
               end if;

            when others =>
               Value (N, 0);
         end case;
      end Effect;

      procedure Function_Body (N : Node_Id; Label : String := "") is
         Rec      : constant Node := Get (N);
         Sym      : Symbol := Symbols.Get (Symbol_Id (Rec.Sym));
         Count    : constant Natural := Rec.List.Count;
         Args     : Calling.Arg_Array (1 .. Count);
         Locs     : Calling.Location_Array (1 .. Count);
         Stack    : Natural;
         Regs     : Natural;
         Indirect : Boolean;
         Ret      : Type_Id;
      begin
         if Label = "" and then Length (Sym.Link_Name) = 0 then
            --  외부 이름이 없는 정의의 이름은 구현 정의 (§4.2.2)
            Sym.Link_Name := To_Unbounded_String
              ("kf_" & Idents.Image (Rec.Name));
            Symbols.Table.Replace_Element (Positive (Rec.Sym), Sym);
         end if;

         Ret := Sub (Types.Get (Type_Id (Sym.Ty)).Ret);
         Convention.Return_Location
           (KSA.Size (Ret), Is_Aggregate (Ret), Regs, Indirect);
         if Hfa_Count (Ret) > 0 then
            Indirect := False;   --  v0부터 (AAPCS64)
         end if;

         Frame_Top := 0;
         Node_Temps.Clear;
         Arg_Copies.Clear;
         Open_Slots.Clear;
         Lowered_Slots.Clear;
         Lowered_Args.Clear;
         Wide_Scratch.Clear;
         Instruct_Slots.Clear;
         Scrut_Slots.Clear;
         Dyn_Temps.Clear;
         Dyn_Slots.Clear;
         Flag_Slots.Clear;
         Live.Clear;
         Params_Live.Clear;
         Consumed.Clear;
         Drop_Temps.Clear;
         Scrut_Syms.Clear;
         Compound_Bins.Clear;
         Value_Slots.Clear;
         Spill_Slots.Clear;
         Callee_Slots.Clear;
         for I in 1 .. Count loop
            declare
               P : constant Node_Id := Item (Rec.List, I);
               T : constant Type_Id := Type_Of (P);
            begin
               Bind_Slot (Get (P).Sym, T);
               if Needs_Destroy (T) then
                  Flag_Slots.Include (Get (P).Sym, Allocate_Slot (8, 8));
                  Params_Live.Append (Get (P).Sym);
               end if;
               Args (I) := (Size      => KSA.Size (T),
                            Variadic  => False,
                            Aggregate => Is_Aggregate (T),
                            Float     => Is_Float (T)
                                         and then not Is_Aggregate (T)
                                         and then Convention.Hard_Float,
                            Hfa       => 0, Align16 => False);
               if Class_Of (T) = Scalar_Class then
                  Args (I).Size := Shape (P, T).Size;
               end if;
            end;
         end loop;
         if Indirect then
            Result_Slot := Allocate_Slot (8, 8);
         end if;
         if Rec.D /= No_Node then
            Bind_Slot (Get (Rec.D).Sym, Type_Of (Rec.D));
         end if;
         Allocate_Frame (Rec.B);
         if not Flag_Slots.Is_Empty then
            Ret_Slot := Allocate_Slot (16, 8);
         end if;
         for I in 1 .. Count loop
            Args (I).Hfa := Hfa_Count (Type_Of (Item (Rec.List, I)));
            Args (I).Align16 :=
              Is_Aggregate (Type_Of (Item (Rec.List, I)))
              and then KSA.Align (Type_Of (Item (Rec.List, I))) >= 16;
         end loop;
         Convention.Lay_Out (Args, Locs, Stack);

         M.Begin_Function
           ((if Label /= "" then Asm_Symbol (Label)
             else Link_Symbol (Symbol_Id (Rec.Sym))),
            Global     => Label = ""
                          and then (Rec.Flags (F_Extern)
                                    or else Rec.Flags (F_Pub)
                                    or else Rec.Flags (F_Symbol)),
            Frame_Size => KSA.Round_Up (Frame_Top, 16));
         if Indirect then
            M.Store_Incoming (8, Result_Slot, Word);
         end if;

         for I in 1 .. Count loop
            declare
               P    : constant Node_Id := Item (Rec.List, I);
               T    : constant Type_Id := Type_Of (P);
               L    : constant Calling.Location := Locs (I);
               Slot : constant Natural := Slot_Of (P);
            begin
               if Is_Aggregate (T) and then L.Fp then
                  --  HFA: 원소 K는 부동소수점 레지스터 Index + K에서
                  declare
                     E : constant Type_Id := Hfa_Elem (T);
                  begin
                     for K in 0 .. L.Count - 1 loop
                        M.Move_From_Fp_Argument (0, L.Index + K,
                                                 Reg_Bits (E));
                        M.Store_Frame (0, Slot - K * KSA.Size (E),
                                       Shape (P, E));
                     end loop;
                  end;
               elsif Is_Aggregate (T) and then not L.By_Reference then
                  case L.Kind is
                     when Calling.In_Register =>
                        --  워드 K는 객체의 8K번째 셀부터
                        for K in 0 .. L.Count - 1 loop
                           M.Store_Incoming (L.Index + K, Slot - 8 * K, Word);
                        end loop;
                     when Calling.On_Stack =>
                        M.Incoming_Address (0, L.Offset);
                        Frame_Addr (1, Slot);
                        Copy_Of (1, 0, T);
                  end case;
               elsif Is_Aggregate (T) then
                  --  복사본의 주소가 왔다
                  case L.Kind is
                     when Calling.In_Register =>
                        M.Move_From_Argument (0, L.Index);
                     when Calling.On_Stack =>
                        M.Load_Incoming (0, L.Offset, Word);
                  end case;
                  Frame_Addr (1, Slot);
                  Copy_Of (1, 0, T);
               elsif Class_Of (T) = Scalar_Class then
                  case L.Kind is
                     when Calling.In_Register =>
                        if L.Fp then
                           M.Move_From_Fp_Argument (0, L.Index, Reg_Bits (T));
                           M.Store_Frame (0, Slot, Shape (P, T));
                        else
                           M.Store_Incoming (L.Index, Slot, Shape (P, T));
                        end if;
                     when Calling.On_Stack =>
                        M.Load_Incoming (0, L.Offset, Shape (P, T));
                        M.Store_Frame (0, Slot, Shape (P, T));
                  end case;
               end if;
            end;
         end loop;
         if Rec.D /= No_Node then
            --  가변 상태 객체: 첫 가변 인자의 주소. Apple arm64에서 가변
            --  인자는 고정 인자 뒤의 스택에 8셀씩 놓인다.
            declare
               Start : Natural := 0;
            begin
               for I in 1 .. Count loop
                  if Calling."=" (Locs (I).Kind, Calling.On_Stack) then
                     Start := Natural'Max
                       (Start, Locs (I).Offset
                          + KSA.Round_Up (Natural'Max (Args (I).Size, 1), 8));
                  end if;
               end loop;
               M.Incoming_Address (0, KSA.Round_Up (Start, 8));
               M.Store_Frame (0, Slot_Of (Rec.D), Word);
            end;
         end if;
         for S of Params_Live loop
            Set_Flag (S, True, 0);
         end loop;
         Effect (Rec.B);
         --  본문을 떠난다: 매개변수를 위치의 역순으로 (§2.2.6)
         Destroy_Params (0);
         M.End_Function;
      end Function_Body;

      --  진입 때: 열린 복합 타입을 KSA 규칙대로 실행 중에 배치한다 (§5.2)
      --  Temp 0 .. 4를 쓴다
      procedure Compute_Layouts (At_N : Node_Id) is
         Off : constant Temp := 0;
         Al  : constant Temp := 1;
         Sz  : constant Temp := 2;
         Fa  : constant Temp := 3;
         X   : constant Temp := 4;

         --  Off를 Fa의 배수로 올린다
         procedure Round (V, A : Temp) is
         begin
            M.Load_Immediate (X, 1);
            M.Arith (Sub, X, A, X, Word);
            M.Arith (Add, V, V, X, Word);
            M.Unary (Bit_Not, X, X);
            M.Arith (Bit_And, V, V, X, Word);
         end Round;
      begin
         for T of Layout_Order loop
            declare
               Base : constant Natural := Layout_Slots (T);
            begin
               if Kind (T) = Ty_Array then
                  declare
                     E : constant Type_Id := Types.Get (T).Target;
                     L : constant Type_Id := Types.Get (T).Length_Param;
                  begin
                     Size_Into (E, Sz, At_N);
                     if L /= No_Type then
                        M.Load_Frame (X, Env_Dep (L), Word);
                     else
                        M.Load_Immediate
                          (X, Interfaces.Unsigned_64 (Types.Get (T).Length));
                     end if;
                     M.Arith (Mul, Sz, Sz, X, Word);
                     M.Store_Frame (Sz, Base, Word);
                     Align_Into (E, Fa, At_N);
                     M.Store_Frame (Fa, Base - 8, Word);
                  end;
               else
                  M.Load_Immediate (Off, 0);
                  M.Load_Immediate (Al, 1);
                  declare
                     Fs : constant Types.Type_Vectors.Vector :=
                       Layout_Fields (T);
                  begin
                     for I in 1 .. Natural (Fs.Length) loop
                        declare
                           Keep : constant Label := M.New_Label;
                        begin
                           Size_Into (Fs (I), Sz, At_N);
                           Align_Into (Fs (I), Fa, At_N);
                           Round (Off, Fa);
                           M.Store_Frame (Off, Base - 8 * (1 + I), Word);
                           M.Arith (Add, Off, Off, Sz, Word);
                           M.Compare_And_Branch (Fa, Al, Ls, Keep);
                           M.Move (Al, Fa);
                           M.Place (Keep);
                        end;
                     end loop;
                  end;
                  Round (Off, Al);
                  M.Store_Frame (Off, Base, Word);
                  M.Store_Frame (Al, Base - 8, Word);
               end if;
            end;
         end loop;
      end Compute_Layouts;

      --  다형 모드가 아직 모르는 구성이 열린 값을 다루면 멈춘다
      procedure Poly_Guard (N : Node_Id) is
         procedure Stop_At (X : Node_Id; What : String) is
         begin
            Unimplemented (X, What & " in a lowered body (§4.10.2)");
         end Stop_At;
      begin
         if N = No_Node then
            return;
         end if;
         declare
            R : constant Node := Get (N);
            T : constant Type_Id :=
              (if R.Kind in Type_Node then No_Type else Type_Of (N));
            Open : constant Boolean :=
              T /= No_Type and then Types.Is_Open (T)
              and then Kind (T) not in Ty_Ref | Ty_Slice | Ty_Fn;
         begin
            if R.Kind in Type_Node then
               return;
            end if;
            case R.Kind is
               when N_Int_Lit | N_Float_Lit | N_Char_Lit =>
                  if Open and then not Small_Open_Literal (N) then
                     Stop_At (N, "literals of " & Types.Image (T)
                              & " other than 0 .. 127");
                  end if;
               when N_Cast =>
                  if R.Flags (F_Reinterpret)
                    and then (Open or else Types.Is_Open (Type_Of (R.A)))
                  then
                     Stop_At (N, "reinterpretations of open types");
                  end if;
               when N_Unary =>
                  if Open and then R.Op not in P_Star then
                     Stop_At (N, "this unary operation on "
                              & Types.Image (T));
                  end if;
               when N_Assign =>
                  if Types.Is_Open (Type_Of (R.A))
                    and then (R.Op /= P_Eq
                              or else Kind (Type_Of (R.A)) /= Ty_Param)
                  then
                     Stop_At (N, "this assignment to an object of an open"
                              & " type");
                  end if;
               when N_Intrinsic =>
                  declare
                     Q : constant Type_Id := Raw_Type (R.A);
                  begin
                     if Dynamic_Size (Q) and then Kind (Q) /= Ty_Param then
                        if Is_Variant (Q) then
                           Stop_At (N, "layout queries of open variant"
                                    & " types");
                        end if;
                        Need_Layout (Q, N);
                     end if;
                  end;
               when N_Field | N_Construct | N_Anon | N_Array_Con =>
                  --  struct·익명 struct·배열: 실행 중 배치로 (§5.2)
                  if Open then
                     Need_Layout (T, N);
                  end if;
                  if R.Kind = N_Field and then Types.Is_Open (Type_Of (R.A))
                  then
                     declare
                        B : constant Type_Id :=
                          (if Kind (Type_Of (R.A)) = Ty_Ref
                           then Types.Get (Type_Of (R.A)).Target
                           else Type_Of (R.A));
                     begin
                        if Kind (B) = Ty_Array and then Dynamic_Size (B)
                          and then Idents.Image (R.Name) /= "len"
                        then
                           Stop_At (N, "projections of arrays of open types");
                        end if;
                        Need_Layout (B, N);
                     end;
                  end if;
                  if R.Kind = N_Construct and then Open
                    and then Kind (T) = Ty_Composite and then Is_Variant (T)
                  then
                     Stop_At (N, "constructions of variant types");
                  end if;
               when N_Repeat | N_Match | N_Cas | N_Extract | N_Propagate
                  | N_Wild_Construct =>
                  if Open or else (R.A /= No_Node
                                   and then R.Kind = N_Match
                                   and then Types.Is_Open (Type_Of (R.A))
                                   and then Kind (Type_Of (R.A))
                                              /= Ty_Param)
                  then
                     Stop_At (N, "this construct of open types");
                  end if;
               when N_Let =>
                  if R.P /= No_Node and then Open then
                     Stop_At (N, "patterns over open types");
                  end if;
               when N_If =>
                  if R.Flags (F_Let) or else R.P /= No_Node then
                     if Types.Is_Open (Type_Of (R.A)) then
                        Stop_At (N, "patterns over open types");
                     end if;
                  end if;
               when others =>
                  if Open and then Kind (T) /= Ty_Param
                    and then R.Kind not in N_Name | N_Call | N_Block | N_If
                                         | N_Airside | N_Binary
                  then
                     Stop_At (N, "values of " & Types.Image (T));
                  end if;
            end case;
            if Open then
               Need_Layout (T, N);
            end if;
            Poly_Guard (R.A);
            Poly_Guard (R.B);
            Poly_Guard (R.C);
            Poly_Guard (R.D);
            Poly_Guard (R.P);
            for I in 1 .. R.List.Count loop
               Poly_Guard (Item (R.List, I));
            end loop;
         end;
      end Poly_Guard;

      --  lowered 진입점 (§4.10.2): zone 1 결과 자리, zone 2 매개변수(열린
      --  타입이면 값을 둔 자리의 주소), zone 3 디스크립터와 의존 값. 본문은
      --  다형 모드로 한 번만 낸다.
      function Without (V, Drop : Types.Type_Vectors.Vector)
                        return Types.Type_Vectors.Vector is
         R : Types.Type_Vectors.Vector;
      begin
         for X of V loop
            if not Drop.Contains (X) then
               R.Append (X);
            end if;
         end loop;
         return R;
      end Without;

      --  Fixed_Params는 인자 Fixed_Args로 단형 대입하고 (protocol 디스크립터의
      --  칸: 대상 타입과 impl 매개변수), 나머지만 다형이다. Self_Level이면
      --  zone 3 맨 앞에 selftype 단계(type, protocol 디스크립터)가 온다.
      --  닫힌 타입 T의 고정 매개변수 P를 자리 L에서 받아 Slot에 둔다
      procedure Take_Fixed (P : Node_Id; T : Type_Id; L : Calling.Location;
                            Slot : Natural) is
      begin
         if Is_Aggregate (T) and then L.Fp then
            --  HFA: 원소 K는 부동소수점 레지스터 Index + K에서
            declare
               E : constant Type_Id := Hfa_Elem (T);
            begin
               for K in 0 .. L.Count - 1 loop
                  M.Move_From_Fp_Argument (0, L.Index + K, Reg_Bits (E));
                  M.Store_Frame (0, Slot - K * KSA.Size (E), Shape (P, E));
               end loop;
            end;
         elsif Is_Aggregate (T) and then not L.By_Reference then
            case L.Kind is
               when Calling.In_Register =>
                  --  워드 K는 객체의 8K번째 셀부터
                  for K in 0 .. L.Count - 1 loop
                     M.Store_Incoming (L.Index + K, Slot - 8 * K, Word);
                  end loop;
               when Calling.On_Stack =>
                  M.Incoming_Address (0, L.Offset);
                  Frame_Addr (1, Slot);
                  Copy_Of (1, 0, T);
            end case;
         elsif Is_Aggregate (T) then
            --  복사본의 주소가 왔다
            case L.Kind is
               when Calling.In_Register =>
                  M.Move_From_Argument (0, L.Index);
               when Calling.On_Stack =>
                  M.Load_Incoming (0, L.Offset, Word);
            end case;
            Frame_Addr (1, Slot);
            Copy_Of (1, 0, T);
         elsif Class_Of (T) = Scalar_Class then
            case L.Kind is
               when Calling.In_Register =>
                  if L.Fp then
                     M.Move_From_Fp_Argument (0, L.Index, Reg_Bits (T));
                     M.Store_Frame (0, Slot, Shape (P, T));
                  else
                     M.Store_Incoming (L.Index, Slot, Shape (P, T));
                  end if;
               when Calling.On_Stack =>
                  M.Load_Incoming (0, L.Offset, Shape (P, T));
                  M.Store_Frame (0, Slot, Shape (P, T));
            end case;
         end if;
      end Take_Fixed;

      procedure Lowered_Body (N : Node_Id; Label : String;
                              Fixed_Params, Fixed_Args :
                                Types.Type_Vectors.Vector :=
                                  Types.Type_Vectors.Empty_Vector;
                              Self_Level : Boolean := False;
                              Shape_Of   : Symbol_Id := No_Symbol;
                              Global     : Boolean := False;
                              Trail      : Natural := 0) is
         Rec   : constant Node := Get (N);
         Sym   : constant Symbol := Symbols.Get (Symbol_Id (Rec.Sym));
         FT    : constant Type_Rec := Types.Get (Type_Id (Sym.Ty));
         Gens  : constant Types.Type_Vectors.Vector :=
           Without (FT.Generics, Fixed_Params);
         Count : constant Natural := Rec.List.Count;
         Lead  : constant Natural := (if Self_Level then 2 else 0);
         Subs  : constant Check.Subject_Pair_Vectors.Vector :=
           Check.Subjects_Of (N);
         Z3    : constant Natural :=
           Lead + Zone3_Count (Gens) + 2 * Natural (Subs.Length) + Trail;
         Total : constant Natural := 1 + Count + Z3;
         Infos : Calling.Arg_Array (1 .. Total);
         Locs  : Calling.Location_Array (1 .. Total);
         Stack : Natural;
         Z3_Slots : Nat_Vectors.Vector;
         Param_Open : array (1 .. Count) of Boolean := [others => False];
         Shape_Params : constant Types.Type_Vectors.Vector :=
           (if Shape_Of = No_Symbol then Types.Type_Vectors.Empty_Vector
            else Types.Get (Type_Id (Symbols.Get (Shape_Of).Ty)).Params);
      begin
         Poly_Mode := True;
         Lowered_Body_Mode := True;
         Cur_Params := Fixed_Params;
         Cur_Args := Fixed_Args;
         Frame_Top := 0;
         Node_Temps.Clear;
         Arg_Copies.Clear;
         Open_Slots.Clear;
         Lowered_Slots.Clear;
         Lowered_Args.Clear;
         Wide_Scratch.Clear;
         Instruct_Slots.Clear;
         Env_Tyd.Clear;
         Env_Dep.Clear;
         Env_Bound.Clear;
         Env_Sub_Tyd.Clear;
         Env_Sub_Prd.Clear;
         Scrut_Slots.Clear;
         Dyn_Temps.Clear;
         Dyn_Slots.Clear;
         Flag_Slots.Clear;
         Live.Clear;
         Params_Live.Clear;
         Consumed.Clear;
         Drop_Temps.Clear;
         Scrut_Syms.Clear;
         Compound_Bins.Clear;
         Value_Slots.Clear;
         Spill_Slots.Clear;
         Callee_Slots.Clear;
         Layout_Slots.Clear;
         Layout_Order.Clear;
         --  zone 3의 자리 (본문보다 먼저: 열린 객체의 크기를 거기서 읽는다)
         for K in 1 .. Lead loop
            Z3_Slots.Append (Allocate_Slot (8, 8));   --  고정한 selftype
         end loop;
         for G of Gens loop
            if Types.Is_Dep (G) then
               Env_Dep.Include (G, Allocate_Slot (8, 8));
               Z3_Slots.Append (Env_Dep (G));
            else
               Env_Tyd.Include (G, Allocate_Slot (8, 8));
               Z3_Slots.Append (Env_Tyd (G));
               for K in Check.Bound_Elements (G)'Range loop
                  Env_Bound.Include (Bound_Key (G, K), Allocate_Slot (8, 8));
                  Z3_Slots.Append (Env_Bound (Bound_Key (G, K)));
               end loop;
            end if;
         end loop;
         for X of Subs loop
            --  3층: subject bound마다 주체의 tyd와 protocol 디스크립터
            Env_Sub_Tyd.Include (Sub (X.T), Allocate_Slot (8, 8));
            Z3_Slots.Append (Env_Sub_Tyd (Sub (X.T)));
            Env_Sub_Prd.Include (Sub_Key (Sub (X.T), X.P),
                                 Allocate_Slot (8, 8));
            Z3_Slots.Append (Env_Sub_Prd (Sub_Key (Sub (X.T), X.P)));
         end loop;
         for K in 1 .. Trail loop
            --  고정한 protocol 매개변수의 디스크립터 (4층, 쓰지 않는다)
            Z3_Slots.Append (Allocate_Slot (8, 8));
         end loop;
         Out_Slot := Allocate_Slot (8, 8);
         Poly_Guard (Rec.B);
         for I in 1 .. Count loop
            declare
               P : constant Node_Id := Item (Rec.List, I);
               T : constant Type_Id := Type_Of (P);
            begin
               Need_Layout (T, P);
               Bind_Slot (Get (P).Sym, T);
               --  zone 2의 꼴은 선언한 시그니처가 정한다 (§9.5.4)
               Param_Open (I) :=
                 (if Shape_Of /= No_Symbol
                  then Types.Is_Open (Shape_Params (I))
                  else Types.Is_Open (T));
               if Needs_Destroy (T) then
                  Flag_Slots.Include (Get (P).Sym, Allocate_Slot (8, 8));
                  Params_Live.Append (Get (P).Sym);
               end if;

            end;
         end loop;
         if Rec.D /= No_Node then
            Unimplemented (N, "lowered entries of variadic definitions");
         end if;
         Allocate_Frame (Rec.B);
         if not Flag_Slots.Is_Empty then
            Ret_Slot := Allocate_Slot (16, 8);
         end if;
         for I in 1 .. Total loop
            Infos (I) := Word_Arg;
         end loop;
         for I in 1 .. Count loop
            if not Param_Open (I) then
               Infos (1 + I) := Abi_Of (Type_Of (Item (Rec.List, I)));
            end if;
         end loop;
         Convention.Lay_Out (Infos, Locs, Stack);
         M.Begin_Function (Asm_Symbol (Label), Global => Global,
                           Frame_Size => KSA.Round_Up (Frame_Top, 16));
         --  들어온 값을 자리에 (모두 8셀 칸으로 받는다)
         declare
            procedure Take (I : Positive; Slot : Natural; Ty : Scalar) is
            begin
               case Locs (I).Kind is
                  when Calling.In_Register =>
                     M.Store_Incoming (Locs (I).Index, Slot, Ty);
                  when Calling.On_Stack =>
                     M.Load_Incoming (0, Locs (I).Offset, Word);
                     M.Store_Frame (0, Slot, Ty);
               end case;
            end Take;
         begin
            Take (1, Out_Slot, Word);
            for I in 1 .. Count loop
               declare
                  P : constant Node_Id := Item (Rec.List, I);
               begin
                  if Param_Open (I) and then Dynamic_Size (Type_Of (P)) then
                     --  매개변수의 자리는 넘겨받은 저장소를 가리킨다
                     Take (1 + I, Slot_Of (P), Word);
                  elsif Param_Open (I) then
                     --  크기가 정해진 열린 타입(&T 등): 그 자리에서 값을
                     declare
                        T : constant Type_Id := Type_Of (P);
                     begin
                        case Locs (1 + I).Kind is
                           when Calling.In_Register =>
                              M.Move_From_Argument (0, Locs (1 + I).Index);
                           when Calling.On_Stack =>
                              M.Load_Incoming (0, Locs (1 + I).Offset, Word);
                        end case;
                        if Class_Of (T) = Aggregate_Class then
                           Frame_Addr (1, Slot_Of (P));
                           Copy_Of (1, 0, T);
                        else
                           M.Load_Field (0, 0, 0, Shape (P, T));
                           M.Store_Frame (0, Slot_Of (P), Shape (P, T));
                        end if;
                     end;
                  else
                     Take_Fixed (P, Type_Of (P), Locs (1 + I), Slot_Of (P));
                  end if;
               end;
            end loop;
            for K in 1 .. Z3 loop
               Take (1 + Count + K, Z3_Slots (K), Word);
            end loop;
         end;
         Compute_Layouts (N);
         --  매개변수 밖의 열린 객체에 저장소를 잡는다
         declare
            Params : Nat_Vectors.Vector;
         begin
            for I in 1 .. Count loop
               if Param_Open (I) and then Dynamic_Size (Type_Of
                                                         (Item (Rec.List, I)))
               then
                  Params.Append (Slot_Of (Item (Rec.List, I)));
               end if;
            end loop;
            for C in Open_Slots.Iterate loop
               if not Params.Contains (Open_Slot_Maps.Key (C)) then
                  Size_Into (Open_Slot_Maps.Element (C), 0, N);
                  M.Add_Immediate (0, 0, 15);
                  M.Load_Immediate (1, 16#FFFF_FFFF_FFFF_FFF0#);
                  M.Arith (Bit_And, 0, 0, 1, Word);
                  M.Stack_Allocate (1, 0);
                  M.Store_Frame (1, Open_Slot_Maps.Key (C), Word);
               end if;
            end loop;
         end;
         for S of Params_Live loop
            Set_Flag (S, True, 0);
         end loop;
         Effect (Rec.B);
         Destroy_Params (0);
         M.End_Function;
         Poly_Mode := False;
         Lowered_Body_Mode := False;
         Cur_Params.Clear;
         Cur_Args.Clear;
      exception
         when others =>
            Poly_Mode := False;
            Lowered_Body_Mode := False;
            raise;
      end Lowered_Body;

      --  산술 디스크립터 (§9.5.2): ui2 분류, 지수 폭, 유효숫자 폭
      procedure Emit_Arith_Desc (R : Desc_Request) is
         T : constant Type_Rec := Types.Get (R.T);
         Bits : constant Natural :=
           (if T.Kind = Ty_Float then 3 elsif T.Signed then 1 else 0);
      begin
         Align_Section (Sections.Const, 2);
         Sections.Define (Obj, To_String (R.Label), Sections.Const,
                          Sections.Size (Obj, Sections.Const), False);
         Sections.Append (Obj, Sections.Const, Sections.Byte (Bits));
         Sections.Append (Obj, Sections.Const, 0);
         Sections.Append
           (Obj, Sections.Const,
            Sections.Byte (if T.Kind = Ty_Float then T.Exp_Bits else 0));
         Sections.Append
           (Obj, Sections.Const,
            Sections.Byte (if T.Kind = Ty_Float then T.Sig_Bits
                           else 8 * T.Cells));
      end Emit_Arith_Desc;

      --  permanent object: 다중 대입이면 __data, 주소를 담으면 로더가
      --  rebase하는 읽기 전용 데이터, 아니면 __const (§4.5)
      --  뿌리의 값: 도우미에서는 kxe_main이 채울 쓰기 가능한 자리, 아니면
      --  평가한 셀
      procedure Root_Data (N : Node_Id) is
         T     : constant Type_Id := Check.Root_Type (N);
         Where : constant Sections.Section_Kind :=
           (if Helper
              or else (Kind (N) = N_Static and then Get (N).Flags (F_Mut))
            then Sections.Data else Sections.Const);
      begin
         if Kind (N) = N_Static and then Get (N).Sym = 0 and then not Helper
         then
            return;   --  const ?: 담을 곳이 없다
         end if;
         while Sections.Size (Obj, Where) mod Natural'Max (1, KSA.Align (T))
           /= 0
         loop
            Sections.Append (Obj, Where, 0);
         end loop;
         Sections.Define (Obj, Root_Label (N), Where,
                          Sections.Size (Obj, Where),
                          Kind (N) = N_Static and then not Helper
                          and then Static_Global (Get (N).Sym));
         if Helper then
            for I in 1 .. Natural'Max (KSA.Size (T), 1) loop
               Sections.Append (Obj, Where, 0);
            end loop;
         else
            for B of Check.Value_Of (N) loop
               Sections.Append (Obj, Where, B);
            end loop;
         end if;
      end Root_Data;

      --  T'bound(X)가 내는 닫힌 타입의 디스크립터 (§6.13.2)
      function Bound_Label (N : Node_Id) return String is
         Q    : constant Type_Id := Type_Id (Get (Get (N).A).Ty);
         Code : constant Integer := Check.Bound_Query (N).Code;
      begin
         if Code = 0 then
            return Type_Desc (Q);
         elsif Code > 0 then
            return Proto_Desc (Q, Code);
         elsif Code >= -3 then
            return Arith_Desc (Q);
         end if;
         Empty_Wanted := True;
         return Data_Label ("kd_empty");
      end Bound_Label;

      procedure Static_Data (N : Node_Id) is
         Rec   : constant Node := Get (N);
         T     : constant Type_Id := Type_Of (N);
         Cells : Evaluator.Byte_Vectors.Vector;
         Addrs : Evaluator.Address_Vectors.Vector;
         Good  : Boolean;
         Why   : Unbounded_String;
      begin
         if Check.Is_Root (N) then
            Root_Data (N);
            return;
         elsif Rec.Sym = 0 then
            return;
         end if;
         Evaluator.Evaluate (Rec.B, T, Cells, Addrs, Good, Why);
         if not Good then
            Unimplemented (N, "translation-time evaluation of "
                           & To_String (Why) & " (§6.11)");
         end if;
         declare
            Where : constant Sections.Section_Kind :=
              (if Rec.Flags (F_Mut) then Sections.Data
               elsif not Addrs.Is_Empty then Sections.Ptr_Data
               else Sections.Const);
            Start : Natural;
         begin
            while Sections.Size (Obj, Where)
                    mod Natural'Max (1, KSA.Align (T)) /= 0
            loop
               Sections.Append (Obj, Where, 0);
            end loop;
            Start := Sections.Size (Obj, Where);
            Sections.Define (Obj, Static_Label (Rec.Sym), Where, Start,
                             Static_Global (Rec.Sym));
            for B of Cells loop
               Sections.Append (Obj, Where, B);
            end loop;
            for A of Addrs loop
               declare
                  Target : constant String :=
                    (case A.Kind is
                        when Evaluator.To_String => String_Data (A.Node),
                        when Evaluator.To_Static => Static_Label (A.Sym),
                        when Evaluator.To_Subroutine =>
                          Link_Symbol (Symbol_Id (A.Sym)),
                        when Evaluator.To_Descriptor =>
                          Bound_Label (A.Node));
               begin
                  Obj.Relocs.Append
                    (Sections.Relocation'
                       (Section => Where, Offset => Start + A.Offset,
                        Kind => Sections.Abs64,
                        Target => Sections.Lookup (Obj, Target)));
               end;
            end loop;
         end;
      end Static_Data;

      --  도우미의 진입점: 뿌리를 읽히는 순서대로 평가해 자리에 두고 그
      --  셀을 표준 출력에 쓴다 (§6.11)
      procedure Helper_Main is
         Order : constant Id_Vectors.Vector := Check.Roots;
      begin
         Frame_Top := 0;
         Node_Temps.Clear;
         Arg_Copies.Clear;
         Open_Slots.Clear;
         Lowered_Slots.Clear;
         Lowered_Args.Clear;
         Wide_Scratch.Clear;
         Instruct_Slots.Clear;
         Scrut_Slots.Clear;
         Dyn_Temps.Clear;
         Dyn_Slots.Clear;
         Flag_Slots.Clear;
         Live.Clear;
         Params_Live.Clear;
         Consumed.Clear;
         Drop_Temps.Clear;
         Scrut_Syms.Clear;
         Compound_Bins.Clear;
         Value_Slots.Clear;
         Spill_Slots.Clear;
         Callee_Slots.Clear;
         for N of Order loop
            Allocate_Frame (Check.Root_Expr (N));
         end loop;
         M.Begin_Function (Asm_Symbol (Helper_Entry), Global => True,
                           Frame_Size => KSA.Round_Up (Frame_Top, 16));
         for N of Order loop
            declare
               E : constant Node_Id := Check.Root_Expr (N);
               T : constant Type_Id := Check.Root_Type (N);
            begin
               case Class_Of (T) is
                  when Nothing =>
                     Effect (E);
                  when Scalar_Class =>
                     Value (E, 0);
                     M.Data_Address (1, Root_Label (N));
                     M.Store_Field (0, 1, 0, Shape (E, T));
                  when Aggregate_Class =>
                     Consume (E);
                     Value (E, 0);
                     M.Data_Address (1, Root_Label (N));
                     Copy_Of (1, 0, T);
               end case;
               if KSA.Size (T) > 0 then
                  M.Load_Immediate (0, 1);
                  M.Move_To_Argument (0, 0);
                  M.Data_Address (0, Root_Label (N));
                  M.Move_To_Argument (1, 0);
                  M.Load_Immediate (0, Interfaces.Unsigned_64 (KSA.Size (T)));
                  M.Move_To_Argument (2, 0);
                  M.Call (Asm_Symbol ("write"));
               end if;
            end;
         end loop;
         M.Load_Immediate (0, 0);
         M.Move_To_Result (0);
         M.End_Function;
         --  프로그램 기계 환경의 서브루틴 대신 (§10.5)
         M.Begin_Function (Asm_Symbol ("kxe_forbidden"), Global => False,
                           Frame_Size => 0);
         M.Load_Immediate (0, Forbidden_Exit);
         M.Move_To_Argument (0, 0);
         M.Call (Asm_Symbol ("_exit"));
         M.End_Function;
      end Helper_Main;

      U : constant Node := Get (Unit);
   begin
      Destroy_Types.Clear;
      Frem_Types.Clear;
      Poly_Ops.Clear;
      String_Count := 1;
      for I in 1 .. U.List.Count loop
         if Kind (Item (U.List, I)) = N_Static then
            Static_Data (Item (U.List, I));
         elsif Kind (Item (U.List, I)) in N_Impl | N_Protocol then
            --  implanted constant, protocol의 기본값 (§9.1)
            for J in 1 .. Get (Item (U.List, I)).List.Count loop
               if Kind (Item (Get (Item (U.List, I)).List, J)) = N_Static
                 and then (Kind (Item (U.List, I)) = N_Impl
                           or else Check.Is_Default_Const
                                     (Item (Get (Item (U.List, I)).List, J)))
               then
                  Static_Data (Item (Get (Item (U.List, I)).List, J));
               end if;
            end loop;
         end if;
      end loop;
      for N of Check.Roots loop
         if Kind (N) in N_Const_Block | N_Call then
            Root_Data (N);
         end if;
      end loop;
      if Helper then
         Helper_Main;
      end if;
      --  trap이 이름 붙이는 서브루틴 (§7.10)
      if Helper then
         --  번역 시점 평가에서는 번역 실패다 (§7.10.2)
         M.Begin_Function (Asm_Symbol ("ktrap"), Global => False,
                           Frame_Size => 0);
         M.Load_Immediate (0, Trap_Exit);
         M.Move_To_Argument (0, 0);
         M.Call (Asm_Symbol ("_exit"));
         M.End_Function;
      elsif Check.Trap_Handler /= No_Node then
         Function_Body (Check.Trap_Handler, "ktrap");
      else
         M.Begin_Function (Asm_Symbol ("ktrap"), Global => False,
                           Frame_Size => 0);
         M.Halt;
         M.End_Function;
      end if;
      for I in 1 .. U.List.Count loop
         if Kind (Item (U.List, I)) = N_Fn
           and then not Types.Get (Type_Id (Symbols.Get
                      (Symbol_Id (Get (Item (U.List, I)).Sym)).Ty))
                      .Generics.Is_Empty
         then
            --  제네릭 서브루틴은 인스턴스로 만든다. 밖으로 내보이는 것은
            --  그 이름으로 lowered 진입점을 낸다 (§4.10.2, §10.5)
            if (Get (Item (U.List, I)).Flags (F_Extern)
                or else Get (Item (U.List, I)).Flags (F_Symbol))
              and then not Helper
            then
               Lowered_Body
                 (Item (U.List, I),
                  To_String (Symbols.Get (Symbol_Id
                    (Get (Item (U.List, I)).Sym)).Link_Name),
                  Global => True);
            end if;
         elsif Kind (Item (U.List, I)) = N_Fn
           and then Item (U.List, I) = Check.Trap_Handler
         then
            null;   --  ktrap으로 낸다
         elsif Kind (Item (U.List, I)) = N_Fn then
            Function_Body (Item (U.List, I));
         elsif Kind (Item (U.List, I)) = N_Impl then
            --  implanted subroutine (§9.1)
            for J in 1 .. Get (Item (U.List, I)).List.Count loop
               declare
                  F : constant Node_Id :=
                    Item (Get (Item (U.List, I)).List, J);
               begin
                  --  제네릭 impl의 서브루틴은 인스턴스로만 만든다
                  if Get (F).Sym /= 0 and then Kind (F) = N_Fn
                    and then Types.Get (Type_Id (Symbols.Get
                               (Symbol_Id (Get (F).Sym)).Ty)).Generics
                               .Is_Empty
                  then
                     Function_Body (F);
                  end if;
               end;
            end loop;
         end if;
      end loop;
      declare
         Next, Next_T, Next_P, Next_D, Next_F : Positive := 1;
         Next_L, Next_A, Next_O : Positive := 1;
         Poly_Cast_Done : Boolean := False;
         Wide_Done : array (Wide_Op) of Boolean := [others => False];
      begin
         loop
            while Next <= Instances.Last_Index loop
               declare
                  Inst : constant Instance := Instances (Next);
               begin
                  Cur_Params := Types.Get (Type_Id (Symbols.Get
                                  (Symbol_Id (Get (Inst.Fn).Sym)).Ty))
                                  .Generics;
                  Cur_Args := Inst.Args;
                  Cur_Params.Append_Vector (Inst.PGens);
                  Cur_Args.Append_Vector (Inst.PArgs);
                  Function_Body (Inst.Fn, To_String (Inst.Label));
                  Cur_Params.Clear;
                  Cur_Args.Clear;
               end;
               Next := Next + 1;
            end loop;
            while Next_P <= Proto_Descs.Last_Index loop
               declare
                  D : constant Desc_Request := Proto_Descs (Next_P);
               begin
                  Emit_Proto_Desc (D);
               end;
               Next_P := Next_P + 1;
            end loop;
            if Empty_Wanted then
               Need_Helpers;
            end if;
            while Next_T <= Type_Descs.Last_Index loop
               declare
                  D : constant Desc_Request := Type_Descs (Next_T);
               begin
                  Emit_Type_Desc (D);
               end;
               Next_T := Next_T + 1;
            end loop;
            while Next_D <= Destroy_Types.Last_Index loop
               declare
                  T : constant Type_Id := Destroy_Types (Next_D);
               begin
                  Emit_Destroy (T);
                  if Kind (T) = Ty_Composite and then Info (T).Destruct /= 0
                  then
                     --  제네릭 타입의 인스턴스: 틀의 매개변수에 인자를
                     Cur_Params := Types.Get (Type_Id (Symbols.Get
                                     (Symbol_Id (Get (Node_Id
                                        (Info (T).Destruct)).Sym)).Ty))
                                     .Generics;
                     Cur_Args := Info (T).Args;
                     Function_Body (Node_Id (Info (T).Destruct),
                                    Destructor_Label (T));
                     Cur_Params.Clear;
                     Cur_Args.Clear;
                  end if;
               end;
               Next_D := Next_D + 1;
            end loop;
            while Next_L <= Lowered_Fns.Last_Index loop
               declare
                  D : constant Desc_Request := Lowered_Fns (Next_L);
               begin
                  if D.T = No_Type then
                     Lowered_Body (Node_Id (Symbols.Get (D.S).Decl),
                                   To_String (D.Label));
                  else
                     --  protocol 디스크립터의 칸: 대상 타입 D.T의 implanted
                     --  서브루틴 (impl이 준 것, 아니면 기본 본문)
                     declare
                        Impl : constant Symbol_Id :=
                          Check.Impl_Method (D.S, D.T);
                     begin
                        if Impl /= No_Symbol then
                           declare
                              IA : constant Types.Type_Vectors.Vector :=
                                Check.Impl_Args (D.S, D.T);
                              IG : constant Types.Type_Vectors.Vector :=
                                Types.Get (Type_Id (Symbols.Get (Impl).Ty))
                                  .Generics;
                              FP : Types.Type_Vectors.Vector;
                           begin
                              for I in 1 .. Natural (IA.Length) loop
                                 FP.Append (IG (I));
                              end loop;
                              Lowered_Body (Node_Id (Symbols.Get (Impl).Decl),
                                            To_String (D.Label), FP, IA,
                                            Self_Level => True,
                                            Shape_Of => Template_Item (D.S),
                                            Trail => Zone3_Count
                                              (Check.Proto_Gens (D.S)));
                           end;
                        else
                           declare
                              Decl : constant Node_Id :=
                                Node_Id (Symbols.Get (D.S).Decl);
                              TG   : constant Types.Type_Vectors.Vector :=
                                Types.Get (Type_Id (Symbols.Get
                                  (Symbol_Id (Get (Decl).Sym)).Ty)).Generics;
                              FP   : Types.Type_Vectors.Vector :=
                                Types.Type_Vectors.To_Vector
                                  (TG.First_Element, 1);
                              FA   : Types.Type_Vectors.Vector :=
                                Types.Type_Vectors.To_Vector (D.T, 1);
                           begin
                              FP.Append_Vector (Check.Proto_Gens (D.S));
                              FA.Append_Vector (Check.Proto_Args (D.S));
                              Lowered_Body (Decl, To_String (D.Label), FP, FA,
                                            Self_Level => True,
                                            Shape_Of => Template_Item (D.S),
                                            Trail => Zone3_Count
                                              (Check.Proto_Gens (D.S)));
                           end;
                        end if;
                     end;
                  end if;
               end;
               Next_L := Next_L + 1;
            end loop;
            for Op in Wide_Op loop
               if Wide_Wanted (Op) and then not Wide_Done (Op) then
                  Wide_Done (Op) := True;
                  Emit_Wide (Op);
               end if;
            end loop;
            if Poly_Cast_Needed and then not Poly_Cast_Done then
               Poly_Cast_Done := True;
               Emit_Poly_Cast;
            end if;
            while Next_O <= Poly_Ops.Last_Index loop
               Emit_Poly_Op (Token_Kind'Val (Poly_Ops (Next_O)));
               Next_O := Next_O + 1;
            end loop;
            while Next_A <= Arith_Descs.Last_Index loop
               declare
                  D : constant Desc_Request := Arith_Descs (Next_A);
               begin
                  Emit_Arith_Desc (D);
               end;
               Next_A := Next_A + 1;
            end loop;
            while Next_F <= Frem_Types.Last_Index loop
               Emit_Frem (Frem_Types (Next_F));
               Next_F := Next_F + 1;
            end loop;
            exit when Next > Instances.Last_Index
              and then Next_F > Frem_Types.Last_Index
              and then Next_L > Lowered_Fns.Last_Index
              and then Next_A > Arith_Descs.Last_Index
              and then Next_O > Poly_Ops.Last_Index
              and then (not Poly_Cast_Needed or else Poly_Cast_Done)
              and then (for all Op in Wide_Op =>
                          not Wide_Wanted (Op) or else Wide_Done (Op))
              and then Next_P > Proto_Descs.Last_Index
              and then Next_T > Type_Descs.Last_Index

              and then Next_D > Destroy_Types.Last_Index;
         end loop;
      end;
      OK := True;
   exception
      when Stop =>
         OK := False;
   end Generate;

   function Text
     (M : Instruction_Set.ISA'Class; Obj : Sections.Object) return String
   is
      use type Targets.Format_Kind;
      use type Sections.Section_Kind;
      Mach_O : constant Boolean := M.Format = Targets.Format_MachO;

      --  섹션 하나의 데이터: 심볼마다 다음 심볼까지가 그 바이트
      procedure Dump (Kind : Sections.Section_Kind; Header : String) is
         Bytes : Sections.Byte_Vectors.Vector renames Obj.Contents (Kind);
      begin
         if Bytes.Is_Empty then
            return;
         end if;
         Listing.Put_Line (Header);
         Listing.Instr (".p2align 4");
         for I in Obj.Symbols.First_Index .. Obj.Symbols.Last_Index loop
            declare
               S    : constant Sections.Symbol := Obj.Symbols (I);
               Stop : Natural := Natural (Bytes.Length);
               Line : Unbounded_String;
            begin
               if S.Defined and then S.Section = Kind then
                  for J in I + 1 .. Obj.Symbols.Last_Index loop
                     if Obj.Symbols (J).Defined
                       and then Obj.Symbols (J).Section = Kind
                     then
                        Stop := Obj.Symbols (J).Offset;
                        exit;
                     end if;
                  end loop;
                  Listing.Put_Line (To_String (S.Name) & ":");
                  declare
                     K : Natural := S.Offset;
                  begin
                     while K < Stop loop
                        declare
                           Target : Natural := 0;
                        begin
                           for Rl of Obj.Relocs loop
                              if Sections."=" (Rl.Kind, Sections.Abs64)
                                and then Rl.Section = Kind
                                and then Rl.Offset = K
                              then
                                 Target := Rl.Target;
                              end if;
                           end loop;
                           if Target /= 0 then
                              --  로더가 rebase하는 주소
                              if Length (Line) > 0 then
                                 Listing.Instr (".byte " & To_String (Line));
                                 Line := Null_Unbounded_String;
                              end if;
                              Listing.Instr
                                (".quad "
                                 & To_String (Obj.Symbols (Target).Name));
                              K := K + 8;
                           else
                              Append (Line,
                                      (if Length (Line) = 0 then "" else ", ")
                                      & Img (Natural (Bytes.Element (K))));
                              K := K + 1;
                           end if;
                        end;
                     end loop;
                  end;
                  if Length (Line) > 0 then
                     Listing.Instr (".byte " & To_String (Line));
                  end if;
               end if;
            end;
         end loop;
      end Dump;
   begin
      Listing.Clear;
      Listing.Put_Line (if Mach_O then MachO.Text_Section
                        else ELF.Text_Section);
      M.Write_Text;
      Dump (Sections.Const, (if Mach_O then MachO.Const_Section
                             else ELF.Const_Section));
      Dump (Sections.Ptr_Data, (if Mach_O then MachO.Ptr_Data_Section
                                else ELF.Ptr_Data_Section));
      Dump (Sections.Data, (if Mach_O then MachO.Data_Section
                            else ELF.Data_Section));
      return Listing.Contents;
   end Text;

end Emit;
