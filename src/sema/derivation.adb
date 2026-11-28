with Ada.Containers.Ordered_Maps;
with Ada.Containers.Ordered_Sets;
with Ada.Containers.Vectors;
with Ada.Strings.Fixed;
with Ada.Strings.Unbounded;
with Check;
with Diagnostics;
with Idents;
with Source_Map;
with Symbols;
with Tokens;
with Types;

package body Derivation is

   use AST;
   use Tokens;
   use Types;
   use Ada.Strings.Unbounded;
   use type Ada.Containers.Count_Type;

   package Natural_Sets is new Ada.Containers.Ordered_Sets (Natural);
   use type Natural_Sets.Set;
   package Natural_Vectors is new Ada.Containers.Vectors (Positive, Natural);
   use type Natural_Vectors.Vector;
   subtype Path is Natural_Vectors.Vector;
   package Path_Vectors is new Ada.Containers.Vectors (Positive, Path);
   package Nat_Maps is new Ada.Containers.Ordered_Maps (Natural, Natural);
   use type Nat_Maps.Map;

   Empty_Path : Path renames Natural_Vectors.Empty_Vector;

   ---------------------------------------------------------------------
   --  도우미

   function Get (N : Node_Id) return Node is (Nodes (Positive (N)));
   --  제네릭 프레임을 한 자격 있는 해석으로 볼 때의 타입 매개변수와 인자
   Rep_Params, Rep_Args : Type_Vectors.Vector;
   Rep_Note : Unbounded_String;

   function Resolve (T : Type_Id) return Type_Id is
     (if Rep_Params.Is_Empty or else T = No_Type then T
      else Substitute (T, Rep_Params, Rep_Args));

   function Type_Of (N : Node_Id) return Type_Id is
     (Resolve (Type_Id (Get (N).Ty)));

   function Img (N : Integer) return String is
     (Ada.Strings.Fixed.Trim (N'Image, Ada.Strings.Left));

   function Where (N : Node_Id) return String is
      Line, Col : Positive;
   begin
      Source_Map.Line_Col (Get (N).Pos, Line, Col);
      return Img (Line) & ":" & Img (Col);
   end Where;

   --  구성 객체의 걸음: 구조체·익명 구조체 필드 I는 I, 변형 V의 필드 F는
   --  1000·V + F, 배열 원소 I는 Elem_Base + I
   Elem_Base : constant := 1_000_000;

   function Managed_Ref (T : Type_Id) return Boolean is
     (T /= No_Type and then Kind (T) in Ty_Ref | Ty_Slice
      and then Get (T).Ref_Tribe /= Unmanaged);

   function Excl_Type (T : Type_Id) return Boolean is
     (Managed_Ref (T) and then Get (T).Ref_Tribe = Exclusive);

   function Mut_Type (T : Type_Id) return Boolean is
     (Managed_Ref (T) and then Get (T).Mods.Mut);

   --  구성 객체 S의 타입, 없으면 No_Type
   function Step_Type (T : Type_Id; S : Natural) return Type_Id is
   begin
      if T = No_Type then
         return No_Type;
      end if;
      case Kind (T) is
         when Ty_Composite =>
            declare
               C : constant Composite_Info := Info (T);
            begin
               if S < 1000 then
                  if S in 1 .. Natural (C.Fields.Length) then
                     return Field (T, S).Ty;
                  end if;
               elsif S / 1000 in 1 .. Natural (C.Variants.Length) then
                  declare
                     V : constant Variant_Info := Variant (T, S / 1000);
                  begin
                     if S mod 1000 in 1 .. Natural (V.Fields.Length) then
                        return V.Fields (S mod 1000).Ty;
                     end if;
                  end;
               end if;
            end;
         when Ty_Anon =>
            if S in 1 .. Natural (Get (T).Params.Length) then
               return Get (T).Params (S);
            end if;
         when Ty_Verdict =>
            if S = 1001 then
               return Get (T).Pass;
            elsif S = 2001 then
               return Get (T).Fail;
            end if;
         when Ty_Array =>
            if S > Elem_Base and then S - Elem_Base <= Get (T).Length then
               return Get (T).Target;
            end if;
         when others =>
            null;
      end case;
      return No_Type;
   end Step_Type;

   --  타입 T의 값 안에서 관리 참조가 놓이는 경로들
   Max_Elements : constant := 64;

   procedure Leaves (T : Type_Id; Prefix : Path;
                     Into : in out Path_Vectors.Vector) is
      procedure Step (S : Natural; ST : Type_Id) is
         P : Path := Prefix;
      begin
         P.Append (S);
         Leaves (ST, P, Into);
      end Step;
   begin
      if T = No_Type then
         return;
      elsif Managed_Ref (T) then
         Into.Append (Prefix);
         return;
      end if;
      case Kind (T) is
         when Ty_Composite =>
            declare
               C : constant Composite_Info := Info (T);
            begin
               for I in 1 .. Natural (C.Fields.Length) loop
                  Step (I, Field (T, I).Ty);
               end loop;
               for V in 1 .. Natural (C.Variants.Length) loop
                  declare
                     VI : constant Variant_Info := Variant (T, V);
                  begin
                     for F in 1 .. Natural (VI.Fields.Length) loop
                        Step (1000 * V + F, VI.Fields (F).Ty);
                     end loop;
                  end;
               end loop;
            end;
         when Ty_Anon =>
            for I in 1 .. Natural (Get (T).Params.Length) loop
               Step (I, Get (T).Params (I));
            end loop;
         when Ty_Verdict =>
            Step (1001, Get (T).Pass);
            Step (2001, Get (T).Fail);
         when Ty_Array =>
            for I in 1 .. Natural'Min (Get (T).Length, Max_Elements) loop
               Step (Elem_Base + I, Get (T).Target);
            end loop;
         when others =>
            null;
      end case;
   end Leaves;

   function Leaves (T : Type_Id) return Path_Vectors.Vector is
      Result : Path_Vectors.Vector;
   begin
      Leaves (T, Empty_Path, Result);
      return Result;
   end Leaves;

   function Holds_Refs (T : Type_Id) return Boolean is
     (not Leaves (T).Is_Empty);

   function Leaf_Type (T : Type_Id; P : Path) return Type_Id is
      R : Type_Id := T;
   begin
      for S of P loop
         R := Step_Type (R, S);
      end loop;
      return R;
   end Leaf_Type;

   function Starts_With (P, Prefix : Path) return Boolean is
     (P.Length >= Prefix.Length
      and then (for all I in 1 .. Natural (Prefix.Length) =>
                  P (I) = Prefix (I)));

   function Tail (P : Path; From : Natural) return Path is
      R : Path;
   begin
      for I in From + 1 .. Natural (P.Length) loop
         R.Append (P (I));
      end loop;
      return R;
   end Tail;

   function "&" (A, B : Path) return Path is
      R : Path := A;
   begin
      R.Append_Vector (B);
      return R;
   end "&";

   ---------------------------------------------------------------------
   --  객체 (§2.2.4, §2.2.6, §8.1.1)

   type Obj_Kind is
     (O_Local,           --  프레임의 mortal object: 바인딩, 매개변수, 임시
      O_Pos,             --  본문의 자리에 있는 참조의 referent (호출자의 것)
      O_Literal,         --  문자열 리터럴의 resident object
      O_Permanent,       --  static 선언이 들인 permanent object
      O_Untethered_Any,  --  static에서 만든 참조가 가리킬 수 있는 untethered
      O_Immortal_Any);   --  그런 참조가 가리킬 수 있는 immortal object

   type Obj_Info is record
      Kind        : Obj_Kind := O_Local;
      Parent      : Natural := 0;        --  구성 객체면 감싼 객체
      Step        : Natural := 0;
      Ty          : Type_Id := No_Type;
      --  O_Local의 뿌리
      Sym         : Natural := 0;
      Scope       : Natural := 0;
      Order       : Natural := 0;
      Temp        : Boolean := False;
      Extended_To : Natural := 0;        --  let이 붙잡은 임시 객체
      Param       : Natural := 0;        --  매개변수면 1부터의 색인
      --  O_Pos의 뿌리
      Holder      : Natural := 0;        --  이 객체를 가리키는 참조의 자리
      Layer       : Natural := 0;
      Tethered    : Boolean := False;
      Summary     : Boolean := False;    --  깊은 층을 하나로 합친 객체
   end record;
   package Obj_Vectors is new Ada.Containers.Vectors (Positive, Obj_Info);

   Objs : Obj_Vectors.Vector;

   package Long_Maps is new Ada.Containers.Ordered_Maps
     (Long_Long_Integer, Positive);
   Children  : Long_Maps.Map;
   Referents : Nat_Maps.Map;            --  자리 → 그 참조의 referent
   Summaries : Nat_Maps.Map;            --  깊은 층의 요약 객체
   Untethered_Any, Immortal_Any : Natural := 0;

   function Root (O : Positive) return Positive is
      R : Positive := O;
   begin
      while Objs (R).Parent /= 0 loop
         R := Objs (R).Parent;
      end loop;
      return R;
   end Root;

   function Is_Mortal (O : Positive) return Boolean is
     (Objs (Root (O)).Kind = O_Local);
   function Is_Immortal (O : Positive) return Boolean is
     (Objs (Root (O)).Kind in O_Literal | O_Permanent | O_Immortal_Any);
   function Is_Tethered (O : Positive) return Boolean is
     (Objs (Root (O)).Kind = O_Pos and then Objs (Root (O)).Tethered);
   function Is_Untethered (O : Positive) return Boolean is
     ((Objs (Root (O)).Kind = O_Pos and then not Objs (Root (O)).Tethered)
      or else Objs (Root (O)).Kind = O_Untethered_Any);
   function Is_Summary (O : Positive) return Boolean is
     (Objs (Root (O)).Summary
      or else Objs (Root (O)).Kind in O_Untethered_Any | O_Immortal_Any);

   --  O의 층: 매개변수의 객체는 0, 층 k 참조의 referent는 k+1
   function Layer_Of (O : Positive) return Natural is
     (if Objs (Root (O)).Kind = O_Pos then Objs (Root (O)).Layer else 0);

   --  O가 속한 매개변수 (1부터), 없으면 0
   function Param_Of (O : Positive) return Natural is
     (Objs (Root (O)).Param);

   function New_Obj (I : Obj_Info) return Positive is
   begin
      Objs.Append (I);
      return Objs.Last_Index;
   end New_Obj;

   function Child (O : Positive; S : Natural) return Natural is
      Key : constant Long_Long_Integer :=
        Long_Long_Integer (O) * 2 ** 24 + Long_Long_Integer (S);
      T   : constant Type_Id := Step_Type (Objs (O).Ty, S);
   begin
      if Children.Contains (Key) then
         return Children (Key);
      elsif T = No_Type then
         return 0;
      end if;
      declare
         C : Obj_Info := Objs (Root (O));
      begin
         C.Parent := O;
         C.Step := S;
         C.Ty := T;
         Children.Insert (Key, New_Obj (C));
         return Objs.Last_Index;
      end;
   end Child;

   --  선택 P가 O 안에서 고르는 객체, 고르지 못하면 O 자신 (§8.1.1)
   function Select_In (O : Positive; P : Path) return Positive is
      R : Positive := O;
   begin
      for S of P loop
         declare
            C : constant Natural := Child (R, S);
         begin
            if C = 0 then
               return R;
            end if;
            R := C;
         end;
      end loop;
      return R;
   end Select_In;

   --  O와 그 안의 구성 객체들 가운데 관리 참조 타입인 것
   function Ref_Leaves (O : Positive) return Natural_Vectors.Vector is
      Result : Natural_Vectors.Vector;
   begin
      for P of Leaves (Objs (O).Ty) loop
         declare
            L : constant Positive := Select_In (O, P);
         begin
            if Managed_Ref (Objs (L).Ty) then
               Result.Append (L);
            end if;
         end;
      end loop;
      return Result;
   end Ref_Leaves;

   function Contains (Outer, Inner : Positive) return Boolean is
      R : Natural := Inner;
   begin
      while R /= 0 loop
         if R = Outer then
            return True;
         end if;
         R := Objs (R).Parent;
      end loop;
      return False;
   end Contains;

   --  §8.1.1 overlap
   function Overlap (A, B : Positive) return Boolean is
      UA : constant Boolean := Is_Untethered (A);
      UB : constant Boolean := Is_Untethered (B);
   begin
      if UA or else UB then
         return (UA and then (UB or else Is_Immortal (B)))
           or else (UB and then Is_Immortal (A));
      elsif Objs (Root (A)).Kind = O_Immortal_Any
        or else Objs (Root (B)).Kind = O_Immortal_Any
      then
         return Is_Immortal (A) and then Is_Immortal (B);
      end if;
      return Contains (A, B) or else Contains (B, A);
   end Overlap;

   function Overlap (A, B : Natural_Sets.Set) return Boolean is
     (for some X of A => (for some Y of B => Overlap (X, Y)));

   ---------------------------------------------------------------------
   --  명령

   type Op_Kind is
     (Op_Nop,
      Op_Load,      --  Dst := Place에서 적재한 값 (Transfer면 옮김)
      Op_Store,     --  Place := Src
      Op_Create,    --  Dst := Place로 만든 관리 참조 (&, $)
      Op_Derive,    --  Dst := Src에서 재참조·캐스트·decay로 만든 참조
      Op_Literal,   --  Dst := 리터럴 객체 Obj에서 만든 공유 참조
      Op_Compose,   --  Dst := Srcs를 Prefixes 아래에 놓은 값
      Op_Project,   --  Dst := Src의 Place.At 아래
      Op_Move,      --  Dst := Src
      Op_Swap,      --  Dst := Src의 두 변형을 맞바꾼 값 (극성 반전)
      Op_Use,       --  Src의 참조를 쓴다
      Op_Call,      --  Dst := Fn을 Srcs로 호출
      Op_Return,    --  Src를 반환
      Op_Jump,
      Op_Branch,
      Op_End);

   type Place_Kind is (Root_Place, Through_Place, Value_Place);
   type Place is record
      Kind : Place_Kind := Value_Place;
      Obj  : Natural := 0;   --  Root_Place
      Reg  : Natural := 0;   --  Through_Place: 참조, Value_Place: 값
      At_P : Path;
   end record;

   type Instr is record
      Op       : Op_Kind := Op_Nop;
      Node     : Node_Id := No_Node;
      Dst      : Natural := 0;
      Src      : Natural := 0;
      Srcs     : Natural_Vectors.Vector;
      Prefixes : Path_Vectors.Vector;
      P        : Place;
      Ty       : Type_Id := No_Type;   --  다루는 값 또는 만든 참조의 타입
      Transfer : Boolean := False;
      Obj      : Natural := 0;
      Fn       : Type_Id := No_Type;
      Target   : Natural := 0;         --  레이블, 나중에 명령 번호
   end record;
   package Instr_Vectors is new Ada.Containers.Vectors (Positive, Instr);

   Code      : Instr_Vectors.Vector;
   Labels    : Natural_Vectors.Vector;
   Reg_Count : Natural := 0;
   Self_Fn   : Type_Id := No_Type;
   Self_Params : List_Id;

   function New_Reg return Natural is
   begin
      Reg_Count := Reg_Count + 1;
      return Reg_Count;
   end New_Reg;

   function New_Label return Natural is
   begin
      Labels.Append (0);
      return Labels.Last_Index;
   end New_Label;

   procedure Place_Label (L : Natural) is
   begin
      Labels.Replace_Element (L, Code.Last_Index + 1);
   end Place_Label;

   procedure Emit (I : Instr) is
   begin
      Code.Append (I);
   end Emit;

   ---------------------------------------------------------------------
   --  낮추기

   Scope_Up      : Natural_Vectors.Vector;
   Current_Scope : Natural := 0;
   Next_Order    : Natural := 0;
   Let_Object    : Natural := 0;
   Sym_Objects   : Nat_Maps.Map;

   --  break, continue, express가 겨누는 구성. Dst는 값을 받는 레지스터,
   --  Cont는 continue가 갈 곳(0이면 Head).
   type Loop_Entry is record
      Node        : Node_Id;
      Head, Exits : Natural;
      Dst, Cont   : Natural := 0;
   end record;
   package Loop_Vectors is new Ada.Containers.Vectors (Positive, Loop_Entry);
   Loops     : Loop_Vectors.Vector;
   End_Label : Natural := 0;

   procedure Push_Scope is
   begin
      Scope_Up.Append (Current_Scope);
      Current_Scope := Scope_Up.Last_Index;
   end Push_Scope;

   procedure Pop_Scope is
   begin
      Current_Scope := Scope_Up (Current_Scope);
   end Pop_Scope;

   function Object_Of (Sym : Natural; Param : Natural := 0) return Positive is
   begin
      if not Sym_Objects.Contains (Sym) then
         Next_Order := Next_Order + 1;
         Sym_Objects.Insert
           (Sym, New_Obj ((Kind => (if Symbols."="
                                         (Symbols.Get (Symbols.Symbol_Id
                                                         (Sym)).Kind,
                                          Symbols.Sym_Static)
                                    then O_Permanent else O_Local),
                           Sym => Sym,
                           Scope => Current_Scope, Order => Next_Order,
                           Param => Param,
                           Ty => Resolve (Type_Id (Symbols.Get
                                            (Symbols.Symbol_Id (Sym)).Ty)),
                           others => <>)));
      end if;
      return Sym_Objects (Sym);
   end Object_Of;

   function New_Temp (T : Type_Id) return Positive is
   begin
      Next_Order := Next_Order + 1;
      return New_Obj ((Kind => O_Local, Scope => Current_Scope,
                       Order => Next_Order, Temp => True,
                       Extended_To => Let_Object, Ty => T, others => <>));
   end New_Temp;

   function Lower (N : Node_Id) return Natural;
   procedure Lower_Stmt (N : Node_Id);
   function Lower_Branching (N : Node_Id) return Natural;
   function Lower_Loop (N : Node_Id) return Natural;

   function Is_Binding (N : Node_Id) return Boolean is
     (Get (N).Sym /= 0
      and then Symbols.Get (Symbols.Symbol_Id (Get (N).Sym)).Kind
               in Symbols.Sym_Local | Symbols.Sym_Param
                | Symbols.Sym_Static);

   function Lower_Place (N : Node_Id) return Place is
      R : constant Node := Get (N);
   begin
      case R.Kind is
         when N_Name =>
            if Is_Binding (N) then
               return (Root_Place, Object_Of (R.Sym), 0, Empty_Path);
            end if;
            return (Value_Place, 0, 0, Empty_Path);
         when N_Field =>
            if R.Sym /= 0 then
               if Kind (Type_Of (R.A)) = Ty_Ref then
                  return (Through_Place, 0, Lower (R.A),
                          Natural_Vectors.To_Vector (R.Sym, 1));
               end if;
               declare
                  P : Place := Lower_Place (R.A);
               begin
                  P.At_P.Append (R.Sym);
                  return P;
               end;
            end if;
         when N_Unary =>
            if R.Op = P_Star then
               return (Through_Place, 0, Lower (R.A), Empty_Path);
            end if;
         when others =>
            null;
      end case;
      return (Value_Place, 0, Lower (N), Empty_Path);
   end Lower_Place;

   --  객체 식의 값을 읽는다
   function Load_Place (P : Place; T : Type_Id; At_Node : Node_Id)
                        return Natural
   is
      Dst : constant Natural := (if Holds_Refs (T) then New_Reg else 0);
      Transfer : constant Boolean :=
        Kind (T) not in Ty_Void | Ty_Never | Ty_Error
        and then not Is_Copyable (T);
   begin
      case P.Kind is
         when Value_Place =>
            if P.At_P.Is_Empty or else P.Reg = 0 or else Dst = 0 then
               return (if P.At_P.Is_Empty then P.Reg else 0);
            end if;
            Emit ((Op => Op_Project, Node => At_Node, Dst => Dst,
                   Src => P.Reg, P => P, Ty => T, others => <>));
         when Root_Place =>
            if Dst = 0 and then not Transfer then
               return 0;
            end if;
            Emit ((Op => Op_Load, Node => At_Node, Dst => Dst, P => P,
                   Ty => T, Transfer => Transfer, others => <>));
         when Through_Place =>
            Emit ((Op => Op_Load, Node => At_Node, Dst => Dst, P => P,
                   Ty => T, Transfer => Transfer, others => <>));
      end case;
      return Dst;
   end Load_Place;

   function Derive (Src : Natural; T : Type_Id; At_Node : Node_Id)
                    return Natural
   is
      Dst : constant Natural := New_Reg;
   begin
      Emit ((Op => Op_Derive, Node => At_Node, Dst => Dst, Src => Src,
             Ty => T, others => <>));
      return Dst;
   end Derive;

   procedure Use_Reg (V : Natural; At_Node : Node_Id) is
   begin
      if V /= 0 then
         Emit ((Op => Op_Use, Node => At_Node, Src => V, others => <>));
      end if;
   end Use_Reg;

   --  참조 만들기 (§6.4.4)
   function Lower_Creation (N : Node_Id) return Natural is
      R : constant Node := Get (N);
      T : constant Type_Id := Type_Of (N);
   begin
      if Kind (R.A) = N_Unary and then Get (R.A).Op = P_Star then
         --  재참조 (§8.2.3)
         declare
            V : constant Natural := Lower (Get (R.A).A);
         begin
            if R.Op = P_Percent or else V = 0 then
               Use_Reg (V, N);
               return 0;
            end if;
            return Derive (V, T, N);
         end;
      end if;

      declare
         P : Place := Lower_Place (R.A);
      begin
         if R.Op = P_Percent then
            --  비관리 참조는 아무것에서도 파생되지 않는다
            if P.Kind = Through_Place then
               Use_Reg (P.Reg, N);
            end if;
            return 0;
         end if;
         if P.Kind = Value_Place then
            --  값 식: 그 값을 담은 임시 객체 (§2.2.6)
            declare
               Temp : constant Positive := New_Temp (Type_Of (R.A));
               V    : constant Natural :=
                 (if P.At_P.Is_Empty then P.Reg
                  else Load_Place (P, Type_Of (R.A), N));
            begin
               Emit ((Op => Op_Store, Node => N,
                      P => (Root_Place, Temp, 0, Empty_Path),
                      Src => V, Ty => Type_Of (R.A), others => <>));
               P := (Root_Place, Temp, 0, Empty_Path);
            end;
         end if;
         declare
            Dst : constant Natural := New_Reg;
         begin
            Emit ((Op => Op_Create, Node => N, Dst => Dst, P => P, Ty => T,
                   others => <>));
            return Dst;
         end;
      end;
   end Lower_Creation;

   procedure Lower_Assign (N : Node_Id) is
      R      : constant Node := Get (N);
      Target : constant Place := Lower_Place (R.A);
      V      : constant Natural := Lower (R.B);
   begin
      if Target.Kind /= Value_Place then
         Emit ((Op => Op_Store, Node => N, P => Target, Src => V,
                Ty => Type_Of (R.A), others => <>));
      end if;
   end Lower_Assign;

   --  구성식 항목의 경로
   function Item_Step (N : Node_Id; I : Positive) return Natural is
      R  : constant Node := Get (N);
      It : constant Node_Id := Item (R.List, I);
      Index : constant Positive :=
        (if Kind (It) = N_Field_Init then Get (It).Sym else I);
   begin
      if R.Kind = N_Anon then
         return Index;
      elsif Kind (Type_Of (N)) = Ty_Verdict then
         return 1000 * R.Sym + 1;
      elsif R.Sym /= 0 then
         return 1000 * R.Sym + Index;
      end if;
      return Index;
   end Item_Step;

   --  contract의 성공 쪽 변형
   function Success_Variant (T : Type_Id) return Positive is
   begin
      if Kind (T) = Ty_Verdict then
         return 1;
      end if;
      declare
         C : constant Composite_Info := Info (T);
      begin
         for I in C.Variants.First_Index .. C.Variants.Last_Index loop
            if C.Variants (I).Wild = C.Inverted then
               return I;
            end if;
         end loop;
      end;
      return 1;
   end Success_Variant;

   --  바인딩 Sym에 값 V(타입 T)를 넣는다
   procedure Bind_Value (Sym : Natural; V : Natural; T : Type_Id;
                         At_Node : Node_Id) is
   begin
      if Sym = 0 then
         return;
      end if;
      Emit ((Op => Op_Store, Node => At_Node,
             P => (Root_Place, Object_Of (Sym), 0, Empty_Path), Src => V,
             Ty => T, others => <>));
   end Bind_Value;

   function Project (V : Natural; S : Natural; T : Type_Id;
                     At_Node : Node_Id) return Natural is
   begin
      if V = 0 or else not Holds_Refs (T) then
         return 0;
      end if;
      declare
         Dst : constant Natural := New_Reg;
      begin
         Emit ((Op => Op_Project, Node => At_Node, Dst => Dst, Src => V,
                P => (Value_Place, 0, V, Natural_Vectors.To_Vector (S, 1)),
                Ty => T, others => <>));
         return Dst;
      end;
   end Project;

   --  패턴을 값 V(타입 T)에 적용한다: 바인딩을 채우고, 참조 투명성은
   --  참조를 거쳐 적재한다 (§4.11.1)
   procedure Lower_Pattern (P : Node_Id; V0 : Natural; T0 : Type_Id) is
      R : constant Node := (if P = No_Node then (others => <>) else Get (P));
      V : Natural := V0;
      T : Type_Id := T0;
   begin
      if P = No_Node then
         return;
      end if;
      if R.Flags (F_Transparent) and then Kind (T0) = Ty_Ref then
         T := Type_Of (P);
         V := (if V0 = 0 then 0
               else Load_Place ((Through_Place, 0, V0, Empty_Path), T, P));
      end if;
      case R.Kind is
         when N_Pat_Ident =>
            Bind_Value (R.Sym, V, T, P);
         when N_Pat_Bind =>
            Bind_Value (R.Sym, V, T, P);
            Lower_Pattern (R.P, V, T);
         when N_Pat_Or =>
            declare
               Other : constant Natural := New_Label;
               Done  : constant Natural := New_Label;
            begin
               Emit ((Op => Op_Branch, Node => P, Target => Other,
                      others => <>));
               Lower_Pattern (R.A, V, T);
               Emit ((Op => Op_Jump, Node => P, Target => Done,
                      others => <>));
               Place_Label (Other);
               Lower_Pattern (R.B, V, T);
               Place_Label (Done);
            end;
         when N_Pat_Anon =>
            for I in 1 .. R.List.Count loop
               declare
                  FT : constant Type_Id := Step_Type (T, I);
               begin
                  Lower_Pattern (Item (R.List, I), Project (V, I, FT, P), FT);
               end;
            end loop;
         when N_Pat_Slice =>
            --  배열이면 원소 경로로, slice 참조면 그 참조를 거친 원소로
            declare
               ET    : constant Type_Id := Get (T).Target;
               Rest  : Natural := 0;
            begin
               for I in 1 .. R.List.Count loop
                  if Kind (Item (R.List, I)) = N_Pat_Rest then
                     Rest := I;
                  end if;
               end loop;
               if Kind (T) = Ty_Slice and then Holds_Refs (ET) then
                  Diagnostics.Unimplemented
                    (R.Pos, "chain rules of slice patterns over references"
                     & " (§7.4.2, §8.1.1)");
                  return;
               end if;
               for I in 1 .. R.List.Count loop
                  if I /= Rest then
                     declare
                        Pos : constant Natural :=
                          (if Rest = 0 or else I < Rest then I
                           else Get (T).Length - (R.List.Count - I));
                     begin
                        Lower_Pattern
                          (Item (R.List, I),
                           (if Kind (T) = Ty_Array
                            then Project (V, Elem_Base + Pos, ET, P) else 0),
                           ET);
                     end;
                  end if;
               end loop;
            end;
         when N_Pat_Composite =>
            declare
               Base : constant Natural :=
                 (if Kind (T) = Ty_Verdict or else R.Sym /= 0
                  then 1000 * R.Sym else 0);
            begin
               for I in 1 .. R.List.Count loop
                  declare
                     It    : constant Node_Id := Item (R.List, I);
                     Index : constant Positive :=
                       (if R.Flags (F_Named) then Get (It).Index else I);
                     FT    : constant Type_Id := Step_Type (T, Base + Index);
                     FV    : constant Natural :=
                       Project (V, Base + Index, FT, P);
                  begin
                     if R.Flags (F_Named) then
                        if Get (It).Flags (F_Bind) then
                           Bind_Value (Get (It).Sym, FV, FT, It);
                        end if;
                        Lower_Pattern (Get (It).P, FV, FT);
                     else
                        Lower_Pattern (It, FV, FT);
                     end if;
                  end;
               end loop;
            end;
         when others =>
            null;
      end case;
   end Lower_Pattern;

   function Lower_Value (N : Node_Id) return Natural is
      R : constant Node := Get (N);
      T : constant Type_Id := Type_Of (N);
   begin
      case R.Kind is
         when N_Int_Lit | N_Char_Lit | N_Float_Lit | N_Wild_Construct
            | N_Unwritten =>
            return 0;

         when N_String_Lit =>
            declare
               Dst : constant Natural := New_Reg;
               Obj : constant Positive :=
                 New_Obj ((Kind => O_Literal, Ty => Get (T).Target,
                           others => <>));
            begin
               Emit ((Op => Op_Literal, Node => N, Dst => Dst, Obj => Obj,
                      Ty => T, others => <>));
               return Dst;
            end;

         when N_Name | N_Field =>
            if R.Kind = N_Field and then R.Sym = 0 then
               --  투영 (.ptr, .len): 비관리 참조나 정수
               declare
                  P : constant Place := Lower_Place (R.A);
               begin
                  if P.Kind = Through_Place then
                     Use_Reg (P.Reg, N);
                  end if;
               end;
               return 0;
            end if;
            return Load_Place (Lower_Place (N), T, N);

         when N_Unary =>
            case R.Op is
               when P_Star =>
                  return Load_Place (Lower_Place (N), T, N);
               when P_Amp | P_Dollar | P_Percent =>
                  return Lower_Creation (N);
               when P_Bang =>
                  declare
                     V : constant Natural := Lower (R.A);
                  begin
                     if V = 0 or else not Holds_Refs (T) then
                        return 0;
                     end if;
                     declare
                        Dst : constant Natural := New_Reg;
                     begin
                        Emit ((Op => Op_Swap, Node => N, Dst => Dst,
                               Src => V, Ty => T, others => <>));
                        return Dst;
                     end;
                  end;
               when others =>
                  declare
                     Ignored : constant Natural := Lower (R.A);
                  begin
                     return 0;
                  end;
            end case;

         when N_Binary =>
            if R.Op in K_And | K_Or then
               declare
                  Skip    : constant Natural := New_Label;
                  Ignored : Natural := Lower (R.A);
               begin
                  Emit ((Op => Op_Branch, Node => N, Target => Skip,
                         others => <>));
                  Ignored := Lower (R.B);
                  Place_Label (Skip);
               end;
            else
               declare
                  A : constant Natural := Lower (R.A);
                  B : constant Natural := Lower (R.B);
               begin
                  Use_Reg (A, N);
                  Use_Reg (B, N);
               end;
            end if;
            return 0;

         when N_Assign =>
            Lower_Assign (N);
            return 0;

         when N_Fence | N_Trap | N_Intrinsic =>
            return 0;

         when N_Instruct =>
            --  in은 값의 사용, out은 바인딩에 참조 없는 값의 저장 (§6.12)
            for I in 1 .. R.List.Count loop
               declare
                  IR : constant Node := Get (Item (R.List, I));
               begin
                  if IR.A /= No_Node then
                     declare
                        V : constant Natural := Lower (IR.A);
                     begin
                        if V /= 0 then
                           Use_Reg (V, N);
                        end if;
                     end;
                  end if;
                  if IR.B /= No_Node then
                     Emit ((Op => Op_Store, Node => N,
                            P => Lower_Place (IR.B), Src => 0,
                            Ty => Type_Of (IR.B), others => <>));
                  end if;
               end;
            end loop;
            return 0;

         when N_Cas =>
            --  joint access: 대상을 거친 적재와 저장 (§8.6). 값은 참조를
            --  담지 않는다 (검사가 보장한다).
            declare
               Target : constant Place :=
                 (Through_Place, 0, Lower (R.A), Empty_Path);
               X      : constant Natural := Lower (R.B);
               Y      : constant Natural := Lower (R.C);
               Ignored : constant Natural :=
                 Load_Place (Target, Get (Type_Of (R.A)).Target, N);
            begin
               if X /= 0 then
                  Use_Reg (X, N);
               end if;
               Emit ((Op => Op_Store, Node => N, P => Target, Src => Y,
                      Ty => Get (Type_Of (R.A)).Target,
                      others => <>));
               return 0;
            end;

         when N_Cast =>
            if R.Flags (F_Reinterpret) and then Holds_Refs (T) then
               Diagnostics.Unimplemented
                 (R.Pos, "chain rules of references made by reinterpretation"
                  & " (§6.9.8, §8.1.1)");
               return 0;
            end if;
            declare
               V : constant Natural := Lower (R.A);
            begin
               if V = 0 then
                  return 0;
               elsif Managed_Ref (T) then
                  return Derive (V, T, N);
               end if;
               --  비관리 참조나 정수로: 캐스트의 바탕으로 쓰인다
               Use_Reg (V, N);
               return 0;
            end;

         when N_Call =>
            declare
               Args : Natural_Vectors.Vector;
               Dst  : constant Natural :=
                 (if Holds_Refs (T) then New_Reg else 0);
            begin
               for I in 1 .. R.List.Count loop
                  Args.Append (Lower (Item (R.List, I)));
               end loop;
               Emit ((Op => Op_Call, Node => N, Dst => Dst, Srcs => Args,
                      Fn => Type_Of (R.A), Ty => T, others => <>));
               return Dst;
            end;

         when N_Array_Con | N_Repeat =>
            declare
               Srcs     : Natural_Vectors.Vector;
               Prefixes : Path_Vectors.Vector;
               Len      : constant Natural := Get (T).Length;
               One      : constant Natural :=
                 (if R.Kind = N_Repeat then Lower (R.A) else 0);
            begin
               for I in 1 .. Len loop
                  declare
                     V : constant Natural :=
                       (if R.Kind = N_Repeat then One
                        else Lower (Item (R.List, I)));
                  begin
                     if V /= 0 and then I <= Max_Elements then
                        Srcs.Append (V);
                        Prefixes.Append
                          (Natural_Vectors.To_Vector (Elem_Base + I, 1));
                     end if;
                  end;
               end loop;
               if Srcs.Is_Empty or else not Holds_Refs (T) then
                  return 0;
               elsif Len > Max_Elements then
                  Diagnostics.Unimplemented
                    (R.Pos, "chain rules of arrays of more than"
                     & Max_Elements'Image & " elements that hold references"
                     & " (§8.1.1)");
                  return 0;
               end if;
               declare
                  Dst : constant Natural := New_Reg;
               begin
                  Emit ((Op => Op_Compose, Node => N, Dst => Dst,
                         Srcs => Srcs, Prefixes => Prefixes, Ty => T,
                         others => <>));
                  return Dst;
               end;
            end;

         when N_Construct | N_Anon =>
            declare
               Srcs     : Natural_Vectors.Vector;
               Prefixes : Path_Vectors.Vector;
            begin
               for I in 1 .. R.List.Count loop
                  declare
                     It : constant Node_Id := Item (R.List, I);
                     V  : constant Natural :=
                       Lower (if Kind (It) = N_Field_Init then Get (It).A
                              else It);
                  begin
                     if V /= 0 then
                        Srcs.Append (V);
                        Prefixes.Append
                          (Natural_Vectors.To_Vector (Item_Step (N, I), 1));
                     end if;
                  end;
               end loop;
               if Srcs.Is_Empty or else not Holds_Refs (T) then
                  return 0;
               end if;
               declare
                  Dst : constant Natural := New_Reg;
               begin
                  Emit ((Op => Op_Compose, Node => N, Dst => Dst,
                         Srcs => Srcs, Prefixes => Prefixes, Ty => T,
                         others => <>));
                  return Dst;
               end;
            end;

         when N_If | N_Match =>
            return Lower_Branching (N);

         when N_While | N_Loop =>
            return Lower_Loop (N);

         when N_Const_Block =>
            --  번역 시점에 평가한 값: 참조를 담지 않는다 (§6.11)
            return 0;

         when N_Eval_Cond =>
            --  어느 갈래를 고를지는 기계가 정한다: 둘 다 가능한 선택
            declare
               Dst    : constant Natural :=
                 (if Holds_Refs (T) then New_Reg else 0);
               Else_L : constant Natural := New_Label;
               Done_L : constant Natural := New_Label;

               procedure Arm (E : Node_Id) is
                  X : Natural;
               begin
                  if E = No_Node then
                     return;
                  end if;
                  X := Lower (E);
                  if Dst /= 0 and then X /= 0 then
                     Emit ((Op => Op_Move, Node => E, Dst => Dst, Src => X,
                            others => <>));
                  end if;
               end Arm;
            begin
               Emit ((Op => Op_Branch, Node => N, Target => Else_L,
                      others => <>));
               Arm (R.B);
               Emit ((Op => Op_Jump, Node => N, Target => Done_L,
                      others => <>));
               Place_Label (Else_L);
               Arm (R.C);
               Place_Label (Done_L);
               return Dst;
            end;

         when N_Block =>
            if R.Flags (F_Target) then
               --  express가 겨누는 블록 (§7.8)
               declare
                  Dst   : constant Natural :=
                    (if Holds_Refs (T) then New_Reg else 0);
                  Exits : constant Natural := New_Label;
               begin
                  Loops.Append (Loop_Entry'(N, 0, Exits, Dst, 0));
                  Lower_Stmt (N);
                  Loops.Delete_Last;
                  Place_Label (Exits);
                  return Dst;
               end;
            end if;
            Lower_Stmt (N);
            return 0;

         when others =>
            Lower_Stmt (N);
            return 0;
      end case;
   end Lower_Value;

   --  if, if let, match: 갈래마다 패턴의 바인딩을 채운다. 값을 내면
   --  그 레지스터를, 아니면 0을 돌려준다.
   function Lower_Branching (N : Node_Id) return Natural is
      R      : constant Node := Get (N);
      T      : constant Type_Id := Type_Of (N);
      Dst    : constant Natural := (if Holds_Refs (T) then New_Reg else 0);
      Done_L : constant Natural := New_Label;
      ST     : constant Type_Id := Type_Of (R.A);
      V      : constant Natural := Lower (R.A);

      procedure Arm (E : Node_Id) is
         X : Natural;
      begin
         if E = No_Node then
            return;
         end if;
         X := Lower (E);
         if Dst /= 0 and then X /= 0 then
            Emit ((Op => Op_Move, Node => E, Dst => Dst, Src => X,
                   others => <>));
         end if;
      end Arm;
   begin
      if R.Flags (F_Target) then
         Loops.Append (Loop_Entry'(N, 0, Done_L, Dst, 0));
      end if;
      if R.Kind = N_Match then
         for I in 1 .. R.List.Count loop
            declare
               Alt    : constant Node := Get (Item (R.List, I));
               Next_L : constant Natural := New_Label;
            begin
               if I < R.List.Count or else Alt.A /= No_Node then
                  Emit ((Op => Op_Branch, Node => N, Target => Next_L,
                         others => <>));
               end if;
               Lower_Pattern (Alt.P, V, ST);
               if Alt.A /= No_Node then
                  declare
                     Ignored : constant Natural := Lower (Alt.A);
                  begin
                     Emit ((Op => Op_Branch, Node => N, Target => Next_L,
                            others => <>));
                  end;
               end if;
               Arm (Alt.B);
               Emit ((Op => Op_Jump, Node => N, Target => Done_L,
                      others => <>));
               Place_Label (Next_L);
            end;
         end loop;
      else
         declare
            Else_L : constant Natural := New_Label;
         begin
            Emit ((Op => Op_Branch, Node => N, Target => Else_L,
                   others => <>));
            if R.Flags (F_Let) then
               Lower_Pattern (R.P, V, ST);
            elsif R.P /= No_Node and then Is_Contract (ST) then
               declare
                  S : constant Positive := Success_Variant (ST);
                  PT : constant Type_Id := Step_Type (ST, 1000 * S + 1);
               begin
                  Bind_Value (Get (R.P).Sym,
                              Project (V, 1000 * S + 1, PT, N), PT, R.P);
               end;
            end if;
            Arm (R.B);
            Emit ((Op => Op_Jump, Node => N, Target => Done_L,
                   others => <>));
            Place_Label (Else_L);
            if R.D /= No_Node then
               if R.Flags (F_Let) then
                  Bind_Value (Get (R.D).Sym, V, ST, R.D);
               elsif Is_Contract (ST) then
                  declare
                     S  : constant Positive :=
                       (if Kind (ST) = Ty_Verdict then 2
                        else 3 - Success_Variant (ST));
                     PT : constant Type_Id := Step_Type (ST, 1000 * S + 1);
                  begin
                     Bind_Value (Get (R.D).Sym,
                                 Project (V, 1000 * S + 1, PT, N), PT, R.D);
                  end;
               end if;
            end if;
            Arm (R.C);
         end;
      end if;
      if R.Flags (F_Target) then
         Loops.Delete_Last;
      end if;
      Place_Label (Done_L);
      return Dst;
   end Lower_Branching;

   --  while과 loop (§7.5): 값을 내면 그 레지스터를 돌려준다
   function Lower_Loop (N : Node_Id) return Natural is
      R      : constant Node := Get (N);
      T      : constant Type_Id := Type_Of (N);
      Dst    : constant Natural :=
        (if Holds_Refs (T) then New_Reg else 0);
      Head   : constant Natural := New_Label;
      Exits  : constant Natural := New_Label;
      Cont   : constant Natural :=
        (if R.Kind = N_While and then R.List.Count > 0 then New_Label
         else 0);
      Else_L : constant Natural :=
        (if R.Kind = N_While and then R.C /= No_Node then New_Label
         else Exits);
      V      : Natural := 0;
      ST     : Type_Id := No_Type;
   begin
      Place_Label (Head);
      Loops.Append (Loop_Entry'(N, Head, Exits, Dst, Cont));
      if R.Kind = N_While then
         V := Lower (R.A);
         ST := Type_Of (R.A);
         Emit ((Op => Op_Branch, Node => N, Target => Else_L,
                others => <>));
         if R.Flags (F_Let) then
            Lower_Pattern (R.P, V, ST);
         elsif R.P /= No_Node and then Is_Contract (ST) then
            declare
               S  : constant Positive := Success_Variant (ST);
               PT : constant Type_Id := Step_Type (ST, 1000 * S + 1);
            begin
               Bind_Value (Get (R.P).Sym,
                           Project (V, 1000 * S + 1, PT, N), PT, R.P);
            end;
         end if;
         Lower_Stmt (R.B);
         if Cont /= 0 then
            --  continuation 안의 continue는 조건식으로 간다
            Place_Label (Cont);
            declare
               E : Loop_Entry := Loops.Last_Element;
            begin
               E.Cont := 0;
               Loops.Replace_Element (Loops.Last_Index, E);
            end;
            Lower_Stmt (Item (R.List, 1));
         end if;
      else
         Lower_Stmt (R.A);
      end if;
      Emit ((Op => Op_Jump, Node => N, Target => Head, others => <>));
      Loops.Delete_Last;
      if Else_L /= Exits then
         Place_Label (Else_L);
         if R.D /= No_Node then
            if R.Flags (F_Let) then
               Bind_Value (Get (R.D).Sym, V, ST, R.D);
            elsif Is_Contract (ST) then
               declare
                  S  : constant Positive :=
                    (if Kind (ST) = Ty_Verdict then 2
                     else 3 - Success_Variant (ST));
                  PT : constant Type_Id := Step_Type (ST, 1000 * S + 1);
               begin
                  Bind_Value (Get (R.D).Sym,
                              Project (V, 1000 * S + 1, PT, N), PT, R.D);
               end;
            end if;
         end if;
         declare
            X : constant Natural := Lower (R.C);
         begin
            if Dst /= 0 and then X /= 0 then
               Emit ((Op => Op_Move, Node => R.C, Dst => Dst, Src => X,
                      others => <>));
            end if;
         end;
      end if;
      Place_Label (Exits);
      return Dst;
   end Lower_Loop;

   function Lower (N : Node_Id) return Natural is
      V : constant Natural := Lower_Value (N);
      D : constant Type_Id := Type_Id (Check.Decayed (N));
   begin
      if D /= No_Type and then V /= 0 then
         if Managed_Ref (D) then
            --  decay는 새 참조를 만든다 (§8.2.3)
            return Derive (V, D, N);
         end if;
         Use_Reg (V, N);
         return 0;
      end if;
      return V;
   end Lower;

   procedure Lower_Stmt (N : Node_Id) is
      R : constant Node := Get (N);
   begin
      case R.Kind is
         when N_Block =>
            Push_Scope;
            for I in 1 .. R.List.Count loop
               Lower_Stmt (Item (R.List, I));
            end loop;
            Pop_Scope;

         when N_Let =>
            if R.P /= No_Node and then R.B = No_Node then
               return;   --  패턴으로 미룬 초기화: 대입이 값을 준다 (§4.3)
            elsif R.P /= No_Node then
               declare
                  V      : constant Natural := Lower (R.B);
                  T      : constant Type_Id := Type_Of (N);
                  Else_L : constant Natural := New_Label;
                  Done_L : constant Natural := New_Label;
               begin
                  if R.C /= No_Node then
                     Emit ((Op => Op_Branch, Node => N, Target => Else_L,
                            others => <>));
                  end if;
                  Lower_Pattern (R.P, V, T);
                  if R.C /= No_Node then
                     Emit ((Op => Op_Jump, Node => N, Target => Done_L,
                            others => <>));
                     Place_Label (Else_L);
                     if R.D /= No_Node then
                        Bind_Value (Get (R.D).Sym, V, T, R.D);
                     end if;
                     Lower_Stmt (R.C);
                     Place_Label (Done_L);
                  end if;
               end;
               return;
            end if;
            declare
               Obj   : constant Positive := Object_Of (R.Sym);
               Saved : constant Natural := Let_Object;
               V     : Natural;
            begin
               if R.B = No_Node then
                  return;
               end if;
               Let_Object := Obj;
               V := Lower (R.B);
               Let_Object := Saved;
               Emit ((Op => Op_Store, Node => N,
                      P => (Root_Place, Obj, 0, Empty_Path), Src => V,
                      Ty => Type_Of (N), others => <>));
            end;

         when N_Airside =>
            Lower_Stmt (R.A);

         when N_If | N_Match =>
            declare
               Ignored : constant Natural := Lower_Branching (N);
            begin
               null;
            end;

         when N_While | N_Loop =>
            declare
               Ignored : constant Natural := Lower_Loop (N);
            begin
               null;
            end;

         when N_Break | N_Continue | N_Express =>
            declare
               X : constant Natural :=
                 (if R.A = No_Node then 0 else Lower (R.A));
            begin
               for L of reverse Loops loop
                  if L.Node = Node_Id (R.Sym) then
                     if L.Dst /= 0 and then X /= 0 then
                        Emit ((Op => Op_Move, Node => N, Dst => L.Dst,
                               Src => X, others => <>));
                     end if;
                     Emit ((Op => Op_Jump, Node => N,
                            Target => (if R.Kind /= N_Continue then L.Exits
                                       elsif L.Cont /= 0 then L.Cont
                                       else L.Head),
                            others => <>));
                     exit;
                  end if;
               end loop;
            end;

         when N_Return =>
            declare
               V : constant Natural :=
                 (if R.A = No_Node then 0 else Lower (R.A));
            begin
               if V /= 0 then
                  Emit ((Op => Op_Return, Node => N, Src => V,
                         Ty => (if R.A = No_Node then No_Type
                                else Type_Of (R.A)),
                         others => <>));
               end if;
               Emit ((Op => Op_Jump, Node => N, Target => End_Label,
                      others => <>));
            end;

         when others =>
            declare
               Ignored : constant Natural := Lower_Value (N);
            begin
               null;
            end;
      end case;
   end Lower_Stmt;

   ---------------------------------------------------------------------
   --  참조의 이름 (방문마다 다른 참조, §8.1.1)
   --
   --  참조의 이름은 그것을 만든 것과 세대로 정한다. 세대 0은 그 지점의
   --  이번 방문, 1은 직전 방문, 2는 그보다 이른 방문 전부다.

   package Key_Maps is new Ada.Containers.Ordered_Maps
     (Unbounded_String, Positive);
   Keys     : Key_Maps.Map;
   Key_Base : Natural_Vectors.Vector;   --  참조 → 세대 없는 이름의 번호
   Key_Gen  : Natural_Vectors.Vector;
   Key_Site : Natural_Vectors.Vector;   --  만든 명령 (자리면 0)
   Bases    : Key_Maps.Map;
   Base_Ids : Natural_Vectors.Vector;   --  (이름 번호, 세대) → 참조, 3씩

   function Ref_Id (Base : String; Gen : Natural; Site : Natural)
                    return Positive
   is
      B : Positive;
   begin
      if not Bases.Contains (To_Unbounded_String (Base)) then
         Bases.Insert (To_Unbounded_String (Base),
                       Natural (Bases.Length) + 1);
         for G in 0 .. 2 loop
            Key_Base.Append (Natural (Bases.Length));
            Key_Gen.Append (G);
            Key_Site.Append (Site);
            Base_Ids.Append (Key_Base.Last_Index);
         end loop;
      end if;
      B := Bases (To_Unbounded_String (Base));
      return Base_Ids ((B - 1) * 3 + Gen + 1);
   end Ref_Id;

   function Older (R : Positive) return Positive is
     (Base_Ids ((Key_Base (R) - 1) * 3 + Natural'Min (Key_Gen (R) + 1, 2)
                + 1));

   ---------------------------------------------------------------------
   --  세계

   --  stem: 0은 local, 1은 static, 2 + 256·(매개변수 - 1) + k는 p.k
   Stem_Local  : constant := 0;
   Stem_Static : constant := 1;
   function Stem_Layer (P : Positive; K : Natural) return Natural is
     (2 + 256 * (P - 1) + Natural'Min (K, 255));

   function Shift (S : Natural_Sets.Set) return Natural_Sets.Set is
      R : Natural_Sets.Set;
   begin
      for X of S loop
         R.Include (if X >= 2 then X + 1 else X);
      end loop;
      return R;
   end Shift;

   type Ref_Info is record
      Ty        : Type_Id := No_Type;
      Excl      : Boolean := False;
      Mut       : Boolean := False;
      Chained   : Boolean := False;
      Position  : Boolean := False;
      Stems     : Natural_Sets.Set;
      Des       : Natural_Sets.Set;
      Parents   : Natural_Sets.Set;
      Born      : Node_Id := No_Node;
      Merged    : Boolean := False;   --  여러 방문을 합쳤다
      --  합친 참조의 방문들이 저마다 직전 방문에서 파생된 사슬인가. 그러면
      --  가장 새 방문에서 파생된 참조는 모든 방문에서 파생되었다.
      Chain     : Boolean := True;
      --  어느 방문에서인지 모르는 파생 (합친 참조로 가는 링크)
      Weak      : Natural_Sets.Set;
   end record;
   package Info_Maps is new Ada.Containers.Ordered_Maps (Positive, Ref_Info);
   use type Info_Maps.Map;

   type Leaf is record
      At_P : Path;
      Ref  : Natural := 0;   --  0이면 unchained
   end record;
   package Value_Vectors is new Ada.Containers.Vectors (Positive, Leaf);
   use type Value_Vectors.Vector;
   subtype Value is Value_Vectors.Vector;
   package Value_Maps is new Ada.Containers.Ordered_Maps
     (Natural, Value);
   use type Value_Maps.Map;

   type Suspect is record
      E      : Positive;
      At_N   : Node_Id;
      Unsure : Boolean;
      Invoke : Boolean;
   end record;
   package Suspect_Vectors is new Ada.Containers.Vectors (Positive, Suspect);
   use type Suspect_Vectors.Vector;

   type World is record
      Refs        : Info_Maps.Map;
      Kept        : Nat_Maps.Map;      --  객체 → 지키는 참조 (없으면 처음값)
      Rf          : Nat_Maps.Map;      --  참조 → 이 선택에서의 referent
      Regs        : Value_Maps.Map;
      Suspects    : Suspect_Vectors.Vector;
      Leaked      : Natural_Sets.Set;
      Static_Made : Natural_Sets.Set;
      Leaked_Teth : Natural_Sets.Set;  --  static에서 만든 참조가 가리킬
                                       --  수 있게 된 tethered object
   end record;
   package World_Vectors is new Ada.Containers.Vectors (Positive, World);

   Unchained : constant := 0;

   function Info (W : World; R : Natural) return Ref_Info is
     (if R /= 0 and then W.Refs.Contains (R) then W.Refs (R)
      else (others => <>));

   function Is_Chained (W : World; R : Natural) return Boolean is
     (R /= 0 and then W.Refs.Contains (R) and then W.Refs (R).Chained);

   --  B ⊑ E: Yes, No, 또는 합친 참조를 거쳐서만 (Maybe)
   type Tri is (No, Maybe, Yes);

   function Derived (W : World; B, E : Natural) return Tri is
      Seen, Seen_Unsure : Natural_Sets.Set;
      Best  : Tri := No;

      procedure Walk (X : Natural; Unsure : Boolean) is
         I : Ref_Info;
      begin
         if X = 0 or else Best = Yes then
            return;
         elsif X = E then
            Best := (if Unsure
                       or else (Info (W, E).Merged
                                and then not Info (W, E).Chain)
                     then Tri'Max (Best, Maybe) else Yes);
            return;
         elsif Seen.Contains (X)
           or else (Unsure and then Seen_Unsure.Contains (X))
         then
            return;
         end if;
         if Unsure then
            Seen_Unsure.Insert (X);
         else
            Seen.Insert (X);
         end if;
         I := Info (W, X);
         for P of I.Parents loop
            Walk (P, Unsure or else (I.Merged and then not I.Chain));
         end loop;
         for P of I.Weak loop
            Walk (P, True);
         end loop;
      end Walk;
   begin
      if B = 0 or else E = 0 then
         return No;
      end if;
      Walk (B, False);
      return Best;
   end Derived;

   --  참조 From을 To로 바꿔 쓴다 (다음 세대로 밀 때). To가 이미 있으면
   --  둘을 합친다.
   procedure Rename (W : in out World; From, To : Positive) is
      Merging  : constant Boolean := W.Refs.Contains (To);
      Chain_Ok : constant Boolean :=
        not Merging
        or else ((not W.Refs (To).Merged or else W.Refs (To).Chain)
                 and then Info (W, From).Parents.Contains (To));
      New_Refs : Info_Maps.Map;

      procedure Fix (S : in out Natural_Sets.Set) is
      begin
         if S.Contains (From) then
            S.Exclude (From);
            S.Include (To);
         end if;
      end Fix;
   begin
      for C in W.Refs.Iterate loop
         declare
            K : constant Positive := Info_Maps.Key (C);
            I : Ref_Info := Info_Maps.Element (C);
         begin
            if I.Parents.Contains (From) then
               I.Parents.Exclude (From);
               if Chain_Ok then
                  I.Parents.Include (To);
               else
                  I.Weak.Include (To);
               end if;
            end if;
            Fix (I.Weak);
            if K /= From and then K /= To then
               New_Refs.Include (K, I);
            end if;
         end;
      end loop;
      declare
         F : Ref_Info := Info (W, From);
      begin
         if F.Parents.Contains (From) then
            F.Parents.Exclude (From);
         end if;
         Fix (F.Weak);
         if Merging then
            declare
               T : Ref_Info := W.Refs (To);
            begin
               T.Des.Union (F.Des);
               T.Stems.Union (F.Stems);
               T.Parents.Union (F.Parents);
               T.Weak.Union (F.Weak);
               T.Parents.Exclude (To);
               T.Weak.Exclude (To);
               T.Chain := Chain_Ok;
               T.Merged := True;
               New_Refs.Include (To, T);
            end;
         else
            New_Refs.Include (To, F);
         end if;
      end;
      W.Refs := New_Refs;
      for C in W.Kept.Iterate loop
         if Nat_Maps.Element (C) = From then
            W.Kept.Replace_Element (C, To);
         end if;
      end loop;
      if W.Rf.Contains (From) then
         declare
            O : constant Natural := W.Rf.Element (From);
         begin
            if not W.Rf.Contains (To) then
               W.Rf.Insert (To, O);
            end if;
            W.Rf.Delete (From);
         end;
      end if;
      for C in W.Regs.Iterate loop
         declare
            V : Value := Value_Maps.Element (C);
         begin
            for L of V loop
               if L.Ref = From then
                  L.Ref := To;
               end if;
            end loop;
            W.Regs.Replace_Element (C, V);
         end;
      end loop;
      for S of W.Suspects loop
         if S.E = From then
            S.E := To;
            S.Unsure := S.Unsure or else Merging;
         end if;
      end loop;
      Fix (W.Leaked);
      Fix (W.Static_Made);
   end Rename;

   --  명령 Site가 다시 실행된다: 그 지점의 참조를 한 세대씩 민다
   procedure Advance (W : in out World; Site : Positive) is
      Gen1, Gen0 : Natural_Vectors.Vector;
   begin
      for C in W.Refs.Iterate loop
         declare
            K : constant Positive := Info_Maps.Key (C);
         begin
            if Key_Site (K) = Site then
               if Key_Gen (K) = 1 then
                  Gen1.Append (K);
               elsif Key_Gen (K) = 0 then
                  Gen0.Append (K);
               end if;
            end if;
         end;
      end loop;
      for K of Gen1 loop
         Rename (W, K, Older (K));
      end loop;
      for K of Gen0 loop
         Rename (W, K, Older (K));
      end loop;
   end Advance;

   ---------------------------------------------------------------------
   --  진단

   type Report is record
      At_N    : Node_Id;
      Message : Unbounded_String;
      Unsure  : Boolean;
   end record;
   package Report_Vectors is new Ada.Containers.Vectors (Positive, Report);
   Reports : Report_Vectors.Vector;
   Too_Big : Boolean := False;

   procedure Say (At_N : Node_Id; Message : String; Unsure : Boolean := False)
   is
   begin
      for R of Reports loop
         if R.At_N = At_N and then To_String (R.Message) = Message then
            R.Unsure := R.Unsure and then Unsure;
            return;
         end if;
      end loop;
      Reports.Append (Report'(At_N, To_Unbounded_String (Message), Unsure));
   end Say;

   function Param_Name (P : Positive) return String is
     ("'" & Idents.Image (Get (Item (Self_Params, P)).Name) & "'");

   function Stem_Image (S : Natural) return String is
     (if S = Stem_Local then "a local object"
      elsif S = Stem_Static then "static"
      else "layer" & Natural'Image ((S - 2) mod 256) & " of "
           & Param_Name ((S - 2) / 256 + 1));

   function Stems_Image (S : Natural_Sets.Set) return String is
      R : Unbounded_String;
   begin
      for X of S loop
         if Length (R) > 0 then
            Append (R, " or ");
         end if;
         Append (R, Stem_Image (X));
      end loop;
      return (if Length (R) = 0 then "nothing" else To_String (R));
   end Stems_Image;

   function Object_Name (O : Positive) return String is
      R : constant Obj_Info := Objs (Root (O));
   begin
      if R.Kind = O_Local and then R.Temp then
         return "a temporary object";
      elsif R.Kind in O_Local | O_Permanent then
         return "'" & Idents.Image (Symbols.Get (Symbols.Symbol_Id (R.Sym))
                                      .Name) & "'";
      end if;
      return "an object of the caller";
   end Object_Name;

   ---------------------------------------------------------------------
   --  routes (§8.1.2)

   function End_Of (S : Natural) return Route_End is
     (if S = Stem_Static then (Kind => End_Static, others => <>)
      else (Kind => End_Layer, Param => (S - 2) / 256,
            Layer => (S - 2) mod 256, Deeper => False));

   Return_End : constant Route_End := (Kind => End_Return, others => <>);
   Static_End : constant Route_End := (Kind => End_Static, others => <>);

   function Routes (Fn : Type_Id; From, To : Route_End) return Boolean is
     ((From.Kind = End_Static and then To.Kind = End_Static)
      or else Types.Routes_To (Fn, From, To));

   --  프레임 자신의 signature가 stem From을 To로 보내는가
   function Frame_Routes (From : Natural; To : Route_End) return Boolean is
     (From /= Stem_Local and then Routes (Self_Fn, End_Of (From), To));

   --  stem 집합 V의 어떤 것이 K의 어떤 local 아닌 stem으로 가는가
   function Some_Route (V, K : Natural_Sets.Set) return Boolean is
     (for some X of V =>
        (for some Y of K =>
           Y /= Stem_Local and then Frame_Routes (X, End_Of (Y))));

   function Has_Nonlocal (K : Natural_Sets.Set) return Boolean is
     (for some Y of K => Y /= Stem_Local);

   ---------------------------------------------------------------------
   --  §2.2.6 수명

   function Encloses (Outer, Inner : Natural) return Boolean is
      S : Natural := Inner;
   begin
      while S /= 0 loop
         S := Scope_Up (S);
         if S = Outer then
            return True;
         end if;
      end loop;
      return False;
   end Encloses;

   --  A가 B보다 오래 사는가 (둘 다 mortal의 뿌리)
   function Outlives (A, B : Positive) return Boolean is
      OA : constant Obj_Info := Objs (A);
      OB : constant Obj_Info := Objs (B);
   begin
      if A = B or else OA.Temp then
         return False;
      elsif OB.Temp then
         return OB.Extended_To = 0 or else Outlives (A, OB.Extended_To);
      end if;
      return Encloses (OA.Scope, OB.Scope)
        or else (OA.Scope = OB.Scope and then OA.Order < OB.Order);
   end Outlives;

   ---------------------------------------------------------------------
   --  분석

   type Opt is record
      W : World;
      R : Natural;
   end record;
   package Opt_Vectors is new Ada.Containers.Vectors (Positive, Opt);

   Start_Node : Node_Id := No_Node;

   --  자리 L에 있는 참조 (§8.1.2 position): 처음 쓰일 때 만든다.
   --  공유 참조면 그 referent가 exclusive 자리의 referent(또는 그 구성
   --  객체)와 같을 수 있으므로 세계를 나눈다 (§8.1.1).
   function Position_Ref (W : World; L : Positive) return Opt_Vectors.Vector
   is
      Id     : constant Positive := Ref_Id ("pos" & L'Image, 0, 0);
      Result : Opt_Vectors.Vector;
      T      : constant Type_Id := Objs (L).Ty;
      I      : Ref_Info;
      Own    : Positive;
   begin
      if W.Refs.Contains (Id) then
         Result.Append (Opt'(W, Id));
         return Result;
      end if;
      if not Referents.Contains (L) then
         declare
            Depth : constant Natural := Layer_Of (L) + 1;
            Info  : constant Obj_Info :=
              (Kind => O_Pos, Holder => L, Layer => Natural'Min (Depth, 7),
               Param => Param_Of (L), Tethered => Excl_Type (T),
               Ty => Get (T).Target, Summary => Depth > 6, others => <>);
            Key   : constant Natural :=
              Param_Of (L) * 4 + (if Excl_Type (T) then 2 else 0)
              + Natural (Get (T).Target) * 64;
         begin
            if Depth <= 6 then
               Referents.Insert (L, New_Obj (Info));
            else
               --  깊은 층은 매개변수와 타입마다 하나로 합친다
               if not Summaries.Contains (Key) then
                  Summaries.Insert (Key, New_Obj (Info));
               end if;
               Referents.Insert (L, Summaries (Key));
            end if;
         end;
      end if;
      Own := Referents (L);
      I := (Ty => T, Excl => Excl_Type (T), Mut => Mut_Type (T),
            Chained => True, Position => True, Born => Start_Node,
            others => <>);
      if Param_Of (L) /= 0 then
         I.Stems.Include (Stem_Layer (Param_Of (L), Layer_Of (L)));
      end if;
      declare
         V : World := W;
      begin
         I.Des := Natural_Sets.To_Set (Own);
         V.Refs.Include (Id, I);
         V.Rf.Include (Id, Own);
         Result.Append (Opt'(V, Id));
      end;
      if not I.Excl then
         --  exclusive 자리의 referent와 같거나 그 구성 객체일 수 있다
         for C in W.Refs.Iterate loop
            declare
               Q  : constant Ref_Info := Info_Maps.Element (C);
               QK : constant Positive := Info_Maps.Key (C);
            begin
               if Q.Position and then Q.Excl and then W.Rf.Contains (QK) then
                  declare
                     Base : constant Positive := W.Rf (QK);
                     Cand : Natural_Vectors.Vector;

                     procedure Collect (O : Positive) is
                     begin
                        if Objs (O).Ty = Get (T).Target then
                           Cand.Append (O);
                        end if;
                     end Collect;
                  begin
                     Collect (Base);
                     for S in 1 .. 64 loop
                        declare
                           Ch : constant Natural := Child (Base, S);
                        begin
                           if Ch /= 0 then
                              Collect (Ch);
                           end if;
                        end;
                     end loop;
                     for O of Cand loop
                        declare
                           V : World := W;
                           J : Ref_Info := I;
                        begin
                           J.Des := Natural_Sets.To_Set (O);
                           J.Parents := Natural_Sets.To_Set (QK);
                           V.Refs.Include (Id, J);
                           V.Rf.Include (Id, O);
                           Result.Append (Opt'(V, Id));
                        end;
                     end loop;
                  end;
               end if;
            end;
         end loop;
      end if;
      return Result;
   end Position_Ref;

   --  §8.1.2: 자리로 시작하는 객체인가 (매개변수의 객체와 그 구성 객체,
   --  tethered object)
   function Starts_As_Position (O : Positive) return Boolean is
     (Param_Of (O) /= 0
      and then (Objs (Root (O)).Kind = O_Local or else Is_Tethered (O)));

   --  새로 만든 참조를 세계에 들인다. 가능한 referent가 둘 이상이면
   --  선택마다 세계를 나눈다. 합친 참조에서 파생했으면 어느 방문에서인지
   --  모르므로 약한 링크로 둔다.
   procedure Admit (W : World; Id : Positive; I0 : Ref_Info;
                    Rf : Natural; Out_W : in out Opt_Vectors.Vector) is
      I : Ref_Info := I0;
   begin
      for P of I0.Parents loop
         if W.Refs.Contains (P) and then W.Refs (P).Merged then
            I.Parents.Exclude (P);
            I.Weak.Include (P);
         end if;
      end loop;
      if Rf /= 0 or else I.Des.Length <= 1 then
         declare
            V : World := W;
         begin
            V.Refs.Include (Id, I);
            if Rf /= 0 then
               V.Rf.Include (Id, Rf);
            elsif not I.Des.Is_Empty then
               V.Rf.Include (Id, I.Des.First_Element);
            end if;
            Out_W.Append (Opt'(V, Id));
         end;
         return;
      end if;
      for O of I.Des loop
         declare
            V : World := W;
         begin
            V.Refs.Include (Id, I);
            V.Rf.Include (Id, O);
            Out_W.Append (Opt'(V, Id));
         end;
      end loop;
   end Admit;

   --  static에서 만든 참조 (§8.1.1)
   function Static_Info (W : World; T : Type_Id; At_N : Node_Id)
                         return Ref_Info
   is
      I : Ref_Info := (Ty => T, Excl => Excl_Type (T), Mut => Mut_Type (T),
                       Chained => Managed_Ref (T) and then not Excl_Type (T),
                       Born => At_N, others => <>);
   begin
      I.Stems.Include (Stem_Static);
      I.Des.Include (Immortal_Any);
      I.Des.Include (Untethered_Any);
      I.Des.Union (W.Leaked_Teth);
      return I;
   end Static_Info;

   --  static에서 만든 참조. 그런 참조는 아무것에서도 파생되지 않고 그
   --  exclusive는 unchained이므로, 같은 타입이면 하나로 다루어도 판정이
   --  바뀌지 않는다.
   procedure Make_Static (W : World; T : Type_Id; At_N : Node_Id;
                          Out_W : in out Opt_Vectors.Vector) is
      Id : constant Positive := Ref_Id ("static" & T'Image, 0, 0);
      First : constant Natural := Natural (Out_W.Length) + 1;
   begin
      Admit (W, Id, Static_Info (W, T, At_N), 0, Out_W);
      for I in First .. Natural (Out_W.Length) loop
         Out_W (I).W.Static_Made.Include (Id);
      end loop;
   end Make_Static;

   --  객체 O에서 적재하면 내는 참조들 (§8.1.1). Through는 거친 참조
   --  (없으면 0).
   function Yield (W : World; O : Positive; Through : Natural;
                   Site : Positive)
                   return Opt_Vectors.Vector
   is
      Result : Opt_Vectors.Vector;
   begin
      if Through /= 0 and then not Is_Chained (W, Through) then
         Result.Append (Opt'(W, Unchained));
      elsif Is_Mortal (O) or else Is_Tethered (O) then
         if W.Kept.Contains (O) then
            Result.Append (Opt'(W, W.Kept (O)));
         elsif Starts_As_Position (O) then
            Result := Position_Ref (W, O);
         else
            Result.Append (Opt'(W, Unchained));
         end if;
      elsif Is_Immortal (O) then
         Make_Static (W, Objs (O).Ty, Code (Site).Node, Result);
      else
         --  untethered: 처음값, static에서 만든 것, 새어 나간 것
         declare
            Through_Stems : constant Natural_Sets.Set :=
              Info (W, Through).Stems;
         begin
            if Through = 0
              or else (for some S of Through_Stems => S >= 2)
            then
               Result := Position_Ref (W, O);
            end if;
            if Through_Stems.Contains (Stem_Static) then
               Make_Static (W, Objs (O).Ty, Code (Site).Node, Result);
            end if;
            for R of W.Static_Made loop
               if Info (W, R).Ty = Objs (O).Ty then
                  Result.Append (Opt'(W, R));
               end if;
            end loop;
            for R of W.Leaked loop
               if Info (W, R).Ty = Objs (O).Ty then
                  Result.Append (Opt'(W, R));
               end if;
            end loop;
         end;
      end if;
      return Result;
   end Yield;

   --  참조 U를 쓴다: U가 걸린 의심이 있으면 위반이다
   procedure Use_Ref (W : in out World; U : Natural) is
      I : Positive := 1;
   begin
      if not Is_Chained (W, U) then
         return;
      end if;
      while I <= W.Suspects.Last_Index loop
         declare
            S : constant Suspect := W.Suspects (I);
            D : constant Tri := Derived (W, U, S.E);
         begin
            if D /= No then
               Say (S.At_N,
                    (if S.Invoke then "this invocation stores through a"
                       & " reference that conflicts with the exclusive"
                       & " reference "
                     else "this access conflicts with the exclusive"
                       & " reference ")
                    & (if Info (W, S.E).Position then "at a parameter"
                       elsif Info (W, S.E).Born = S.At_N
                       then "created here on an earlier visit"
                       else "created at " & Where (Info (W, S.E).Born))
                    & ", which is still pending",
                    S.Unsure or else D = Maybe);
               W.Suspects.Delete (I);
            else
               I := I + 1;
            end if;
         end;
      end loop;
   end Use_Ref;

   procedure Use_Value (W : in out World; V : Value) is
   begin
      for L of V loop
         Use_Ref (W, L.Ref);
      end loop;
   end Use_Value;

   --  store-kind access (§8.1.1): B를 거쳐(0이면 참조 없이) 객체 O에
   procedure Store_Kind (W : in out World; B : Natural;
                         O : Natural_Sets.Set; At_N : Node_Id;
                         Invoke : Boolean := False) is
   begin
      if B /= 0 and then not Is_Chained (W, B) then
         return;
      end if;
      for C in W.Refs.Iterate loop
         declare
            E : constant Positive := Info_Maps.Key (C);
            I : constant Ref_Info := Info_Maps.Element (C);
         begin
            if I.Excl and then I.Chained and then E /= B
              and then Overlap (I.Des, O)
            then
               declare
                  D : constant Tri :=
                    (if B = 0 then No else Derived (W, B, E));
                  Unsure : constant Boolean :=
                    D = Maybe or else I.Merged
                    or else (B /= 0 and then Info (W, B).Merged)
                    or else (for some X of I.Des => Is_Summary (X))
                    or else (for some X of O => Is_Summary (X));
               begin
                  if D /= Yes
                    and then not (for some S of W.Suspects =>
                                    S.E = E and then S.At_N = At_N)
                  then
                     W.Suspects.Append (Suspect'(E, At_N, Unsure, Invoke));
                  end if;
               end;
            end if;
         end;
      end loop;
   end Store_Kind;

   --  stems of an object as an access through R reaches it (§8.1.2)
   function Object_Stems (W : World; O : Positive; R : Natural)
                          return Natural_Sets.Set
   is
   begin
      if Is_Mortal (O) then
         return Natural_Sets.To_Set (Stem_Local);
      elsif Is_Immortal (O) then
         return Natural_Sets.To_Set (Stem_Static);
      end if;
      return Shift (Info (W, R).Stems);
   end Object_Stems;

   --  §8.3 life: 가능한 referent 가운데 mortal의 뿌리들
   function Mortal_Roots (W : World; R : Natural) return Natural_Sets.Set is
      S : Natural_Sets.Set;
   begin
      if Is_Chained (W, R) then
         for O of Info (W, R).Des loop
            if Is_Mortal (O) then
               S.Include (Root (O));
            end if;
         end loop;
      end if;
      return S;
   end Mortal_Roots;

   --  저장이 V를 L(관리 참조 타입의 객체)에 남긴다: route와 수명 검사
   procedure Check_Leave (W : World; V : Natural; L : Positive;
                          Through : Natural; At_N : Node_Id;
                          By_Invocation : Boolean := False) is
   begin
      if not Is_Chained (W, V) then
         return;
      end if;
      declare
         K : constant Natural_Sets.Set := Object_Stems (W, L, Through);
      begin
         if not By_Invocation and then Has_Nonlocal (K)
           and then not Some_Route (Info (W, V).Stems, K)
         then
            Say (At_N, "no route takes " & Stems_Image (Info (W, V).Stems)
                 & " to " & Stems_Image (K));
         end if;
      end;
      if Is_Mortal (L) then
         for P of Mortal_Roots (W, V) loop
            if Outlives (Root (L), P) then
               Say (At_N, (if By_Invocation then "the invocation stores "
                           else "") & "a reference to " & Object_Name (P)
                    & (if By_Invocation then " into " else " is stored into ")
                    & Object_Name (L) & ", which outlives it");
            end if;
         end loop;
      end if;
   end Check_Leave;

   --  L에 V를 남긴다. Strong이면 지키는 참조가 V로 바뀐다.
   procedure Leave (W : World; V : Natural; L : Positive; Strong : Boolean;
                    Out_W : in out World_Vectors.Vector) is
   begin
      if Is_Mortal (L) or else Is_Tethered (L) then
         declare
            X : World := W;
         begin
            X.Kept.Include (L, V);
            Out_W.Append (X);
         end;
         if not Strong then
            Out_W.Append (W);
         end if;
      else
         declare
            X : World := W;
         begin
            if Is_Chained (X, V) then
               X.Leaked.Include (V);
               if (for some S of Info (X, V).Stems => S >= 2) then
                  for O of Info (X, V).Des loop
                     if Is_Tethered (O) then
                        X.Leaked_Teth.Include (O);
                     end if;
                  end loop;
               end if;
            end if;
            Out_W.Append (X);
         end;
      end if;
   end Leave;

   --  값 V에서 경로 P 아래의 참조
   function Sub (V : Value; P : Path) return Value is
      R : Value;
   begin
      for L of V loop
         if Starts_With (L.At_P, P) then
            R.Append (Leaf'(Tail (L.At_P, Natural (P.Length)), L.Ref));
         end if;
      end loop;
      return R;
   end Sub;

   function Ref_At (V : Value; P : Path) return Natural is
   begin
      for L of V loop
         if L.At_P = P then
            return L.Ref;
         end if;
      end loop;
      return Unchained;
   end Ref_At;

   function Reg (W : World; R : Natural) return Value is
     (if R /= 0 and then W.Regs.Contains (R) then W.Regs (R)
      else Value_Vectors.Empty_Vector);

   function Single (W : World; R : Natural) return Natural is
     (Ref_At (Reg (W, R), Empty_Path));

   procedure Set_Reg (W : in out World; R : Natural; V : Value) is
   begin
      if R /= 0 then
         W.Regs.Include (R, V);
      end if;
   end Set_Reg;

   --  객체 식이 이 선택에서 가리키는 객체와 거치는 참조
   procedure Locate (W : World; P : Place; O : out Natural;
                     Through : out Natural) is
   begin
      O := 0;
      Through := 0;
      case P.Kind is
         when Root_Place =>
            O := Select_In (P.Obj, P.At_P);
         when Through_Place =>
            Through := Single (W, P.Reg);
            if Is_Chained (W, Through) and then W.Rf.Contains (Through) then
               O := Select_In (W.Rf (Through), P.At_P);
            end if;
         when Value_Place =>
            null;
      end case;
   end Locate;

   procedure Step_Call (W0 : World; Index : Positive;
                        Out_W : in out World_Vectors.Vector);

   ---------------------------------------------------------------------
   --  명령 하나

   procedure Step (W0 : World; Index : Positive;
                   Out_W : in out World_Vectors.Vector)
   is
      C : constant Instr := Code (Index);
      W : World := W0;
   begin
      case C.Op is
         when Op_Nop | Op_Jump | Op_Branch =>
            Out_W.Append (W);

         when Op_End =>
            --  본문의 끝은 자리의 참조와 새어 나간 참조를 쓴다 (§8.1.1)
            declare
               Ends : Natural_Vectors.Vector;
            begin
               for Cur in W.Refs.Iterate loop
                  if Info_Maps.Element (Cur).Position then
                     Ends.Append (Info_Maps.Key (Cur));
                  end if;
               end loop;
               for R of W.Leaked loop
                  Ends.Append (R);
               end loop;
               for R of Ends loop
                  Use_Ref (W, R);
               end loop;
            end;
            Out_W.Append (W);

         when Op_Use =>
            Use_Value (W, Reg (W, C.Src));
            Out_W.Append (W);

         when Op_Move =>
            Set_Reg (W, C.Dst, Reg (W, C.Src));
            Out_W.Append (W);

         when Op_Project =>
            Set_Reg (W, C.Dst, Sub (Reg (W, C.Src), C.P.At_P));
            Out_W.Append (W);

         when Op_Swap =>
            declare
               V : Value := Reg (W, C.Src);
            begin
               for L of V loop
                  if not L.At_P.Is_Empty then
                     if L.At_P (1) / 1000 = 1 then
                        L.At_P.Replace_Element (1, L.At_P (1) + 1000);
                     elsif L.At_P (1) / 1000 = 2 then
                        L.At_P.Replace_Element (1, L.At_P (1) - 1000);
                     end if;
                  end if;
               end loop;
               Set_Reg (W, C.Dst, V);
               Out_W.Append (W);
            end;

         when Op_Compose =>
            declare
               V : Value;
            begin
               for I in 1 .. Natural (C.Srcs.Length) loop
                  for L of Reg (W, C.Srcs (I)) loop
                     V.Append (Leaf'(C.Prefixes (I) & L.At_P, L.Ref));
                  end loop;
               end loop;
               Set_Reg (W, C.Dst, V);
               Out_W.Append (W);
            end;

         when Op_Literal =>
            Advance (W, Index);
            declare
               Id   : constant Positive := Ref_Id ("lit" & Index'Image, 0, 0);
               I    : Ref_Info := (Ty => C.Ty, Chained => True,
                                   Born => C.Node, others => <>);
               Opts : Opt_Vectors.Vector;
            begin
               I.Stems.Include (Stem_Static);
               I.Des.Include (C.Obj);
               Admit (W, Id, I, C.Obj, Opts);
               for O of Opts loop
                  Set_Reg (O.W, C.Dst, [(Empty_Path, Id)]);
                  Out_W.Append (O.W);
               end loop;
            end;

         when Op_Load =>
            declare
               O, Through : Natural;
               Results : Opt_Vectors.Vector;
               Paths   : constant Path_Vectors.Vector := Leaves (C.Ty);
            begin
               Locate (W, C.P, O, Through);
               if C.P.Kind = Through_Place then
                  Use_Ref (W, Through);
               end if;
               if C.Transfer and then O /= 0 then
                  Store_Kind (W, Through,
                              Natural_Sets.To_Set (O), C.Node);
               end if;
               --  잎마다 적재가 낼 수 있는 참조로 세계를 나눈다
               Results.Append (Opt'(W, 0));
               Set_Reg (Results (1).W, C.Dst, Value_Vectors.Empty_Vector);
               for P of Paths loop
                  declare
                     Next : Opt_Vectors.Vector;
                  begin
                     for Cur of Results loop
                        if O = 0
                          or else (not P.Is_Empty
                                   and then Select_In (O, P) = O)
                        then
                           declare
                              X : World := Cur.W;
                              V : Value := Reg (X, C.Dst);
                           begin
                              V.Append (Leaf'(P, Unchained));
                              Set_Reg (X, C.Dst, V);
                              Next.Append (Opt'(X, 0));
                           end;
                        else
                           for Y of Yield (Cur.W, Select_In (O, P), Through,
                                           Index)
                           loop
                              declare
                                 X : World := Y.W;
                                 V : Value := Reg (X, C.Dst);
                              begin
                                 V.Append (Leaf'(P, Y.R));
                                 Set_Reg (X, C.Dst, V);
                                 Next.Append (Opt'(X, 0));
                              end;
                           end loop;
                        end if;
                     end loop;
                     Results := Next;
                  end;
               end loop;
               for R of Results loop
                  --  적재한 값은 복사되거나 옮겨진 것으로 쓰인다
                  Use_Value (R.W, Reg (R.W, C.Dst));
                  Out_W.Append (R.W);
               end loop;
            end;

         when Op_Store =>
            declare
               O, Through : Natural;
               V          : constant Value := Reg (W, C.Src);
               Current    : World_Vectors.Vector;
            begin
               Locate (W, C.P, O, Through);
               if C.P.Kind = Through_Place then
                  Use_Ref (W, Through);
                  if not Is_Chained (W, Through) then
                     --  unchained 참조를 거친 저장은 아무것도 남기지 않는다
                     Use_Value (W, V);
                     Out_W.Append (W);
                     return;
                  end if;
               end if;
               if O = 0 then
                  Use_Value (W, V);
                  Out_W.Append (W);
                  return;
               end if;
               Store_Kind (W, Through, Natural_Sets.To_Set (O), C.Node);
               Use_Value (W, V);
               Current.Append (W);
               for P of Leaves (Objs (O).Ty) loop
                  declare
                     L    : constant Positive := Select_In (O, P);
                     R    : constant Natural := Ref_At (V, P);
                     Next : World_Vectors.Vector;
                  begin
                     if L /= O or else P.Is_Empty then
                        for X of Current loop
                           Check_Leave (X, R, L, Through, C.Node);
                           Leave (X, R, L, Strong => Through = 0,
                                  Out_W => Next);
                        end loop;
                        Current := Next;
                     end if;
                  end;
               end loop;
               Out_W.Append_Vector (Current);
            end;

         when Op_Create =>
            declare
               O, Through : Natural;
               Writing    : constant Boolean := Mut_Type (C.Ty);
               I          : Ref_Info :=
                 (Ty => C.Ty, Excl => Excl_Type (C.Ty),
                  Mut => Writing, Chained => True, Born => C.Node,
                  others => <>);
               Id         : constant Positive :=
                 Ref_Id ("mk" & Index'Image, 0, Index);
               Opts       : Opt_Vectors.Vector;
            begin
               Advance (W, Index);
               Locate (W, C.P, O, Through);
               if C.P.Kind = Through_Place then
                  Use_Ref (W, Through);
                  if not Is_Chained (W, Through) or else O = 0 then
                     Set_Reg (W, C.Dst, Value_Vectors.Empty_Vector);
                     Out_W.Append (W);
                     return;
                  end if;
                  I.Stems := Info (W, Through).Stems;
                  I.Parents := Natural_Sets.To_Set (Through);
                  for D of Info (W, Through).Des loop
                     I.Des.Include (Select_In (D, C.P.At_P));
                  end loop;
               else
                  I.Des := Natural_Sets.To_Set (O);
                  I.Stems := Natural_Sets.To_Set
                    (if Is_Mortal (O) then Stem_Local else Stem_Static);
                  if I.Excl and then Is_Immortal (O) then
                     Say (C.Node, "no exclusive reference shall be made from"
                          & " a permanent object (§8.1.1)");
                  end if;
               end if;
               if Writing then
                  Store_Kind (W, Through, Natural_Sets.To_Set (O), C.Node);
               end if;
               Admit (W, Id, I, O, Opts);
               for X of Opts loop
                  Set_Reg (X.W, C.Dst, [(Empty_Path, Id)]);
                  Out_W.Append (X.W);
               end loop;
            end;

         when Op_Derive =>
            Advance (W, Index);
            declare
               S    : constant Natural := Single (W, C.Src);
               Id   : constant Positive :=
                 Ref_Id ("dv" & Index'Image, 0, Index);
               Opts : Opt_Vectors.Vector;
               I    : Ref_Info;
            begin
               Use_Ref (W, S);
               if not Is_Chained (W, S) then
                  Set_Reg (W, C.Dst, Value_Vectors.Empty_Vector);
                  Out_W.Append (W);
                  return;
               end if;
               I := Info (W, S);
               I.Ty := C.Ty;
               I.Excl := Excl_Type (C.Ty);
               I.Mut := Mut_Type (C.Ty);
               I.Position := False;
               I.Merged := False;
               I.Born := C.Node;
               I.Parents := Natural_Sets.To_Set (S);
               if I.Mut then
                  Store_Kind (W, S,
                              (if W.Rf.Contains (S)
                               then Natural_Sets.To_Set (W.Rf (S))
                               else Info (W, S).Des), C.Node);
               end if;
               Admit (W, Id, I,
                      (if W.Rf.Contains (S) then W.Rf (S) else 0), Opts);
               for X of Opts loop
                  Set_Reg (X.W, C.Dst, [(Empty_Path, Id)]);
                  Out_W.Append (X.W);
               end loop;
            end;

         when Op_Return =>
            declare
               V : constant Value := Reg (W, C.Src);
            begin
               Use_Value (W, V);
               for L of V loop
                  if not Is_Chained (W, L.Ref) then
                     null;
                  elsif not Mortal_Roots (W, L.Ref).Is_Empty then
                     Say (C.Node, "the returned reference designates an"
                          & " object that ends when the subroutine"
                          & " returns");
                  elsif not (for some S of Info (W, L.Ref).Stems =>
                               Frame_Routes (S, Return_End))
                  then
                     Say (C.Node, "no route takes "
                          & Stems_Image (Info (W, L.Ref).Stems)
                          & " to return");
                  end if;
               end loop;
               Out_W.Append (W);
            end;

         when Op_Call =>
            Step_Call (W, Index, Out_W);
      end case;
   end Step;

   ---------------------------------------------------------------------
   --  호출 (§8.1.2)

   --  O와 그 구성 객체 전부
   procedure Sub_Objects (O : Positive; Into : in out Natural_Vectors.Vector)
   is
      T : constant Type_Id := Objs (O).Ty;

      procedure Try (S : Natural) is
         C : constant Natural := Child (O, S);
      begin
         if C /= 0 then
            Sub_Objects (C, Into);
         end if;
      end Try;
   begin
      Into.Append (O);
      if T = No_Type then
         return;
      end if;
      case Kind (T) is
         when Ty_Composite =>
            declare
               CI : constant Composite_Info := Info (T);
            begin
               for I in 1 .. Natural (CI.Fields.Length) loop
                  Try (I);
               end loop;
               for V in 1 .. Natural (CI.Variants.Length) loop
                  for F in 1 .. Natural (Variant (T, V).Fields.Length) loop
                     Try (1000 * V + F);
                  end loop;
               end loop;
            end;
         when Ty_Anon =>
            for I in 1 .. Natural (Get (T).Params.Length) loop
               Try (I);
            end loop;
         when Ty_Verdict =>
            Try (1001);
            Try (2001);
         when Ty_Array =>
            for I in 1 .. Natural'Min (Get (T).Length, Max_Elements) loop
               Try (Elem_Base + I);
            end loop;
         when others =>
            null;
      end case;
   end Sub_Objects;

   --  호출이 S에서 파생한 참조의 possible referents (§8.1.1)
   function Derived_Des (W : World; S : Natural; T : Type_Id)
                         return Natural_Sets.Set
   is
      R   : Natural_Sets.Set;
      All_Of : Natural_Vectors.Vector;
   begin
      for O of Info (W, S).Des loop
         All_Of.Clear;
         Sub_Objects (O, All_Of);
         for X of All_Of loop
            if Kind (T) = Ty_Slice or else Is_Summary (X)
              or else Objs (X).Ty = Get (T).Target
            then
               R.Include (X);
            end if;
         end loop;
      end loop;
      return R;
   end Derived_Des;

   type Pos_Entry is record
      N, K : Natural := 0;     --  매개변수(1부터)와 층
      S    : Natural := 0;     --  그 자리의 참조
      Obj  : Natural := 0;     --  자리의 객체 (인자면 0)
   end record;
   package Entry_Vectors is new Ada.Containers.Vectors (Positive, Pos_Entry);

   type Reach_Pair is record
      Obj     : Positive;
      Through : Natural;
      N, Mu   : Natural;
   end record;
   package Pair_Vectors is new Ada.Containers.Vectors (Positive, Reach_Pair);

   type Config is record
      W       : World;
      Entries : Entry_Vectors.Vector;
      Pairs   : Pair_Vectors.Vector;
      Seen    : Natural_Sets.Set;
   end record;
   package Config_Vectors is new Ada.Containers.Vectors (Positive, Config);

   Max_Configs : constant := 128;
   Keep        : constant Natural := Natural'Last;  --  지키던 참조 그대로

   function Layer_End (N, K : Natural) return Route_End is
     ((Kind => End_Layer, Param => N - 1, Layer => K, Deeper => False));

   --  호출이 만들어 남기는 참조 하나
   function Made_By_Call (W : World; S : Natural; T : Type_Id;
                          At_N : Node_Id) return Ref_Info
   is
      I : Ref_Info := (Ty => T, Excl => Excl_Type (T), Mut => Mut_Type (T),
                       Born => At_N, others => <>);
   begin
      if S = 0 then
         return Static_Info (W, T, At_N);
      end if;
      I.Chained := Is_Chained (W, S);
      I.Stems := Info (W, S).Stems;
      I.Parents := Natural_Sets.To_Set (S);
      I.Des := Derived_Des (W, S, T);
      return I;
   end Made_By_Call;

   procedure Step_Call (W0 : World; Index : Positive;
                        Out_W : in out World_Vectors.Vector)
   is
      C     : constant Instr := Code (Index);
      FT    : constant Type_Rec := Get (C.Fn);
      Fixed : constant Natural :=
        (if FT.Kind = Ty_Fn then Natural (FT.Params.Length) else 0);
      Start : Config;
      Done  : Config_Vectors.Vector;
      Work  : Config_Vectors.Vector;
   begin
      Start.W := W0;
      Advance (Start.W, Index);

      --  층 0: 인자의 참조
      for N in 1 .. Natural'Min (Fixed, Natural (C.Srcs.Length)) loop
         for L of Reg (Start.W, C.Srcs (N)) loop
            if Is_Chained (Start.W, L.Ref) then
               Start.Entries.Append (Pos_Entry'(N, 0, L.Ref, 0));
            end if;
         end loop;
      end loop;

      --  인자에서 닿는 객체와 그 안의 자리 (reach)
      Work.Append (Start);
      while not Work.Is_Empty loop
         declare
            Cf    : Config := Work.Last_Element;
            Found : Boolean := False;
         begin
            Work.Delete_Last;
            for E of Cf.Entries loop
               if Cf.W.Rf.Contains (E.S)
                 and then not Cf.Seen.Contains (Cf.W.Rf (E.S))
                 and then not Is_Immortal (Cf.W.Rf (E.S))
               then
                  declare
                     O : constant Positive := Cf.W.Rf (E.S);
                     Leaves_Of : constant Natural_Vectors.Vector :=
                       Ref_Leaves (O);
                     Partial : Config_Vectors.Vector;
                  begin
                     Found := True;
                     Cf.Seen.Include (O);
                     Partial.Append (Cf);
                     for L of Leaves_Of loop
                        declare
                           Next : Config_Vectors.Vector;
                        begin
                           for P of Partial loop
                              for Y of Yield (P.W, L, E.S, Index)
                              loop
                                 declare
                                    X : Config := P;
                                 begin
                                    X.W := Y.W;
                                    X.Pairs.Append
                                      (Reach_Pair'(L, E.S, E.N, E.K + 1));
                                    if Is_Chained (X.W, Y.R) then
                                       X.Entries.Append
                                         (Pos_Entry'(E.N, E.K + 1, Y.R, L));
                                    end if;
                                    Next.Append (X);
                                 end;
                              end loop;
                           end loop;
                           Partial := Next;
                        end;
                     end loop;
                     Work.Append_Vector (Partial);
                     if Work.Length + Done.Length > Max_Configs then
                        Too_Big := True;
                        return;
                     end if;
                  end;
                  exit;
               end if;
            end loop;
            if not Found then
               Done.Append (Cf);
            end if;
         end;
      end loop;

      for Cf of Done loop
         declare
            W : World := Cf.W;
            Z : constant Positive := Ref_Id ("z" & Index'Image, 0, Index);
            Worlds : World_Vectors.Vector;
         begin
            --  자리의 참조를 거쳐 그 possible referents에 저장하고, 그
            --  참조들을 쓴다
            for E of Cf.Entries loop
               Store_Kind (W, E.S, Info (W, E.S).Des, C.Node, Invoke => True);
            end loop;
            W.Refs.Include (Z, Static_Info (W, Ref (Void, Shared), C.Node));
            Store_Kind (W, Z, W.Refs (Z).Des, C.Node, Invoke => True);
            W.Refs.Exclude (Z);
            for E of Cf.Entries loop
               Use_Ref (W, E.S);
            end loop;

            --  두 자리의 exclusive 참조는 겹치지 않는다
            for I in 1 .. Natural (Cf.Entries.Length) loop
               for J in I + 1 .. Natural (Cf.Entries.Length) loop
                  declare
                     A : constant Pos_Entry := Cf.Entries (I);
                     B : constant Pos_Entry := Cf.Entries (J);
                  begin
                     if Info (W, A.S).Excl and then Info (W, B.S).Excl
                       and then Overlap (Info (W, A.S).Des, Info (W, B.S).Des)
                     then
                        Say (C.Node, "the exclusive references at two"
                             & " positions of this invocation can overlap",
                             Info (W, A.S).Merged
                             or else Info (W, B.S).Merged);
                     end if;
                  end;
               end loop;
            end loop;

            --  static으로 가는 층: route 검사, immortal object에 남긴다
            for E of Cf.Entries loop
               if Routes (C.Fn, Layer_End (E.N, E.K), Static_End) then
                  if not (for some S of Info (W, E.S).Stems =>
                            Frame_Routes (S, Static_End))
                  then
                     Say (C.Node, "no route takes "
                          & Stems_Image (Info (W, E.S).Stems) & " to static");
                  end if;
                  declare
                     D : constant Positive :=
                       Ref_Id ("st" & Index'Image & E.S'Image, 0, Index);
                  begin
                     W.Refs.Include (D, Made_By_Call (W, E.S,
                                     Info (W, E.S).Ty, C.Node));
                     W.Leaked.Include (D);
                     if (for some S of Info (W, E.S).Stems => S >= 2) then
                        for O of Info (W, E.S).Des loop
                           if Is_Tethered (O) then
                              W.Leaked_Teth.Include (O);
                           end if;
                        end loop;
                     end if;
                  end;
               end if;
            end loop;

            --  닿은 참조 타입 객체에 남기는 것 (hold′)
            Worlds.Append (W);
            for P of Cf.Pairs loop
               declare
                  Next  : World_Vectors.Vector;
                  Kappa : constant Natural_Sets.Set :=
                    Object_Stems (W, P.Obj, P.Through);
                  Mu    : constant Route_End := Layer_End (P.N, P.Mu);
                  Srcs  : Natural_Vectors.Vector;
               begin
                  for E of Cf.Entries loop
                     if Routes (C.Fn, Layer_End (E.N, E.K), Mu) then
                        Srcs.Append (E.S);
                     end if;
                  end loop;
                  if Routes (C.Fn, Static_End, Mu) then
                     Srcs.Append (0);
                  end if;
                  for X of Worlds loop
                     declare
                        Opts : Opt_Vectors.Vector;
                     begin
                        --  이전 것을 지키거나 unchained
                        Opts.Append (Opt'(X, Keep));
                        for S of Srcs loop
                           declare
                              Id : constant Positive :=
                                Ref_Id ("pl" & Index'Image & P.Obj'Image
                                        & S'Image, 0, Index);
                              I  : constant Ref_Info :=
                                Made_By_Call (X, S, Objs (P.Obj).Ty, C.Node);
                           begin
                              if I.Chained and then Has_Nonlocal (Kappa)
                                and then not Some_Route (I.Stems, Kappa)
                              then
                                 Say (C.Node, "no route takes "
                                      & Stems_Image (I.Stems) & " to "
                                      & Stems_Image (Kappa));
                              end if;
                              if Is_Mortal (P.Obj) and then I.Chained then
                                 for M of I.Des loop
                                    if Is_Mortal (M)
                                      and then Outlives (Root (P.Obj),
                                                         Root (M))
                                    then
                                       Say (C.Node, "the invocation stores"
                                            & " a reference to "
                                            & Object_Name (M) & " into "
                                            & Object_Name (P.Obj)
                                            & ", which outlives it");
                                    end if;
                                 end loop;
                              end if;
                              if S = 0 then
                                 Make_Static (X, Objs (P.Obj).Ty, C.Node,
                                              Opts);
                              else
                                 Admit (X, Id, I, 0, Opts);
                              end if;
                           end;
                        end loop;
                        for O of Opts loop
                           if O.R = Keep then
                              --  지키던 참조 그대로
                              Next.Append (O.W);
                              declare
                                 U : World := O.W;
                              begin
                                 if Is_Mortal (P.Obj)
                                   or else Is_Tethered (P.Obj)
                                 then
                                    U.Kept.Include (P.Obj, Unchained);
                                    Next.Append (U);
                                 end if;
                              end;
                           else
                              Leave (O.W, O.R, P.Obj, Strong => False,
                                     Out_W => Next);
                              --  Leave의 약한 쪽(그대로)은 위에서 넣었다
                              if Is_Mortal (P.Obj) or else Is_Tethered (P.Obj)
                              then
                                 Next.Delete_Last;
                              end if;
                           end if;
                        end loop;
                     end;
                  end loop;
                  Worlds := Next;
                  if Worlds.Length > Max_Configs then
                     Too_Big := True;
                     return;
                  end if;
               end;
            end loop;

            --  결과 (§8.1.2)
            if C.Dst /= 0 then
               for P of Leaves (C.Ty) loop
                  declare
                     Next : World_Vectors.Vector;
                     T    : constant Type_Id := Leaf_Type (C.Ty, P);
                  begin
                     for X of Worlds loop
                        declare
                           Opts : Opt_Vectors.Vector;
                           U    : World := X;
                           V    : Value := Reg (U, C.Dst);
                        begin
                           V.Append (Leaf'(P, Unchained));
                           Set_Reg (U, C.Dst, V);
                           Next.Append (U);
                           for E of Cf.Entries loop
                              if Routes (C.Fn, Layer_End (E.N, E.K),
                                         Return_End)
                              then
                                 Admit (X, Ref_Id ("rt" & Index'Image
                                                   & Img (Natural (P.Length))
                                                   & E.S'Image, 0, Index),
                                        Made_By_Call (X, E.S, T, C.Node), 0,
                                        Opts);
                              end if;
                           end loop;
                           if Routes (C.Fn, Static_End, Return_End) then
                              Make_Static (X, T, C.Node, Opts);
                           end if;
                           for O of Opts loop
                              declare
                                 Y  : World := O.W;
                                 YV : Value := Reg (Y, C.Dst);
                              begin
                                 YV.Append (Leaf'(P, O.R));
                                 Set_Reg (Y, C.Dst, YV);
                                 Next.Append (Y);
                              end;
                           end loop;
                        end;
                     end loop;
                     Worlds := Next;
                     if Worlds.Length > Max_Configs then
                        Too_Big := True;
                        return;
                     end if;
                  end;
               end loop;
               for X of Worlds loop
                  if not X.Regs.Contains (C.Dst) then
                     X.Regs.Include (C.Dst, Value_Vectors.Empty_Vector);
                  end if;
               end loop;
            end if;
            Out_W.Append_Vector (Worlds);
         end;
      end loop;
   end Step_Call;

   ---------------------------------------------------------------------
   --  구동

   --  레지스터의 생존 (뒤로)
   type Live_Array is array (Positive range <>) of Natural_Sets.Set;

   function Uses_Of (C : Instr) return Natural_Sets.Set is
      S : Natural_Sets.Set;
   begin
      if C.Src /= 0 then
         S.Include (C.Src);
      end if;
      for R of C.Srcs loop
         if R /= 0 then
            S.Include (R);
         end if;
      end loop;
      if C.P.Kind /= Root_Place and then C.P.Reg /= 0 then
         S.Include (C.P.Reg);
      end if;
      return S;
   end Uses_Of;

   --  죽은 레지스터를 버리고, 더는 닿지 않는 참조를 거둔다. 닿지 않는
   --  참조는 다시 쓰일 수 없으므로 pending이 아니다.
   procedure Prune (W : in out World; Live : Natural_Sets.Set) is
      Marked : Natural_Sets.Set;
      Stack  : Natural_Vectors.Vector;
      Dead   : Natural_Vectors.Vector;

      procedure Mark (R : Natural) is
      begin
         if R /= 0 and then not Marked.Contains (R) then
            Marked.Insert (R);
            Stack.Append (R);
         end if;
      end Mark;
   begin
      for C in W.Regs.Iterate loop
         if not Live.Contains (Value_Maps.Key (C)) then
            Dead.Append (Value_Maps.Key (C));
         end if;
      end loop;
      for R of Dead loop
         W.Regs.Delete (R);
      end loop;
      for V of W.Regs loop
         for L of V loop
            Mark (L.Ref);
         end loop;
      end loop;
      for R of W.Kept loop
         Mark (R);
      end loop;
      for R of W.Leaked loop
         Mark (R);
      end loop;
      for R of W.Static_Made loop
         Mark (R);
      end loop;
      for C in W.Refs.Iterate loop
         if Info_Maps.Element (C).Position then
            Mark (Info_Maps.Key (C));
         end if;
      end loop;
      while not Stack.Is_Empty loop
         declare
            R : constant Natural := Stack.Last_Element;
         begin
            Stack.Delete_Last;
            if W.Refs.Contains (R) then
               for P of W.Refs (R).Parents loop
                  Mark (P);
               end loop;
               for P of W.Refs (R).Weak loop
                  Mark (P);
               end loop;
            end if;
         end;
      end loop;
      Dead.Clear;
      for C in W.Refs.Iterate loop
         if not Marked.Contains (Info_Maps.Key (C)) then
            Dead.Append (Info_Maps.Key (C));
         end if;
      end loop;
      for R of Dead loop
         W.Refs.Delete (R);
         W.Rf.Exclude (R);
      end loop;
      declare
         I : Positive := 1;
      begin
         while I <= W.Suspects.Last_Index loop
            if Marked.Contains (W.Suspects (I).E) then
               I := I + 1;
            else
               W.Suspects.Delete (I);
            end if;
         end loop;
      end;
   end Prune;

   Max_Worlds : constant := 512;

   --  참조일 수 있는 타입 매개변수가 값으로 나오는가: 그 타입이거나,
   --  참조를 거치지 않고 그것을 담는 타입
   function Open_Value (T : Type_Id) return Boolean is
   begin
      if T = No_Type then
         return False;
      end if;
      case Kind (T) is
         when Ty_Param =>
            return not (Get (T).Bound_Integer or else Get (T).Bound_Numeric
                        or else Get (T).Bound_Primitive
                        or else Get (T).Dependence);
         when Ty_Array =>
            return Open_Value (Get (T).Target);
         when Ty_Verdict =>
            return Open_Value (Get (T).Pass) or else Open_Value (Get (T).Fail);
         when Ty_Anon =>
            return (for some P of Get (T).Params => Open_Value (P));
         when Ty_Composite =>
            return (for some A of Info (T).Args => Open_Value (A));
         when others =>
            return False;
      end case;
   end Open_Value;

   function Open_Values (N : Node_Id) return Boolean is
   begin
      if N = No_Node then
         return False;
      end if;
      declare
         R : constant Node := Get (N);
      begin
         if R.Kind = N_Unary and then R.Op in P_Amp | P_Dollar | P_Percent
           and then Kind (R.A) in N_Unary | N_Name | N_Field
         then
            --  참조를 만드는 피연산자는 객체 식이다: 적재하지 않는다
            return (Kind (R.A) = N_Unary and then Get (R.A).Op = P_Star
                    and then Open_Values (Get (R.A).A))
              or else (Kind (R.A) = N_Field
                       and then Open_Values (Get (R.A).A));
         end if;
         return Open_Value (Type_Id (R.Ty))
           or else Open_Values (R.A) or else Open_Values (R.B)
           or else Open_Values (R.C) or else Open_Values (R.P)
           or else Open_Values (R.D)
           or else (for some I in 1 .. R.List.Count =>
                      Open_Values (Item (R.List, I)));
      end;
   end Open_Values;

   function Open_Values (L : List_Id) return Boolean is
     (for some I in 1 .. L.Count => Open_Values (Item (L, I)));

   procedure Check_Once (Fn : Node_Id) is
      R : constant Node := Get (Fn);
   begin
      Objs.Clear;
      Children.Clear;
      Referents.Clear;
      Summaries.Clear;
      Code.Clear;
      Labels.Clear;
      Scope_Up.Clear;
      Sym_Objects.Clear;
      Loops.Clear;
      Keys.Clear;
      Bases.Clear;
      Key_Base.Clear;
      Key_Gen.Clear;
      Key_Site.Clear;
      Base_Ids.Clear;
      Reports.Clear;
      Too_Big := False;
      Reg_Count := 0;
      Next_Order := 0;
      Let_Object := 0;
      Current_Scope := 0;

      Self_Fn := Resolve (Type_Id (Symbols.Get
                                     (Symbols.Symbol_Id (R.Sym)).Ty));
      Self_Params := R.List;
      Start_Node := Fn;
      Untethered_Any := New_Obj ((Kind => O_Untethered_Any, others => <>));
      Immortal_Any := New_Obj ((Kind => O_Immortal_Any, others => <>));

      Push_Scope;
      End_Label := New_Label;
      for I in 1 .. R.List.Count loop
         declare
            Ignored : constant Positive :=
              Object_Of (Get (Item (R.List, I)).Sym, Param => I);
         begin
            null;
         end;
      end loop;
      Lower_Stmt (R.B);
      Place_Label (End_Label);
      Emit ((Op => Op_End, others => <>));

      declare
         N_Instr : constant Natural := Natural (Code.Length);
         type World_Sets is array (1 .. N_Instr) of World_Vectors.Vector;
         type World_Sets_Access is access World_Sets;
         type Count_Array is array (1 .. N_Instr) of Natural;
         In_W  : constant World_Sets_Access := new World_Sets;
         Live_In, Live_Out : Live_Array (1 .. N_Instr);

         function Succs (I : Positive) return Natural_Vectors.Vector is
            S : Natural_Vectors.Vector;
         begin
            case Code (I).Op is
               when Op_End =>
                  null;
               when Op_Jump =>
                  S.Append (Labels (Code (I).Target));
               when Op_Branch =>
                  if I < N_Instr then
                     S.Append (I + 1);
                  end if;
                  S.Append (Labels (Code (I).Target));
               when others =>
                  if I < N_Instr then
                     S.Append (I + 1);
                  end if;
            end case;
            return S;
         end Succs;
         Done  : Count_Array := [others => 0];
         Queue : Natural_Vectors.Vector;
         First : World_Vectors.Vector;

         procedure Add (Target : Positive; W : World) is
         begin
            if not In_W (Target).Contains (W) then
               In_W (Target).Append (W);
               if In_W (Target).Length > Max_Worlds then
                  Too_Big := True;
               end if;
               if not Queue.Contains (Target) then
                  Queue.Append (Target);
               end if;
            end if;
         end Add;
      begin
         declare
            Changed : Boolean := True;
         begin
            while Changed loop
               Changed := False;
               for I in reverse 1 .. N_Instr loop
                  declare
                     Out_S : Natural_Sets.Set;
                     In_S  : Natural_Sets.Set;
                  begin
                     for J of Succs (I) loop
                        Out_S.Union (Live_In (J));
                     end loop;
                     In_S := Out_S;
                     if Code (I).Dst /= 0 then
                        In_S.Exclude (Code (I).Dst);
                     end if;
                     In_S.Union (Uses_Of (Code (I)));
                     if In_S /= Live_In (I) or else Out_S /= Live_Out (I) then
                        Live_In (I) := In_S;
                        Live_Out (I) := Out_S;
                        Changed := True;
                     end if;
                  end;
               end loop;
            end loop;
         end;

         --  본문의 자리: exclusive를 먼저 두어 공유 자리가 그것과 같을 수
         --  있게 한다
         First.Append (World'(others => <>));
         for Pass in 1 .. 2 loop
            for I in 1 .. R.List.Count loop
               for L of Ref_Leaves
                          (Object_Of (Get (Item (R.List, I)).Sym))
               loop
                  if (Pass = 1) = Excl_Type (Objs (L).Ty) then
                     declare
                        Next : World_Vectors.Vector;
                     begin
                        for W of First loop
                           for O of Position_Ref (W, L) loop
                              Next.Append (O.W);
                           end loop;
                        end loop;
                        First := Next;
                     end;
                  end if;
               end loop;
            end loop;
         end loop;
         for W of First loop
            Add (1, W);
         end loop;

         while not Queue.Is_Empty and then not Too_Big loop
            declare
               I : constant Positive := Queue.First_Element;
            begin
               Queue.Delete_First;
               while Done (I) < Natural (In_W (I).Length)
                 and then not Too_Big
               loop
                  Done (I) := Done (I) + 1;
                  declare
                     Outs : World_Vectors.Vector;
                     C    : constant Instr := Code (I);
                  begin
                     Step (In_W (I) (Done (I)), I, Outs);
                     for W of Outs loop
                        Prune (W, Live_Out (I));
                        case C.Op is
                           when Op_End =>
                              null;
                           when Op_Jump =>
                              Add (Labels (C.Target), W);
                           when Op_Branch =>
                              if I < N_Instr then
                                 Add (I + 1, W);
                              end if;
                              Add (Labels (C.Target), W);
                           when others =>
                              if I < N_Instr then
                                 Add (I + 1, W);
                              end if;
                        end case;
                     end loop;
                  end;
               end loop;
            end;
         end loop;
      end;

      if Too_Big then
         Diagnostics.Unimplemented
           (R.Pos, "derivation chain analysis of a subroutine with this"
            & " many choices (§8.1.1)");
         return;
      end if;

      declare
         Any_Sure : constant Boolean :=
           (for some X of Reports => not X.Unsure);
         Sorted   : Report_Vectors.Vector;

         function Before (A, B : Report) return Boolean is
            LA, CA, LB, CB : Positive;
         begin
            Source_Map.Line_Col (Get (A.At_N).Pos, LA, CA);
            Source_Map.Line_Col (Get (B.At_N).Pos, LB, CB);
            return LA < LB or else (LA = LB and then CA < CB)
              or else (LA = LB and then CA = CB
                       and then A.Message < B.Message);
         end Before;
         package Sorting is new Report_Vectors.Generic_Sorting (Before);
      begin
         for X of Reports loop
            if X.Unsure /= Any_Sure then
               Sorted.Append (X);
            end if;
         end loop;
         Sorting.Sort (Sorted);
         --  한 접근의 충돌은 하나만 알린다
         declare
            I : Positive := 2;

            function Kind_Of (X : Report) return String is
              (To_String (Head (X.Message, 20)));
         begin
            while I <= Sorted.Last_Index loop
               if Sorted (I).At_N = Sorted (I - 1).At_N
                 and then Kind_Of (Sorted (I)) = Kind_Of (Sorted (I - 1))
                 and then (Kind_Of (Sorted (I)) in "this access conflict"
                                                 | "this invocation stor"
                           or else Kind_Of (Sorted (I)) (1 .. 14)
                                   = "no route takes")
               then
                  Sorted.Delete (I);
               else
                  I := I + 1;
               end if;
            end loop;
         end;
         for X of Sorted loop
            if X.Unsure then
               Diagnostics.Unimplemented
                 (Get (X.At_N).Pos, "precise derivation chain analysis"
                  & " across visits here (§8.1.1)");
               exit;
            end if;
            Diagnostics.Error (Get (X.At_N).Pos,
                               To_String (X.Message & Rep_Note));
         end loop;
      end;
   end Check_Once;

   --  §4.10, §8.1: 제네릭 프레임은 모든 자격 있는 해석에서 chain rules를
   --  지켜야 한다. 참조일 수 있는 타입 매개변수가 referent로만 나오면
   --  그 안의 참조에는 그 타입의 값을 적재해야만 닿으므로 판정이 해석에
   --  따라 달라지지 않는다. 값으로 나오면 그 값은 본문이 들여다볼 수 없는
   --  묶음이고, 본문이 그것으로 하는 일(옮기기, 복사, 인자, 반환, 저장)은
   --  그 안의 참조마다 똑같다. 그래서 매개변수마다 참조가 없는 타입과
   --  tribe·mut이 다른 참조 하나씩을 대표로 삼아 그 모든 조합에서 본다.
   --  대표는 모두 자격 있는 해석이므로 거기서 찾은 위반은 위반이다.
   procedure Check_Body (Fn : Node_Id) is
      R  : constant Node := Get (Fn);
      FT : constant Type_Rec :=
        Get (Type_Id (Symbols.Get (Symbols.Symbol_Id (R.Sym)).Ty));
      Open : Type_Vectors.Vector;
      Max_Combos : constant := 125;
   begin
      Rep_Params.Clear;
      Rep_Args.Clear;
      Rep_Note := Null_Unbounded_String;
      if Open_Values (R.B) or else Open_Values (R.List) then
         for P of FT.Generics loop
            if Open_Value (P) then
               Open.Append (P);
            end if;
         end loop;
      end if;
      --  의존 매개변수: 배열 길이의 대표로 1과 2 (원소 사이를 보도록)
      for P of FT.Generics loop
         if Is_Dep (P) then
            Open.Append (P);
         end if;
      end loop;
      if Open.Is_Empty then
         Check_Once (Fn);
         return;
      end if;
      declare
         Base : constant Type_Id := Builtin ("ui1");
         function Cands (P : Type_Id) return Type_Vectors.Vector is
            V : Type_Vectors.Vector;
         begin
            if Is_Dep (P) then
               V.Append (Value_Of (Get (P).Target, 1));
               V.Append (Value_Of (Get (P).Target, 2));
               return V;
            end if;
            V.Append (Base);
            V.Append (Ref (Base, Shared));
            V.Append (Ref (Base, Shared, (Mut => True, others => <>)));
            if not Get (P).Bound_Copyable then
               V.Append (Ref (Base, Exclusive));
               V.Append (Ref (Base, Exclusive, (Mut => True, others => <>)));
            end if;
            return V;
         end Cands;
         Total : Natural := 1;
         Failures : constant Natural := Diagnostics.Failures;
      begin
         for P of Open loop
            Total := Total * Natural (Cands (P).Length);
         end loop;
         if Total > Max_Combos then
            Diagnostics.Unimplemented
              (R.Pos, "chain rules of generic subroutines with this many"
               & " type parameters that may be references (§4.10,"
               & " §8.1.1)");
            return;
         end if;
         for K in 0 .. Total - 1 loop
            declare
               Code_K : Natural := K;
            begin
               Rep_Params := Open;
               Rep_Args.Clear;
               Rep_Note := To_Unbounded_String (" (where");
               for P of Open loop
                  declare
                     C : constant Type_Vectors.Vector := Cands (P);
                     A : constant Type_Id :=
                       C (Code_K mod Natural (C.Length) + 1);
                  begin
                     Code_K := Code_K / Natural (C.Length);
                     Rep_Args.Append (A);
                     Append (Rep_Note,
                             (if Rep_Args.Length > 1 then "," else "")
                             & " " & Idents.Image (Get (P).Param_Name)
                             & " is '" & Image (A) & "'");
                  end;
               end loop;
               Append (Rep_Note, ")");
               Check_Once (Fn);
               exit when Diagnostics.Failures /= Failures;
            end;
         end loop;
         Rep_Params.Clear;
         Rep_Args.Clear;
         Rep_Note := Null_Unbounded_String;
      end;
   end Check_Body;

end Derivation;
