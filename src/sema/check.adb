with Ada.Containers.Indefinite_Ordered_Maps;
with Ada.Containers.Ordered_Maps;
with Ada.Containers.Indefinite_Ordered_Sets;
with Ada.Containers.Ordered_Sets;
with Ada.Containers;
with Ada.Strings.Fixed;
with Ada.Strings.Unbounded;
with Derivation;
with Diagnostics;
with Floats;
with Flow;
with Idents;
with KSA;
with Names;
with Tokens;

package body Check is

   use Ada.Numerics.Big_Numbers.Big_Integers;
   use Ada.Strings.Unbounded;
   use AST;
   use Symbols;
   use Tokens;
   use Types;
   use type Idents.Ident;
   use type Ada.Containers.Count_Type;

   ---------------------------------------------------------------------
   --  분석 상태

   type Loop_Entry is record
      Node     : Node_Id;
      Label    : Idents.Ident;
      Expected : Type_Id := No_Type;
      Is_Block : Boolean := False;   --  Targets: express 없이 겨누는 블록
   end record;
   package Loop_Vectors is new Ada.Containers.Vectors (Positive, Loop_Entry);

   Fn_Ret        : Type_Id := No_Type;

   --  impl 블록 안에서 selftype이 가리키는 타입 (§9.2)
   Current_Selftype : Type_Id := No_Type;
   Impl_Generics    : Type_Vectors.Vector;

   --  제네릭 impl 블록의 implanted subroutine → 그 블록의 (열린) 대상 타입
   package Target_Maps is new Ada.Containers.Ordered_Maps (Natural, Type_Id);
   Impl_Targets : Target_Maps.Map;

   --  inherent impl 블록이 타입마다 들인 implanted subroutine (§9.1)
   package Item_Maps is new Ada.Containers.Ordered_Maps
     (Long_Long_Integer, Symbol_Id);
   Impl_Items : Item_Maps.Map;

   function Item_Key (T : Type_Id; Name : Idents.Ident)
                      return Long_Long_Integer is
     (Long_Long_Integer (T) * 2 ** 32 + Long_Long_Integer (Name));

   --  protocol (§9.3): selftype 매개변수, bound, 항목
   type Protocol_Info is record
      Self    : Type_Id := No_Type;
      Supers  : Type_Vectors.Vector;   --  protocol 심볼 번호
      Methods : Item_Maps.Map;         --  이름(Item_Key (0, 이름)) → 심볼
      Consts  : Item_Maps.Map;         --  implanted constant (§9.3)
      Builtins : Id_Vectors.Vector;    --  bound 목록의 내장 bound 이름
      --  제네릭 protocol (§9.3): 선언의 심볼, 그 매개변수, 이 인스턴스의
      --  인자 (선언 자신이면 Args = Gens)
      Origin   : Natural := 0;
      Gens     : Type_Vectors.Vector;
      Args     : Type_Vectors.Vector;
   end record;

   --  protocol의 implanted constant → 그것을 주는 impl의 상수들, 그리고
   --  (T impl P)::c에서 T가 열린 타입일 때 그 T (인스턴스에서 고른다)
   package Sym_List_Maps is new Ada.Containers.Ordered_Maps
     (Natural, Id_Vectors.Vector, "<", Id_Vectors."=");
   Const_Impls : Sym_List_Maps.Map;
   package Qual_Maps is new Ada.Containers.Ordered_Maps (Node_Id, Type_Id);
   Qual_Selves : Qual_Maps.Map;
   --  타입 매개변수의 bound 원소 차례 (§4.10.2 zone 3): protocol은 그
   --  심볼, 내장 bound는 음수 (-1 integer, -2 numeric, -3 primitive,
   --  -4 copyable, -5 atomic, -6 transact, -7 variadic)
   package Int_Vectors is new Ada.Containers.Vectors (Positive, Integer);
   package Order_Maps is new Ada.Containers.Ordered_Maps
     (Type_Id, Int_Vectors.Vector, "<", Int_Vectors."=");
   Bound_Order : Order_Maps.Map;
   package Order_Vectors is new Ada.Containers.Vectors
     (Positive, Int_Vectors.Vector, Int_Vectors."=");

   --  값으로 쓴 제네릭 서브루틴: lowered 진입점을 낸다 (§4.10.2)
   package Nat_Sets is new Ada.Containers.Ordered_Sets (Natural);
   Lowered_Values : Nat_Sets.Set;
   --  제네릭 protocol impl 블록·blanket impl이 준 서브루틴
   Blanket_Item_Syms : Nat_Sets.Set;
   --  제네릭 서브루틴 포인터를 거친 호출에 적은 제네릭 인자
   package List_Maps is new Ada.Containers.Ordered_Maps (Node_Id, List_Id);
   Pointer_Args : List_Maps.Map;

   --  impl의 상수에 주석이 없을 때 protocol이 정한 타입
   Const_Expected : Qual_Maps.Map;

   --  대상 타입이 인스턴스가 아닌 제네릭 inherent impl (impl(T) T,
   --  impl(T) &T, …): 항목은 Impl_Items의 Item_Key (Target, 이름)에 (§9.1)
   type Blanket is record
      Target   : Type_Id;
      Generics : Type_Vectors.Vector;
   end record;
   package Blanket_Vectors is new Ada.Containers.Vectors (Positive, Blanket);
   Blankets : Blanket_Vectors.Vector;
   --  T::item 경로에서 그 T (impl 매개변수를 정한다)
   Path_Selves : Qual_Maps.Map;
   package Protocol_Maps is new Ada.Containers.Ordered_Maps
     (Natural, Protocol_Info);
   Protocols : Protocol_Maps.Map;

   --  protocol 인스턴스 P[args]의 심볼 (§9.3): 선언과 인자로 찾는다
   package Inst_Key_Maps is new Ada.Containers.Indefinite_Ordered_Maps
     (String, Natural);
   Proto_Instances : Inst_Key_Maps.Map;
   --  인스턴스의 항목 → 선언의 항목
   package Origin_Maps is new Ada.Containers.Ordered_Maps (Natural, Natural);
   Item_Origin : Origin_Maps.Map;

   --  경로가 가리키는 protocol (인자가 있으면 그 인스턴스), 아니면
   --  No_Symbol (아래에 정의)
   function Protocol_Path (Path : Node_Id) return Symbols.Symbol_Id;
   --  Protocol_Path가 이미 알렸는가 (인자 수, bound)
   package Bound_Query_Maps is new Ada.Containers.Ordered_Maps
     (Node_Id, Bound_Result);
   Bound_Queries : Bound_Query_Maps.Map;

   Path_Reported : Boolean := False;
   function Instantiate_Protocol (P : Natural; Args : Type_Vectors.Vector)
                                  return Natural;

   --  protocol impl 블록 (§9.4): (타입, protocol)마다 들인 서브루틴
   package Impl_Maps is new Ada.Containers.Ordered_Maps
     (Long_Long_Integer, Item_Maps.Map, "<", Item_Maps."=");
   Proto_Impls : Impl_Maps.Map;

   --  impl(…) 매개변수가 있는 protocol impl 블록 (§9.1, §9.4): 대상 타입에
   --  맞춰 보아 그 타입 위에 있다
   type Proto_Blanket is record
      Target   : Type_Id;
      Generics : Type_Vectors.Vector;
      P        : Natural;
      Items    : Item_Maps.Map;
   end record;
   package Proto_Blanket_Vectors is new Ada.Containers.Vectors
     (Positive, Proto_Blanket);
   Proto_Blankets : Proto_Blanket_Vectors.Vector;

   --  Target이 Gens로 T에 맞으면 True와 그 인자 (Unify 뒤에 정의)
   function Blanket_Match (Target : Type_Id; Gens : Type_Vectors.Vector;
                           T : Type_Id; Args : out Type_Vectors.Vector)
                           return Boolean;

   --  블록 B가 T 위에서 P를 implant하는가: 대상 타입과 protocol 인자를
   --  함께 맞춘다 (§9.1)
   function Blanket_Match_P (B : Proto_Blanket; T : Type_Id; P : Natural;
                             Args : out Type_Vectors.Vector) return Boolean;

   --  T 위의 P의 제네릭 impl 블록: 없으면 0
   function Find_Proto_Blanket (T : Type_Id; P : Natural;
                                Args : out Type_Vectors.Vector)
                                return Natural is
   begin
      for I in 1 .. Natural (Proto_Blankets.Length) loop
         if Blanket_Match_P (Proto_Blankets (I), T, P, Args) then
            return I;
         end if;
      end loop;
      Args.Clear;
      return 0;
   end Find_Proto_Blanket;

   function Has_Impl (T : Type_Id; P : Natural) return Boolean;

   --  subject bound (§9.4.2): 서브루틴 선언 → (subject, protocol) 들, 그리고
   --  지금 검사하는 본문에서 witnessed인 것
   type Subject is record
      T : Type_Id;
      P : Natural;
   end record;
   package Subject_Vectors is new Ada.Containers.Vectors (Positive, Subject);
   package Subject_Maps is new Ada.Containers.Ordered_Maps
     (Node_Id, Subject_Vectors.Vector, "<", Subject_Vectors."=");
   Fn_Subjects      : Subject_Maps.Map;
   Current_Subjects : Subject_Vectors.Vector;

   --  protocol 항목의 심볼 → 그 protocol
   package Owner_Maps is new Ada.Containers.Ordered_Maps (Natural, Natural);
   Method_Owner : Owner_Maps.Map;

   function Impl_Key (T : Type_Id; P : Natural) return Long_Long_Integer is
     (Long_Long_Integer (T) * 2 ** 32 + Long_Long_Integer (P));

   --  P가 Q를 entail하는가 (P 자신 포함, §9.3.1)
   function Entails (P, Q : Natural) return Boolean is
   begin
      if P = Q then
         return True;
      elsif not Protocols.Contains (P) then
         return False;
      end if;
      for S of Protocols (P).Supers loop
         if Entails (Natural (S), Q) then
            return True;
         end if;
      end loop;
      return False;
   end Entails;

   --  P가 내장 bound Name을 entail하는가 (§9.3.1)
   function Entails_Builtin (P : Natural; Name : String) return Boolean is
   begin
      if not Protocols.Contains (P) then
         return False;
      end if;
      for B of Protocols (P).Builtins loop
         if Idents.Image (Idents.Ident (B)) = Name then
            return True;
         end if;
      end loop;
      for S of Protocols (P).Supers loop
         if Entails_Builtin (Natural (S), Name) then
            return True;
         end if;
      end loop;
      return False;
   end Entails_Builtin;

   function Owner_Of (S : Symbols.Symbol_Id) return Natural is
     (if Method_Owner.Contains (Natural (S)) then Method_Owner (Natural (S))
      else 0);

   function Supers_Of (P : Natural) return Types.Type_Vectors.Vector is
     (if Protocols.Contains (P) then Protocols (P).Supers
      else Type_Vectors.Empty_Vector);

   function Items_Of (P : Natural) return Types.Type_Vectors.Vector is
      R    : Type_Vectors.Vector;
      Decl : constant Node :=
        Nodes (Symbols.Get (Symbol_Id (P)).Decl);
   begin
      for I in 1 .. Decl.List.Count loop
         if Nodes (Positive (Item (Decl.List, I))).Kind = N_Fn then
            --  인스턴스면 그 인스턴스의 항목 (§9.3)
            R.Append (Type_Id (Protocols.Element (P).Methods.Element
                                 (Item_Key (0, Nodes (Positive
                                    (Item (Decl.List, I))).Name))));
         end if;
      end loop;
      return R;
   end Items_Of;

   function Consts_Of (P : Natural) return Types.Type_Vectors.Vector is
      R    : Type_Vectors.Vector;
      Decl : constant Node :=
        Nodes (Symbols.Get (Symbol_Id (P)).Decl);
   begin
      for I in 1 .. Decl.List.Count loop
         if Nodes (Positive (Item (Decl.List, I))).Kind = N_Static then
            R.Append (Type_Id (Protocols.Element (P).Consts.Element
                                 (Item_Key (0, Nodes (Positive
                                    (Item (Decl.List, I))).Name))));
         end if;
      end loop;
      return R;
   end Consts_Of;

   function Bound_Elements (P : Types.Type_Id) return Bound_Codes is
      O : constant Int_Vectors.Vector :=
        (if Bound_Order.Contains (P) then Bound_Order (P)
         else Int_Vectors.Empty_Vector);
      R : Bound_Codes (1 .. Natural (O.Length));
   begin
      for I in R'Range loop
         R (I) := O (I);
      end loop;
      return R;
   end Bound_Elements;

   function Runtime_Fn (Name : String) return Symbols.Symbol_Id is
   begin
      for U of Runtime_Units loop
         declare
            L : constant List_Id := Nodes (Positive (U)).List;
         begin
            for I in 1 .. L.Count loop
               if Nodes (Positive (Item (L, I))).Kind = N_Fn
                 and then Idents.Image (Nodes (Positive (Item (L, I))).Name)
                          = Name
               then
                  return Symbol_Id (Nodes (Positive (Item (L, I))).Sym);
               end if;
            end loop;
         end;
      end loop;
      return No_Symbol;
   end Runtime_Fn;

   function Has_Subjects (N : AST.Node_Id) return Boolean is
     (Fn_Subjects.Contains (N) and then not Fn_Subjects (N).Is_Empty);

   function Subjects_Of (N : AST.Node_Id) return Subject_Pair_Vectors.Vector
   is
      R : Subject_Pair_Vectors.Vector;
   begin
      if Fn_Subjects.Contains (N) then
         for X of Fn_Subjects (N) loop
            R.Append (Subject_Pair'(X.T, X.P));
         end loop;
      end if;
      return R;
   end Subjects_Of;

   function Is_Lowered_Value (S : Symbols.Symbol_Id) return Boolean is
     (Lowered_Values.Contains (Natural (S)));

   function Proto_Gens (S : Symbols.Symbol_Id)
                        return Types.Type_Vectors.Vector is
     (if Method_Owner.Contains (Natural (S))
      then Protocols (Method_Owner (Natural (S))).Gens
      else Type_Vectors.Empty_Vector);

   function Proto_Args (S : Symbols.Symbol_Id)
                        return Types.Type_Vectors.Vector is
     (if Method_Owner.Contains (Natural (S))
      then Protocols (Method_Owner (Natural (S))).Args
      else Type_Vectors.Empty_Vector);

   function Instance_Item (S : Symbols.Symbol_Id;
                           Args : Types.Type_Vectors.Vector)
                           return Symbols.Symbol_Id
   is
      O   : constant Natural := Protocols (Method_Owner (Natural (S))).Origin;
      X   : constant Natural := Instantiate_Protocol (O, Args);
      Key : constant Long_Long_Integer :=
        Item_Key (0, Symbols.Get (S).Name);
   begin
      if Protocols (X).Methods.Contains (Key) then
         return Protocols (X).Methods (Key);
      end if;
      return Protocols (X).Consts (Key);
   end Instance_Item;

   function Is_Open_Protocol (P : Natural) return Boolean is
     (Protocols.Contains (P)
      and then (for some A of Protocols (P).Args => Is_Open (A)));

   function Substitute_Protocol
     (P : Natural; Params, Args : Types.Type_Vectors.Vector) return Natural
   is
   begin
      if not Is_Open_Protocol (P) then
         return P;
      end if;
      declare
         A : Type_Vectors.Vector := Protocols (P).Args;
      begin
         for E of A loop
            E := Substitute (E, Params, Args);
         end loop;
         return Instantiate_Protocol (Protocols.Element (P).Origin, A);
      end;
   end Substitute_Protocol;

   function Has_Consts (P : Natural) return Boolean is
     (Protocols.Contains (P) and then not Protocols (P).Consts.Is_Empty);

   function Is_Proto_Const (S : Symbols.Symbol_Id) return Boolean is
     (Method_Owner.Contains (Natural (S))
      and then Symbols.Get (S).Kind = Sym_Static);

   function Qual_Self (N : AST.Node_Id) return Types.Type_Id is
     (if Qual_Selves.Contains (N) then Qual_Selves (N) else No_Type);

   --  T에 P의 implantation이 witnessed되는가 (§9.4.2)
   function Witnessed (T : Type_Id; P : Natural) return Boolean is
   begin
      if Kind (T) = Ty_Param then
         return (for some Q of Get (T).Protocols => Entails (Natural (Q), P));
      elsif Kind (T) = Ty_Dyn then
         return Entails (Get (T).Index, P);
      end if;
      return Has_Impl (T, P);
   end Witnessed;

   --  지금 따지는 (T, P): 자기 자신을 거쳐서만 성립하는 impl은 없다
   --  (impl(T) T as P처럼 되도는 것, §9.4)
   package Key_Sets is new Ada.Containers.Ordered_Sets (Long_Long_Integer);
   In_Progress : Key_Sets.Set;

   --  구체 타입 T에 P의 impl 블록이 있는가
   function Has_Impl (T : Type_Id; P : Natural) return Boolean is
      Args : Type_Vectors.Vector;
      R    : Boolean;
      K    : constant Long_Long_Integer := Impl_Key (T, P);
   begin
      if Proto_Impls.Contains (K)
        or else (for some S of Current_Subjects =>
                   S.T = T and then Entails (S.P, P))
      then
         return True;
      elsif In_Progress.Contains (K) then
         return False;
      end if;
      In_Progress.Insert (K);
      R := Find_Proto_Blanket (T, P, Args) /= 0;
      In_Progress.Delete (K);
      return R;
   end Has_Impl;

   function Is_Protocol_Method (S : Symbols.Symbol_Id) return Boolean is
     (Method_Owner.Contains (Natural (S)));

   --  protocol 메서드 S를 타입 T에 대해: impl 블록이 준 서브루틴, 없으면
   --  0 (기본 본문을 쓴다)
   function Impl_Method (S : Symbols.Symbol_Id; T : Types.Type_Id)
                         return Symbols.Symbol_Id
   is
      P   : constant Natural := Method_Owner (Natural (S));
      Key : constant Long_Long_Integer :=
        Item_Key (0, Symbols.Get (S).Name);
   begin
      --  P를 entail하는 protocol의 impl을 찾지 않고 P의 impl에서만
      if Proto_Impls.Contains (Impl_Key (T, P)) then
         if Proto_Impls (Impl_Key (T, P)).Contains (Key) then
            return Proto_Impls (Impl_Key (T, P)) (Key);
         end if;
         return No_Symbol;
      end if;
      declare
         Args : Type_Vectors.Vector;
         I    : constant Natural := Find_Proto_Blanket (T, P, Args);
      begin
         if I /= 0 and then Proto_Blankets (I).Items.Contains (Key) then
            return Proto_Blankets (I).Items (Key);
         end if;
      end;
      return No_Symbol;
   end Impl_Method;

   function Impl_Args (S : Symbols.Symbol_Id; T : Types.Type_Id)
                       return Types.Type_Vectors.Vector
   is
      Args : Type_Vectors.Vector;
   begin
      if Proto_Impls.Contains (Impl_Key (T, Method_Owner (Natural (S)))) then
         return Type_Vectors.Empty_Vector;
      elsif Find_Proto_Blanket (T, Method_Owner (Natural (S)), Args) = 0 then
         return Type_Vectors.Empty_Vector;
      end if;
      return Args;
   end Impl_Args;

   --  접근 없이 객체만 가리키는 객체 식: 참조 만들기의 피연산자와 그
   --  receiver 열 (§6.3.5, §6.4.4). 이들을 거치는 접근의 airside 요구는
   --  실제로 접근하는 구성에서 따진다.
   No_Access : AST.Id_Vectors.Vector;
   Airside_Depth : Natural := 0;
   Loops         : Loop_Vectors.Vector;

   --  express가 겨눌 수 있는 구성: 블록, 레이블 있는 if·match (§7.8)
   Targets       : Loop_Vectors.Vector;
   Body_Block    : Node_Id := No_Node;   --  서브루틴 본문

   --  구성마다 express나 값 있는 break가 공급한 값의 공통 타입
   package Supply_Maps is new Ada.Containers.Ordered_Maps (Node_Id, Type_Id);
   Supplies : Supply_Maps.Map;

   package Ident_Vectors is new Ada.Containers.Vectors
     (Positive, Idents.Ident, Idents."=");
   Heads : Ident_Vectors.Vector;  --  조건식을 검사 중인 while의 label

   --  검사 중인 filter clause의 갈래가 묶은 이름 (§7.4)
   Filter_Syms : AST.Id_Vectors.Vector;

   function Get (N : Node_Id) return Node is (Nodes (Positive (N)));

   procedure Set_Type (N : Node_Id; T : Type_Id) is
   begin
      Nodes (Positive (N)).Ty := Natural (T);
   end Set_Type;

   function Type_Of (N : Node_Id) return Type_Id is
     (Type_Id (Nodes (Positive (N)).Ty));

   procedure Error (N : Node_Id; Message : String) is
   begin
      Diagnostics.Error (Get (N).Pos, Message);
   end Error;

   type Natural_Array is array (Positive range <>) of Natural;

   procedure Unimplemented (N : Node_Id; What : String) is
   begin
      Diagnostics.Unimplemented (Get (N).Pos, What);
   end Unimplemented;

   function Quote (T : Type_Id) return String is ("'" & Image (T) & "'");

   function Img (N : Integer) return String is
     (Ada.Strings.Fixed.Trim (N'Image, Ada.Strings.Left));

   ---------------------------------------------------------------------
   --  정수 리터럴 값 (§3.5.1)

   function Digit_Value (C : Character) return Natural is
     (case C is
        when '0' .. '9' => Character'Pos (C) - Character'Pos ('0'),
        when 'a' .. 'f' => Character'Pos (C) - Character'Pos ('a') + 10,
        when others     => Character'Pos (C) - Character'Pos ('A') + 10);

   function Int_Value (N : Node_Id) return Big_Integer is
      Text  : constant String := To_String (Get (N).Text);
      Neg   : constant Boolean := Text (Text'First) = '-';
      First : Positive := Text'First + (if Neg then 1 else 0);
      Base  : Positive := 10;
      V     : Big_Integer := 0;
   begin
      if Get (N).Kind = N_Char_Lit then
         return To_Big_Integer (Character'Pos (Text (Text'First)));
      end if;
      if Text'Last >= First + 1 and then Text (First) = '0' then
         case Text (First + 1) is
            when 'b' | 'B' => Base := 2;
            when 'q' | 'Q' => Base := 4;
            when 'o' | 'O' => Base := 8;
            when 'x' | 'X' => Base := 16;
            when others    => null;
         end case;
         if Base /= 10 then
            First := First + 2;
         end if;
      end if;
      for C of Text (First .. Text'Last) loop
         if C /= '_' then
            V := V * To_Big_Integer (Base)
              + To_Big_Integer (Digit_Value (C));
         end if;
      end loop;
      return (if Neg then -V else V);
   end Int_Value;

   --  정수처럼 다룰 수 있는 열린 타입: integer나 primitive bound (§9.7)
   function Int_Param (T : Type_Id) return Boolean is
     (T /= No_Type and then Kind (T) = Ty_Param
      and then (Get (T).Bound_Integer or else Get (T).Bound_Primitive));

   function Int_Like (T : Type_Id) return Boolean is
     (Is_Int (T) or else Int_Param (T));

   --  numeric bound를 만족하는 닫힌 타입: 정수와 부동소수점 (§9.7.1)
   function Numeric (T : Type_Id) return Boolean is
     (Int_Like (T) or else Is_Float (T)
      or else (Kind (T) = Ty_Param and then Get (T).Bound_Numeric));

   Default_Float : constant Type_Id := Float_Type (8, 23);  --  §3.5.2

   function Fits (V : Big_Integer; T : Type_Id) return Boolean is
      Bits : constant Natural := 8 * Get (T).Cells;
   begin
      if Kind (T) = Ty_Param then
         --  모든 자격 있는 해석에서 들어가는 값만 (ui1과 si1 모두)
         return V >= To_Big_Integer (0)
           and then V < To_Big_Integer
                          (if Get (T).Bound_Primitive then 256 else 128);
      elsif Get (T).Signed then
         return V >= -(2 ** (Bits - 1)) and then V < 2 ** (Bits - 1);
      end if;
      return V >= 0 and then V < 2 ** Bits;
   end Fits;

   ---------------------------------------------------------------------
   --  타입 해석

   function Resolve_Type (N : Node_Id) return Type_Id;
   function Canonical_Fn (T : Type_Id) return Type_Id;

   --  제네릭 인자: P가 의존 매개변수면 그 값 (§4.10)
   function Resolve_Arg (N : Node_Id; P : Type_Id) return Type_Id;
   function Resolve_Arg (N : Node_Id; Ps : Type_Vectors.Vector; I : Positive)
                         return Type_Id;

   ---------------------------------------------------------------------
   --  제네릭 (§4.10)

   type Generic_Binding is record
      Name : Idents.Ident;
      T    : Type_Id;
   end record;
   package Generic_Vectors is new Ada.Containers.Vectors
     (Positive, Generic_Binding);
   Generic_Scope : Generic_Vectors.Vector;  --  보이는 타입 매개변수

   function Generic_Lookup (Name : Idents.Ident) return Type_Id is
   begin
      for I in reverse 1 .. Natural (Generic_Scope.Length) loop
         if Generic_Scope (I).Name = Name then
            return Generic_Scope (I).T;
         end if;
      end loop;
      return No_Type;
   end Generic_Lookup;

   procedure Push_Generics (Params : Type_Vectors.Vector) is
   begin
      for P of Params loop
         Generic_Scope.Append (Generic_Binding'(Get (P).Param_Name, P));
      end loop;
   end Push_Generics;

   procedure Pop_Generics (Params : Type_Vectors.Vector) is
   begin
      Generic_Scope.Set_Length
        (Generic_Scope.Length - Params.Length);
   end Pop_Generics;

   --  generic_clause의 타입 매개변수를 만든다 (Owner는 그 선언)
   function Make_Generics (Clause : Node_Id; Owner : Node_Id)
                           return Type_Vectors.Vector
   is
      R      : Type_Vectors.Vector;
   begin
      if Clause = No_Node then
         return R;
      end if;
      for I in 1 .. Get (Clause).List.Count loop
         if Get (Item (Get (Clause).List, I)).Flags (F_Let) then
            --  의존 매개변수 (§4.10)
            declare
               G  : constant Node := Get (Item (Get (Clause).List, I));
               VT : constant Type_Id := Resolve_Type (G.A);
            begin
               if Kind (VT) in Ty_Ref | Ty_Slice | Ty_Param
                 or else (Kind (VT) /= Ty_Error and then not Is_Copyable (VT))
               then
                  --  §4.10: 닫힌, 복사할 수 있는, 참조를 담지 않는 타입
                  Error (Item (Get (Clause).List, I), "the type of a"
                         & " dependence parameter shall be a closed copyable"
                         & " type without references, not " & Quote (VT));
               elsif Kind (VT) /= Ty_Error and then not Is_Int (VT) then
                  Unimplemented (Item (Get (Clause).List, I),
                                 "dependence parameters of type "
                                 & Quote (VT) & " (§4.10)");
               end if;
               R.Append (Dep_Param (Natural (Owner), I, G.Name, VT));
               Push_Generics (Type_Vectors.To_Vector (R.Last_Element, 1));
               goto Next_Generic;
            end;
         end if;
         declare
            G : constant Node := Get (Item (Get (Clause).List, I));
            Int_B, Num_B, Prim_B, Copy_B : Boolean := False;
            Atom_B, Trans_B, Var_B       : Boolean := False;
            Protos : Type_Vectors.Vector;
            Order  : Int_Vectors.Vector;   --  bound 원소의 차례 (§4.10.2)
         begin
            for J in 1 .. G.List.Count loop
               declare
                  B    : constant Node := Get (Item (G.List, J));
                  Name : constant String :=
                    (if B.Name = Idents.No_Ident then ""
                     else Idents.Image (B.Name));
               begin
                  if Name = "integer" then
                     Int_B := True;
                     Order.Append (-1);
                  elsif Name = "numeric" then
                     Num_B := True;
                     Order.Append (-2);
                  elsif Name = "primitive" then
                     Prim_B := True;
                     Order.Append (-3);
                  elsif Name = "copyable" then
                     Copy_B := True;
                     Order.Append (-4);
                  elsif Name = "atomic" then
                     Atom_B := True;
                     Order.Append (-5);
                  elsif Name = "transact" then
                     Trans_B := True;
                     Order.Append (-6);
                  elsif Name = "variadic" then
                     Var_B := True;
                     Order.Append (-7);
                  elsif Name /= "" then
                     Unimplemented (Item (G.List, J), "the built-in bound '"
                                    & Name & "' (§9.7)");
                  else
                     declare
                        S : constant Symbol_Id := Protocol_Path (B.A);
                     begin
                        if S = No_Symbol then
                           if not Path_Reported then
                              Error (Item (G.List, J), "the path of a bound"
                                     & " element shall denote a protocol");
                           end if;
                        else
                           Protos.Append (Type_Id (S));
                           Order.Append (Integer (S));
                        end if;
                     end;
                  end if;
               end;
            end loop;
            --  protocol이 entail하는 내장 bound도 그 매개변수에 (§9.3.1)
            for Q of Protos loop
               Int_B := Int_B
                 or else Entails_Builtin (Natural (Q), "integer");
               Num_B := Num_B
                 or else Entails_Builtin (Natural (Q), "numeric");
               Prim_B := Prim_B
                 or else Entails_Builtin (Natural (Q), "primitive");
               Copy_B := Copy_B
                 or else Entails_Builtin (Natural (Q), "copyable");
               Atom_B := Atom_B
                 or else Entails_Builtin (Natural (Q), "atomic");
               Trans_B := Trans_B
                 or else Entails_Builtin (Natural (Q), "transact");
               Var_B := Var_B
                 or else Entails_Builtin (Natural (Q), "variadic");
            end loop;
            R.Append (Type_Param (Natural (Owner), I, G.Name, Int_B, Num_B,
                                  Prim_B, Copy_B, Protos, Atom_B, Trans_B,
                                  Var_B));
            Bound_Order.Include (R.Last_Element, Order);
            --  뒤 매개변수의 bound가 앞 매개변수를 쓸 수 있다
            Push_Generics (Type_Vectors.To_Vector (R.Last_Element, 1));
         end;
         <<Next_Generic>>
      end loop;
      Pop_Generics (R);
      return R;
   end Make_Generics;

   --  impl(…) 매개변수의 bound에, 대상 타입 안에서 그 매개변수가 직접
   --  인자로 쓰인 자리마다 그 선언이 거는 bound를 더한다 (§9.1)
   function Inherit_Bounds (Gens : Type_Vectors.Vector; Target : Node_Id)
                            return Type_Vectors.Vector
   is
      R : constant Type_Vectors.Vector := Gens;

      procedure Merge (K : Positive; From : Type_Id) is
         G  : constant Type_Rec := Get (R (K));
         F  : constant Type_Rec := Get (From);
         PS : Type_Vectors.Vector := G.Protocols;
      begin
         for Q of F.Protocols loop
            if not PS.Contains (Q) then
               PS.Append (Q);
            end if;
         end loop;
         declare
            X : Type_Rec := G;
         begin
            X.Bound_Integer := G.Bound_Integer or else F.Bound_Integer;
            X.Bound_Numeric := G.Bound_Numeric or else F.Bound_Numeric;
            X.Bound_Primitive := G.Bound_Primitive or else F.Bound_Primitive;
            X.Bound_Copyable := G.Bound_Copyable or else F.Bound_Copyable;
            X.Bound_Atomic := G.Bound_Atomic or else F.Bound_Atomic;
            X.Bound_Transact := G.Bound_Transact or else F.Bound_Transact;
            X.Bound_Variadic := G.Bound_Variadic or else F.Bound_Variadic;
            X.Protocols := PS;
            Types.Set_Param (R (K), X);
         end;
         --  bound 원소의 차례: 앞의 것에 이어, 없는 것만 (§9.1)
         declare
            O : Int_Vectors.Vector :=
              (if Bound_Order.Contains (R (K)) then Bound_Order (R (K))
               else Int_Vectors.Empty_Vector);
         begin
            if Bound_Order.Contains (From) then
               for C of Bound_Order (From) loop
                  if not O.Contains (C) then
                     O.Append (C);
                  end if;
               end loop;
            end if;
            Bound_Order.Include (R (K), O);
         end;
      end Merge;

      function Param_Of (X : Node_Id) return Natural is
      begin
         if X /= No_Node and then Kind (X) = N_Path
           and then Get (X).List.Count = 1
           and then Get (Item (Get (X).List, 1)).List.Count = 0
         then
            for K in 1 .. Natural (Gens.Length) loop
               if Get (Gens (K)).Param_Name
                 = Get (Item (Get (X).List, 1)).Name
               then
                  return K;
               end if;
            end loop;
         end if;
         return 0;
      end Param_Of;

      procedure Walk (X : Node_Id) is
      begin
         if X = No_Node then
            return;
         end if;
         case Kind (X) is
            when N_Ref_Type | N_Slice_Type | N_Array_Type =>
               Walk (Get (X).A);
            when N_Path =>
               declare
                  P : constant Node := Get (X);
               begin
                  for I in 1 .. P.List.Count loop
                     declare
                        Seg : constant Node := Get (Item (P.List, I));
                        S   : constant Symbol_Id :=
                          (if I = 1 and then Seg.Kind = N_Segment
                           then Names.Lookup (Seg.Name) else No_Symbol);
                     begin
                        if Seg.List.Count > 0 and then S /= No_Symbol
                          and then
                            ((Symbols.Get (S).Kind = Sym_Type
                              and then Kind (Type_Id (Symbols.Get (S).Ty))
                                         = Ty_Composite
                              and then not Info (Type_Id (Symbols.Get (S).Ty))
                                             .Generics.Is_Empty)
                             or else (Symbols.Get (S).Kind = Sym_Protocol
                                      and then Protocols.Contains
                                                 (Natural (S))))
                        then
                           declare
                              Ps : constant Type_Vectors.Vector :=
                                (if Symbols.Get (S).Kind = Sym_Protocol
                                 then Protocols (Natural (S)).Gens
                                 else Info (Type_Id (Symbols.Get (S).Ty))
                                        .Generics);
                           begin
                              for J in 1 .. Natural'Min
                                (Seg.List.Count, Natural (Ps.Length))
                              loop
                                 if Param_Of (Item (Seg.List, J)) /= 0 then
                                    Merge (Param_Of (Item (Seg.List, J)),
                                           Ps (J));
                                 end if;
                              end loop;
                           end;
                        end if;
                        for J in 1 .. Seg.List.Count loop
                           Walk (Item (Seg.List, J));
                        end loop;
                     end;
                  end loop;
               end;
            when others =>
               null;
         end case;
      end Walk;
   begin
      Walk (Target);
      return R;
   end Inherit_Bounds;

   --  인자가 매개변수의 내장 bound를 만족하는가 (§9.7)
   --  atomicity set과 transactionality set: {(1, 1), (2, 2), (4, 4), (8, 8)}
   --  (§9.7.6, §9.7.7)
   function Atomic_Layout (T : Type_Id) return Boolean is
     (Kind (T) not in Ty_Error | Ty_Void | Ty_Never | Ty_Param | Ty_Dyn
      and then Is_Copyable (T)
      and then KSA.Size (T) in 1 | 2 | 4 | 8
      and then KSA.Align (T) mod KSA.Size (T) = 0);

   function Satisfies_Rec (Arg : Type_Id; P : Type_Rec) return Boolean;

   function Satisfies (Arg, Param : Type_Id) return Boolean is
     (Satisfies_Rec (Arg, Get (Param)));

   --  Ps의 인자가 Args일 때: bound의 protocol 인스턴스가 앞 매개변수를
   --  쓰면 그 인자로 바꾸어 본다 (§4.10)
   function Satisfies (Arg, Param : Type_Id;
                       Ps, Args : Type_Vectors.Vector) return Boolean
   is
      P : Type_Rec := Get (Param);
   begin
      for Q of P.Protocols loop
         if Protocols.Contains (Natural (Q))
           and then not Protocols (Natural (Q)).Args.Is_Empty
           and then (for some A of Protocols (Natural (Q)).Args => Is_Open (A))
         then
            declare
               A : Type_Vectors.Vector := Protocols (Natural (Q)).Args;
            begin
               for E of A loop
                  E := Substitute (E, Ps, Args);
               end loop;
               declare
                  O : constant Natural :=
                    Protocols.Element (Natural (Q)).Origin;
               begin
                  Q := Type_Id (Instantiate_Protocol (O, A));
               end;
            end;
         end if;
      end loop;
      return Satisfies_Rec (Arg, P);
   end Satisfies;

   function Satisfies_Rec (Arg : Type_Id; P : Type_Rec) return Boolean is
      A : constant Type_Rec := Get (Arg);
   begin
      if P.Dependence then
         return (A.Kind = Ty_Value and then A.Target = P.Target)
           or else (A.Kind = Ty_Param and then A.Dependence
                    and then A.Target = P.Target);
      elsif A.Kind = Ty_Value or else (A.Kind = Ty_Param and then A.Dependence)
      then
         return False;
      end if;
      if not (for all Q of P.Protocols => Witnessed (Arg, Natural (Q))) then
         return False;
      elsif A.Kind = Ty_Param then
         return (not P.Bound_Integer
                 or else A.Bound_Integer or else A.Bound_Primitive)
           and then (not P.Bound_Numeric
                     or else A.Bound_Numeric or else A.Bound_Integer
                     or else A.Bound_Primitive)
           and then (not P.Bound_Primitive or else A.Bound_Primitive)
           and then (not P.Bound_Copyable or else Is_Copyable (Arg))
           and then (not P.Bound_Atomic
                     or else A.Bound_Atomic or else A.Bound_Transact)
           and then (not P.Bound_Transact or else A.Bound_Transact)
           and then (not P.Bound_Variadic or else A.Bound_Variadic);
      end if;
      return (not P.Bound_Integer or else A.Kind = Ty_Int)
        and then (not P.Bound_Numeric or else A.Kind in Ty_Int | Ty_Float)
        and then (not (P.Bound_Atomic or else P.Bound_Transact)
                  or else Atomic_Layout (Arg))
        and then (not P.Bound_Variadic
                  or else (A.Kind = Ty_Composite
                           and then Info (Arg).Variadic_State))
        and then (not P.Bound_Primitive
                  or else (A.Kind = Ty_Int and then not A.Signed))
        and then (not P.Bound_Copyable or else Is_Copyable (Arg));
   end Satisfies_Rec;

   --  틀 T의 인스턴스를 만든다: 인자 수와 bound를 검사한다
   function Make_Instance (N : Node_Id; Template : Type_Id;
                           Args : Type_Vectors.Vector) return Type_Id
   is
      Ps : constant Type_Vectors.Vector := Info (Template).Generics;
   begin
      if Args.Length /= Ps.Length then
         Error (N, Quote (Template) & " takes" & Ps.Length'Image
                & " generic argument" & (if Ps.Length = 1 then "" else "s")
                & ", given" & Args.Length'Image);
         return Error_Type;
      end if;
      for I in 1 .. Natural (Args.Length) loop
         if Kind (Args (I)) = Ty_Error then
            return Error_Type;
         elsif not Satisfies (Args (I), Ps (I), Ps, Args) then
            Error (N, Quote (Args (I)) & " does not satisfy the bound of '"
                   & Idents.Image (Get (Ps (I)).Param_Name) & "'");
            return Error_Type;
         end if;
      end loop;
      return Instantiate (Template, Args);
   end Make_Instance;

   function Is_Template (T : Type_Id) return Boolean is
     (Kind (T) = Ty_Composite and then not Info (T).Generics.Is_Empty);

   --  T가 틀 Template의 인스턴스인가
   function Instance_Of (T, Template : Type_Id) return Boolean is
     (Kind (T) = Ty_Composite and then Kind (Template) = Ty_Composite
      and then Info (T).Template = Get (Template).Composite);

   --  P(타입 매개변수 Params가 나오는 타입)를 A에 맞추어 매개변수를 정한다
   procedure Unify (P, A : Type_Id; Params : Type_Vectors.Vector;
                    Args : in out Type_Vectors.Vector) is
      PR : Type_Rec;
      AR : Type_Rec;
   begin
      if P = No_Type or else A = No_Type or else Kind (A) = Ty_Error then
         return;
      end if;
      PR := Get (P);
      AR := Get (A);
      if PR.Kind = Ty_Param then
         for I in 1 .. Natural (Params.Length) loop
            if Params (I) = P and then Args (I) = No_Type then
               Args.Replace_Element (I, A);
            end if;
         end loop;
         return;
      elsif PR.Kind = Ty_Slice and then AR.Kind = Ty_Ref
        and then Kind (AR.Target) = Ty_Array
      then
         --  &[T; N]은 &[T]가 될 수 있다
         Unify (PR.Target, Get (AR.Target).Target, Params, Args);
         return;
      elsif PR.Kind /= AR.Kind then
         return;
      end if;
      case PR.Kind is
         when Ty_Ref | Ty_Slice | Ty_Array =>
            Unify (PR.Target, AR.Target, Params, Args);
            if PR.Kind = Ty_Array and then PR.Length_Param /= No_Type then
               --  [T; N]의 N: 인자 배열의 길이 (§4.10)
               Unify (PR.Length_Param,
                      (if AR.Length_Param /= No_Type then AR.Length_Param
                       else Value_Of (Get (PR.Length_Param).Target,
                                      Long_Long_Integer (AR.Length))),
                      Params, Args);
            end if;
         when Ty_Verdict =>
            Unify (PR.Pass, AR.Pass, Params, Args);
            Unify (PR.Fail, AR.Fail, Params, Args);
         when Ty_Anon =>
            for I in 1 .. Natural'Min (Natural (PR.Params.Length),
                                       Natural (AR.Params.Length))
            loop
               Unify (PR.Params (I), AR.Params (I), Params, Args);
            end loop;
         when Ty_Composite =>
            declare
               PC : constant Composite_Info := Info (P);
               AC : constant Composite_Info := Info (A);
            begin
               if PC.Template /= 0 and then PC.Template = AC.Template then
                  for I in 1 .. Natural'Min (Natural (PC.Args.Length),
                                             Natural (AC.Args.Length))
                  loop
                     Unify (PC.Args (I), AC.Args (I), Params, Args);
                  end loop;
               end if;
            end;
         when others =>
            null;
      end case;
   end Unify;

   --  T 위에 있는 제네릭 inherent impl 중 Name을 주는 것 (§9.1): 없으면
   --  No_Symbol, 둘 이상이면 Ambiguous
   function Blanket_Item (T : Type_Id; Name : Idents.Ident;
                          Ambiguous : out Boolean) return Symbol_Id
   is
      Found : Symbol_Id := No_Symbol;
   begin
      Ambiguous := False;
      if Kind (T) = Ty_Error then
         return No_Symbol;
      end if;
      for B of Blankets loop
         if Impl_Items.Contains (Item_Key (B.Target, Name)) then
            declare
               Args : Type_Vectors.Vector;
            begin
               Args.Append (No_Type, B.Generics.Length);
               Unify (B.Target, T, B.Generics, Args);
               if (for all A of Args => A /= No_Type)
                 and then Substitute (B.Target, B.Generics, Args) = T
                 and then (for all I in 1 .. Natural (Args.Length) =>
                             Satisfies (Args (I), B.Generics (I),
                                        B.Generics, Args))
               then
                  if Found /= No_Symbol then
                     Ambiguous := True;
                  end if;
                  Found := Impl_Items (Item_Key (B.Target, Name));
               end if;
            end;
         end if;
      end loop;
      return Found;
   end Blanket_Item;

   function Blanket_Match (Target : Type_Id; Gens : Type_Vectors.Vector;
                           T : Type_Id; Args : out Type_Vectors.Vector)
                           return Boolean is
   begin
      Args.Clear;
      Args.Append (No_Type, Gens.Length);
      Unify (Target, T, Gens, Args);
      return (for all A of Args => A /= No_Type)
        and then Substitute (Target, Gens, Args) = T
        and then (for all I in 1 .. Natural (Args.Length) =>
                    Satisfies (Args (I), Gens (I), Gens, Args));
   end Blanket_Match;

   function Blanket_Match_P (B : Proto_Blanket; T : Type_Id; P : Natural;
                             Args : out Type_Vectors.Vector) return Boolean
   is
   begin
      if B.P = P then
         return Blanket_Match (B.Target, B.Generics, T, Args);
      elsif not Protocols.Contains (B.P) or else not Protocols.Contains (P)
        or else Protocols (B.P).Origin = 0
        or else Protocols (B.P).Origin /= Protocols (P).Origin
      then
         Args.Clear;
         return False;
      end if;
      declare
         BA : constant Type_Vectors.Vector := Protocols (B.P).Args;
         PA : constant Type_Vectors.Vector := Protocols (P).Args;
      begin
         Args.Clear;
         Args.Append (No_Type, B.Generics.Length);
         Unify (B.Target, T, B.Generics, Args);
         for I in 1 .. Natural (BA.Length) loop
            Unify (BA (I), PA (I), B.Generics, Args);
         end loop;
         return (for all A of Args => A /= No_Type)
           and then Substitute (B.Target, B.Generics, Args) = T
           and then (for all I in 1 .. Natural (BA.Length) =>
                       Substitute (BA (I), B.Generics, Args) = PA (I))
           and then (for all I in 1 .. Natural (Args.Length) =>
                       Satisfies (Args (I), B.Generics (I), B.Generics,
                                  Args));
      end;
   end Blanket_Match_P;

   --  구체 타입 T 위에 제네릭 impl 블록이 implant하는 protocol 인스턴스
   function Blanket_Protocols (T : Type_Id) return Type_Vectors.Vector is
      R : Type_Vectors.Vector;
   begin
      for B of Proto_Blankets loop
         declare
            Args : Type_Vectors.Vector;
         begin
            if Blanket_Match (B.Target, B.Generics, T, Args) then
               if Protocols.Contains (B.P)
                 and then not Protocols (B.P).Args.Is_Empty
                 and then Protocols (B.P).Origin /= B.P
               then
                  declare
                     A : Type_Vectors.Vector := Protocols (B.P).Args;
                  begin
                     for E of A loop
                        E := Substitute (E, B.Generics, Args);
                     end loop;
                     declare
                        O : constant Natural := Protocols.Element (B.P).Origin;
                     begin
                        R.Append (Type_Id (Instantiate_Protocol (O, A)));
                     end;
                  end;
               else
                  R.Append (Type_Id (B.P));
               end if;
            end if;
         end;
      end loop;
      return R;
   end Blanket_Protocols;

   --  제네릭 서브루틴을 부르는 호출의 인자 (emit이 인스턴스를 만든다)
   package Instance_Maps is new Ada.Containers.Ordered_Maps
     (Node_Id, Type_Vectors.Vector, "<", Type_Vectors."=");
   Call_Instances : Instance_Maps.Map;

   function Instance_Args (N : AST.Node_Id) return Type_Vectors.Vector is
     (if Call_Instances.Contains (N) then Call_Instances (N)
      else Type_Vectors.Empty_Vector);

   ---------------------------------------------------------------------
   --  이름공간 (§10.7): 원천 단위의 최상위, 모듈, #extern, #add의 별칭

   package Space_Maps is new Ada.Containers.Ordered_Maps
     (Node_Id, Symbol_Id);
   package Sym_Maps is new Ada.Containers.Ordered_Maps
     (Symbol_Id, Symbol_Id);
   Root_Unit    : Node_Id := No_Node;
   Space_Syms   : Space_Maps.Map;   --  이름공간 노드 → 그 심볼
   Parent_Of    : Sym_Maps.Map;     --  이름공간 → 둘러싼 이름공간
   Unit_Of      : Sym_Maps.Map;     --  이름공간 → 그 원천 단위의 최상위
   Alias_Target : Sym_Maps.Map;     --  #add의 이름 → 가져온 단위의 최상위
   Extern_Space : Sym_Maps.Map;     --  #extern 이름공간 → 둘러싼 이름공간

   function Space_Sym (Space : Node_Id) return Symbol_Id;

   --  항목 N을 선언하는 이름공간
   function Space_Of (N : Node_Id) return Symbol_Id is
     (Space_Sym (Namespace_Of (N)));

   function Space_Sym (Space : Node_Id) return Symbol_Id is
   begin
      if Space = No_Node then
         return Space_Sym (Root_Unit);
      elsif Space_Syms.Contains (Space) then
         return Space_Syms (Space);
      end if;
      declare
         S : Symbol;
         X : Symbol_Id;
      begin
         S.Kind := Sym_Namespace;
         S.Decl := Natural (Space);
         S.Pos := Get (Space).Pos;
         if Kind (Space) = N_Module then
            S.Name := Get (Space).Name;
            S.Pub := Get (Space).Flags (F_Pub);
         end if;
         X := Add (S);
         Space_Syms.Include (Space, X);
         if Kind (Space) = N_Module then
            declare
               P : constant Symbol_Id := Space_Of (Space);
               U : constant Symbol_Id :=
                 (if Unit_Of.Contains (P) then Unit_Of.Element (P) else P);
            begin
               Parent_Of.Include (X, P);
               Unit_Of.Include (X, U);
            end;
         else
            Unit_Of.Include (X, X);
         end if;
         return X;
      end;
   end Space_Sym;

   --  C가 T 안에 있는가 (T 자신 포함)
   function Inside (C, T : Symbol_Id) return Boolean is
      X : Symbol_Id := C;
   begin
      while X /= No_Symbol loop
         if X = T then
            return True;
         end if;
         X := (if Parent_Of.Contains (X) then Parent_Of (X) else No_Symbol);
      end loop;
      return False;
   end Inside;

   --  이름공간 S의 멤버 Name. pub이 아니면 그것을 선언한 이름공간 안에서만
   --  보인다 (§4.13.1). #extern의 멤버는 그 블록을 둘러싼 이름공간 안에서
   --  보인다 (§10.5의 예).
   function Member (S : Symbol_Id; Name : Idents.Ident; At_N : Node_Id)
                    return Symbol_Id
   is
      T : constant Symbol_Id :=
        (if Alias_Target.Contains (S) then Alias_Target (S) else S);
      X : constant Symbol_Id := Names.Lookup_Member (T, Name);
      Owner : constant Symbol_Id :=
        (if Extern_Space.Contains (T) then Extern_Space (T) else T);
   begin
      if X /= No_Symbol and then not Names.Member_Is_Pub (T, Name)
        and then not Inside (Names.Current_Namespace, Owner)
      then
         Error (At_N, "'" & Idents.Image (Name) & "' is not visible here");
      end if;
      return X;
   end Member;

   --  경로의 첫 단계: super, srcroot, 아니면 바로 보이는 이름 (§10.7)
   function First_Segment (Name : Idents.Ident; At_N : Node_Id)
                           return Symbol_Id is
      Image : constant String := Idents.Image (Name);
      C     : constant Symbol_Id := Names.Current_Namespace;
   begin
      if Image = "super" then
         if not Parent_Of.Contains (C) then
            Error (At_N, "'super' here has no parent namespace");
            return No_Symbol;
         end if;
         return Parent_Of (C);
      elsif Image = "srcroot" then
         return (if Unit_Of.Contains (C) then Unit_Of (C) else C);
      end if;
      return Names.Lookup (Name);
   end First_Segment;

   ---------------------------------------------------------------------
   --  타입 별칭 (§4.9): 쓰는 자리마다 가리키는 타입으로 바뀐다

   package Alias_Maps is new Ada.Containers.Ordered_Maps
     (Node_Id, Type_Vectors.Vector, "<", Type_Vectors."=");
   Alias_Generics : Alias_Maps.Map;
   Alias_Active   : Id_Vectors.Vector;

   function Is_Alias (S : Symbol_Id) return Boolean is
     (S /= No_Symbol and then Symbols.Get (S).Kind = Sym_Type
      and then Symbols.Get (S).Decl /= 0
      and then Kind (Node_Id (Symbols.Get (S).Decl)) = N_Type_Alias);

   --  T 안에 매개변수 P가 나오는가
   function Occurs (P, T : Type_Id) return Boolean is
     (T = P or else Substitute (T, Type_Vectors.To_Vector (P, 1),
                                Type_Vectors.To_Vector (Void, 1)) /= T);

   function Alias_Type (S : Symbol_Id) return Type_Id is
      D : constant Node_Id := Node_Id (Symbols.Get (S).Decl);
   begin
      if Symbols.Get (S).Ty /= 0 then
         return Type_Id (Symbols.Get (S).Ty);
      elsif Alias_Active.Contains (D) then
         Error (D, "this type alias refers to itself");
         return Error_Type;
      end if;
      Alias_Active.Append (D);
      declare
         G   : constant Type_Vectors.Vector := Make_Generics (Get (D).P, D);
         T   : Type_Id;
         Sym : Symbol := Symbols.Get (S);
      begin
         Push_Generics (G);
         T := Resolve_Type (Get (D).A);
         Pop_Generics (G);
         for P of G loop
            if not Occurs (P, T) then
               Error (D, "the generic parameter '"
                      & Idents.Image (Get (P).Param_Name)
                      & "' does not appear in the aliased type");
            end if;
         end loop;
         Alias_Generics.Include (D, G);
         Sym.Ty := Natural (T);
         Symbols.Table.Replace_Element (Positive (S), Sym);
         Alias_Active.Delete_Last;
         return T;
      end;
   end Alias_Type;

   ---------------------------------------------------------------------
   --  use가 variant나 implanted item에 붙인 이름 (§4.13.2): 그 이름은 use가
   --  고른 경로를 뜻한다. 이름공간과 이름 → 경로 노드.

   package Use_Alias_Maps is new Ada.Containers.Indefinite_Ordered_Maps
     (String, Node_Id);
   package Id_Name_Vectors is new Ada.Containers.Vectors
     (Positive, Idents.Ident, Idents."=");
   Use_Aliases : Use_Alias_Maps.Map;

   function Alias_Key (Space : Symbol_Id; Name : Idents.Ident) return String
   is (Natural'Image (Natural (Space)) & ":" & Idents.Image (Name));

   --  블록 안의 use (§4.1): 그 블록 안에서만
   function Block_Alias_Key (B : Node_Id; Name : Idents.Ident) return String
   is ("B" & Natural'Image (Natural (B)) & ":" & Idents.Image (Name));

   --  지금 열려 있는 블록 (안쪽이 끝)
   Alias_Blocks : Id_Vectors.Vector;

   --  경로의 첫 단계가 보통 이름으로는 아무것도 가리키지 않고 use 별칭이면
   --  그 경로로 펼친다 (지역 바인딩이 별칭을 가린다)
   procedure Expand_Use (Path_N : Node_Id) is
      P : constant Node := Get (Path_N);
   begin
      if P.Kind /= N_Path or else P.List.Count = 0
        or else Kind (Item (P.List, 1)) /= N_Segment
        or else Names.Lookup (Get (Item (P.List, 1)).Name) /= No_Symbol
      then
         return;
      end if;
      declare
         First : constant Node := Get (Item (P.List, 1));
         Space : Symbol_Id := Names.Current_Namespace;
         Key   : Unbounded_String;
      begin
         for B of reverse Alias_Blocks loop
            if Use_Aliases.Contains (Block_Alias_Key (B, First.Name)) then
               Key := To_Unbounded_String (Block_Alias_Key (B, First.Name));
               exit;
            end if;
         end loop;
         loop
            if Length (Key) = 0
              and then Use_Aliases.Contains (Alias_Key (Space, First.Name))
            then
               Key := To_Unbounded_String (Alias_Key (Space, First.Name));
            end if;
            if Length (Key) > 0 then
               declare
                  A    : constant Node :=
                    Get (Use_Aliases (To_String (Key)));
                  Segs : Id_Vectors.Vector;
               begin
                  for I in 1 .. A.List.Count loop
                     declare
                        X : Node := Get (Item (A.List, I));
                     begin
                        if I = A.List.Count then
                           X.List := First.List;   --  제네릭 인자는 그대로
                        end if;
                        X.Pos := First.Pos;
                        Segs.Append (Add (X));
                     end;
                  end loop;
                  for I in 2 .. P.List.Count loop
                     Segs.Append (Item (P.List, I));
                  end loop;
                  Nodes (Positive (Path_N)).List := Make_List (Segs);
               end;
               return;
            end if;
            exit when not Parent_Of.Contains (Space);
            Space := Parent_Of (Space);
         end loop;
      end;
   end Expand_Use;

   function Resolve_Path_Type_1 (N : Node_Id) return Type_Id;
   function Resolve_Path_Type (N : Node_Id) return Type_Id is
   begin
      Expand_Use (N);
      return Resolve_Path_Type_1 (N);
   end Resolve_Path_Type;

   function Resolve_Path_Type_1 (N : Node_Id) return Type_Id is
      Path : constant Node := Get (N);
   begin
      if Path.List.Count > 1 then
         --  이름공간을 거친 타입 (§10.7): 앞 단계들이 이름공간에 닿고,
         --  마지막 단계는 그 이름공간의 멤버다
         declare
            S : Symbol_Id :=
              First_Segment (Get (Item (Path.List, 1)).Name, N);
         begin
            for I in 2 .. Path.List.Count loop
               if S = No_Symbol then
                  Error (N, "unknown name '" & Idents.Image
                           (Get (Item (Path.List, I - 1)).Name) & "'");
                  return Error_Type;
               elsif Symbols.Get (S).Kind /= Sym_Namespace then
                  Unimplemented (N, "type paths through '"
                                 & Idents.Image (Symbols.Get (S).Name)
                                 & "' (§10.7)");
                  return Error_Type;
               elsif Get (Item (Path.List, I - 1)).List.Count > 0 then
                  Error (N, "a namespace takes no generic arguments");
                  return Error_Type;
               end if;
               S := Member (S, Get (Item (Path.List, I)).Name, N);
            end loop;
            if S = No_Symbol then
               Error (N, "unknown type '" & Idents.Image
                        (Get (Item (Path.List, Path.List.Count)).Name)
                      & "'");
               return Error_Type;
            end if;
            declare
               Last : Node;
               T    : Type_Id;
            begin
               Last.Kind := N_Path;
               Last.Pos := Path.Pos;
               Last.List := Make_List (Id_Vectors.To_Vector
                                         (Item (Path.List, Path.List.Count),
                                          1));
               Names.Push_Scope;
               Names.Declare_Local
                 (Get (Item (Path.List, Path.List.Count)).Name, S);
               T := Resolve_Path_Type (Add (Last));
               Names.Pop_Scope;
               return T;
            end;
         end;
      end if;
      declare
         Seg  : constant Node := Get (Item (Path.List, 1));
         Name : constant String := Idents.Image (Seg.Name);
         T    : constant Type_Id := Builtin (Name);
      begin
         if Seg.List.Count = 0 and then Generic_Lookup (Seg.Name) /= No_Type
         then
            if Is_Dep (Generic_Lookup (Seg.Name)) then
               Error (N, "'" & Name & "' is a dependence parameter, not a"
                      & " type");
               return Error_Type;
            end if;
            return Generic_Lookup (Seg.Name);
         elsif Is_Alias (Names.Lookup (Seg.Name)) then
            declare
               S    : constant Symbol_Id := Names.Lookup (Seg.Name);
               T0   : constant Type_Id := Alias_Type (S);
               G    : constant Type_Vectors.Vector :=
                 (if Alias_Generics.Contains (Node_Id (Symbols.Get (S).Decl))
                  then Alias_Generics (Node_Id (Symbols.Get (S).Decl))
                  else Type_Vectors.Empty_Vector);
               Args : Type_Vectors.Vector;
            begin
               if Seg.List.Count /= Natural (G.Length) then
                  Error (N, "'" & Name & "' takes" & G.Length'Image
                         & " generic arguments");
                  return Error_Type;
               end if;
               for I in 1 .. Seg.List.Count loop
                  Args.Append (Resolve_Arg (Item (Seg.List, I), G, I));
               end loop;
               return (if G.Is_Empty then T0 else Substitute (T0, G, Args));
            end;
         elsif Name /= "verdict" and then Seg.List.Count > 0
           and then Names.Lookup (Seg.Name) /= No_Symbol
           and then Symbols.Get (Names.Lookup (Seg.Name)).Kind = Sym_Type
         then
            declare
               Template : constant Type_Id :=
                 Type_Id (Symbols.Get (Names.Lookup (Seg.Name)).Ty);
               Args     : Type_Vectors.Vector;
            begin
               if not Is_Template (Template) then
                  Error (N, Quote (Template) & " takes no generic arguments");
                  return Error_Type;
               end if;
               for I in 1 .. Seg.List.Count loop
                  Args.Append (Resolve_Arg (Item (Seg.List, I),
                                            Info (Template).Generics, I));
               end loop;
               return Make_Instance (N, Template, Args);
            end;
         elsif Name = "selftype" then
            if Current_Selftype = No_Type then
               Error (N, "'selftype' outside an impl block");
               return Error_Type;
            elsif Seg.List.Count > 0 then
               Error (N, "this 'selftype' takes no generic arguments");
            end if;
            return Current_Selftype;
         elsif Name = "verdict" then
            if Seg.List.Count /= 2 then
               Error (N, "'verdict' takes two generic arguments");
               return Error_Type;
            end if;
            return Verdict (Resolve_Type (Item (Seg.List, 1)),
                            Resolve_Type (Item (Seg.List, 2)));
         elsif Seg.List.Count > 0 then
            Unimplemented (N, "generic arguments (§4.10)");
            return Error_Type;
         elsif T /= No_Type then
            return T;
         elsif Names.Lookup (Seg.Name) /= No_Symbol then
            declare
               S : constant Symbol := Symbols.Get (Names.Lookup (Seg.Name));
            begin
               if S.Kind = Sym_Type then
                  if Is_Template (Type_Id (S.Ty)) then
                     Error (N, "'" & Name & "' needs generic arguments here");
                     return Error_Type;
                  end if;
                  return Type_Id (S.Ty);
               end if;
               Error (N, "'" & Name & "' is not a type");
               return Error_Type;
            end;
         end if;
         Error (N, "unknown type '" & Name & "'");
         return Error_Type;
      end;
   end Resolve_Path_Type_1;

   function Ref_Tribe (Op : Token_Kind) return Tribe is
     (case Op is
        when P_Dollar  => Exclusive,
        when P_Percent => Unmanaged,
        when others    => Shared);

   function Mods_Of (N : Node) return Modifiers is
     ((Volatile => N.Flags (F_Volatile), Mut => N.Flags (F_Mut),
       Atomic => N.Flags (F_Atomic)));

   --  §8.2.1의 형태는 모든 조합을 허용한다. atomic은 아직 다루지 않는다.
   function Valid_Mods (N : Node_Id; T : Tribe; M : Modifiers)
                        return Boolean is
      pragma Unreferenced (N, T, M);
   begin
      return True;
   end Valid_Mods;

   --  atomic bound (§9.7.6): 복사할 수 있고, 이 기계의 atomicity set
   --  {(1, 1), (2, 2), (4, 4), (8, 8)}에 크기가 같고 정렬이 T'align을
   --  나누는 쌍이 있다. transactionality set도 같다 (LSE의 cas).
   function Is_Atomic_Type (T : Type_Id) return Boolean is
     (if Kind (T) = Ty_Param
      then Get (T).Bound_Atomic or else Get (T).Bound_Transact
      else Atomic_Layout (T));

   --  §8.1: exclusive 참조 타입이거나 그것을 구성으로 가진 타입
   function Has_Exclusive (T : Type_Id) return Boolean is
   begin
      case Kind (T) is
         when Ty_Ref | Ty_Slice =>
            return Get (T).Ref_Tribe = Exclusive;
         when Ty_Array =>
            return Has_Exclusive (Get (T).Target);
         when Ty_Verdict =>
            return Has_Exclusive (Get (T).Pass)
              or else Has_Exclusive (Get (T).Fail);
         when Ty_Anon =>
            return (for some P of Get (T).Params => Has_Exclusive (P));
         when Ty_Composite =>
            declare
               C : constant Composite_Info := Info (T);
            begin
               return (for some F of C.Fields => Has_Exclusive (F.Ty))
                 or else (for some V of C.Variants =>
                            (for some F of V.Fields =>
                               Has_Exclusive (F.Ty)));
            end;
         when others =>
            return False;
      end case;
   end Has_Exclusive;

   --  참조를 담는 타입인가
   function Has_Refs (T : Type_Id) return Boolean is
   begin
      case Kind (T) is
         when Ty_Ref | Ty_Slice =>
            return True;
         when Ty_Array =>
            return Has_Refs (Get (T).Target);
         when Ty_Verdict =>
            return Has_Refs (Get (T).Pass) or else Has_Refs (Get (T).Fail);
         when Ty_Anon =>
            return (for some P of Get (T).Params => Has_Refs (P));
         when Ty_Composite =>
            declare
               C : constant Composite_Info := Info (T);
            begin
               return (for some F of C.Fields => Has_Refs (F.Ty))
                 or else (for some V of C.Variants =>
                            (for some F of V.Fields => Has_Refs (F.Ty)));
            end;
         when others =>
            return False;
      end case;
   end Has_Refs;

   --  shared 참조의 referent 타입 검사. 복합 타입의 내용이 다 들어온
   --  뒤에야 볼 수 있으므로 그 전에는 미뤄 둔다.
   type Referent_Check is record
      Node   : Node_Id;
      Target : Type_Id;
      Atomic : Boolean := False;   --  atomic 참조의 referent 검사
      Slice  : Boolean := False;
   end record;
   package Referent_Vectors is new Ada.Containers.Vectors
     (Positive, Referent_Check);
   Deferred_Referents : Referent_Vectors.Vector;
   Composites_Ready   : Boolean := False;

   --  §8.4.1: atomic 참조의 referent (slice가 아니면), 그리고 배열이면
   --  그 원소가 atomic을 만족해야 한다
   procedure Check_Atomic_Referent (N : Node_Id; Target : Type_Id;
                                    Slice : Boolean) is
   begin
      if not Composites_Ready then
         Deferred_Referents.Append (Referent_Check'(N, Target, True, Slice));
      elsif Kind (Target) = Ty_Error then
         null;
      elsif not Slice and then not Is_Atomic_Type (Target) then
         Error (N, "the referent type of an atomic reference shall satisfy"
                & " 'atomic', and " & Quote (Target) & " does not");
      elsif (Slice or else Kind (Target) = Ty_Array)
        and then not Is_Atomic_Type
                       (if Slice then Target else Get (Target).Target)
      then
         Error (N, "the element type of an atomic reference to an array"
                & " shall satisfy 'atomic'");
      end if;
   end Check_Atomic_Referent;

   procedure Check_Shared_Referent (N : Node_Id; Target : Type_Id) is
   begin
      if not Composites_Ready then
         Deferred_Referents.Append (Referent_Check'(N, Target, False, False));
      elsif Has_Exclusive (Target) then
         Error (N, "the referent type of a shared reference shall not be"
                & " or have an exclusive reference type");
      end if;
   end Check_Shared_Referent;

   --  선언 P의 인스턴스 P[Args]의 항목을 채운다 (§9.3): selftype과
   --  매개변수를 대입한 서브루틴·상수·bound
   procedure Fill_Instance (X : Natural) is
      Info : Protocol_Info := Protocols (X);
      TI   : constant Protocol_Info := Protocols (Info.Origin);
      From : Type_Vectors.Vector := TI.Gens;
      To   : Type_Vectors.Vector := Info.Args;
      function Subst (T : Type_Id) return Type_Id is
        (Substitute (T, From, To));
   begin
      Info.Self := Type_Param
        (1_000_000_000 + X, 0, Idents.Intern ("selftype"),
         Get (TI.Self).Bound_Integer, Get (TI.Self).Bound_Numeric,
         Get (TI.Self).Bound_Primitive, Get (TI.Self).Bound_Copyable,
         Type_Vectors.To_Vector (Type_Id (X), 1),
         Get (TI.Self).Bound_Atomic, Get (TI.Self).Bound_Transact,
         Get (TI.Self).Bound_Variadic);
      From.Append (TI.Self);
      To.Append (Info.Self);
      Bound_Order.Include (Info.Self, Int_Vectors.To_Vector (Integer (X), 1));
      Info.Builtins := TI.Builtins;
      Info.Supers.Clear;
      for Q of TI.Supers loop
         if Protocols.Contains (Natural (Q))
           and then Protocols (Natural (Q)).Origin /= 0
           and then Protocols (Natural (Q)).Origin /= Natural (Q)
         then
            declare
               A : Type_Vectors.Vector := Protocols (Natural (Q)).Args;
            begin
               for E of A loop
                  E := Subst (E);
               end loop;
               declare
                  O : constant Natural :=
                    Protocols.Element (Natural (Q)).Origin;
               begin
                  Info.Supers.Append (Type_Id (Instantiate_Protocol (O, A)));
               end;
            end;
         else
            Info.Supers.Append (Q);
         end if;
      end loop;
      Info.Methods.Clear;
      Info.Consts.Clear;
      for C in TI.Methods.Iterate loop
         declare
            M  : constant Symbol_Id := Item_Maps.Element (C);
            S  : Symbol := Symbols.Get (M);
            FT : Type_Rec := Get (Type_Id (S.Ty));
            Id : Symbol_Id;
         begin
            for P of FT.Params loop
               P := Subst (P);
            end loop;
            FT.Ret := Subst (FT.Ret);
            FT.Generics.Replace_Element (1, Info.Self);
            S.Ty := Natural (Make (FT));
            Id := Add (S);
            Info.Methods.Insert (Item_Maps.Key (C), Id);
            Method_Owner.Include (Natural (Id), X);
            Item_Origin.Include (Natural (Id), Natural (M));
         end;
      end loop;
      for C in TI.Consts.Iterate loop
         declare
            M  : constant Symbol_Id := Item_Maps.Element (C);
            S  : Symbol := Symbols.Get (M);
            Id : Symbol_Id;
         begin
            S.Ty := Natural (Subst (Type_Id (S.Ty)));
            Id := Add (S);
            Info.Consts.Insert (Item_Maps.Key (C), Id);
            Method_Owner.Include (Natural (Id), X);
            Item_Origin.Include (Natural (Id), Natural (M));
         end;
      end loop;
      Protocols.Include (X, Info);
   end Fill_Instance;

   Protocols_Ready : Boolean := False;

   function Instantiate_Protocol (P : Natural; Args : Type_Vectors.Vector)
                                  return Natural
   is
      Key : Unbounded_String := To_Unbounded_String (P'Image);
   begin
      if Protocols.Contains (P) and then Type_Vectors."="
           (Protocols (P).Gens, Args)
      then
         return P;   --  선언 자신
      end if;
      for A of Args loop
         Append (Key, A'Image);
      end loop;
      if Proto_Instances.Contains (To_String (Key)) then
         return Proto_Instances (To_String (Key));
      end if;
      declare
         S    : Symbol := Symbols.Get (Symbol_Id (P));
         Img  : Unbounded_String :=
           To_Unbounded_String (Idents.Image (S.Name) & "[");
         Info : Protocol_Info;
         X    : Natural;
      begin
         for I in 1 .. Natural (Args.Length) loop
            Append (Img, (if I > 1 then ", " else "") & Image (Args (I)));
         end loop;
         Append (Img, "]");
         S.Name := Idents.Intern (To_String (Img));
         X := Natural (Add (S));
         Info.Origin := P;
         Info.Gens := Protocols (P).Gens;
         Info.Args := Args;
         Protocols.Include (X, Info);
         Proto_Instances.Include (To_String (Key), X);
         if Protocols_Ready then
            Fill_Instance (X);
         end if;
         return X;
      end;
   end Instantiate_Protocol;

   function Protocol_Path (Path : Node_Id) return Symbols.Symbol_Id is
      R : constant Node := Get (Path);
      S : constant Symbol_Id :=
        (if R.List.Count = 1
         then Names.Lookup (Get (Item (R.List, 1)).Name) else No_Symbol);
   begin
      Path_Reported := False;
      if S = No_Symbol or else Symbols.Get (S).Kind /= Sym_Protocol then
         return No_Symbol;
      end if;
      declare
         Seg  : constant Node := Get (Item (R.List, 1));
         Gens : constant Type_Vectors.Vector :=
           (if Protocols.Contains (Natural (S))
            then Protocols (Natural (S)).Gens
            else Type_Vectors.Empty_Vector);
         Args : Type_Vectors.Vector;
      begin
         if Seg.List.Count /= Natural (Gens.Length) then
            Error (Path, "'" & Idents.Image (Symbols.Get (S).Name) & "' takes"
                   & Gens.Length'Image & " generic argument"
                   & (if Gens.Length = 1 then "" else "s") & ", given"
                   & Seg.List.Count'Image);
            Path_Reported := True;
            return No_Symbol;
         elsif Gens.Is_Empty then
            return S;
         end if;
         for I in 1 .. Seg.List.Count loop
            Args.Append (Resolve_Arg (Item (Seg.List, I), Gens, I));
            if Kind (Args.Last_Element) = Ty_Error then
               Path_Reported := True;
               return No_Symbol;
            elsif not Satisfies (Args.Last_Element, Gens (I)) then
               Error (Path, Quote (Args.Last_Element) & " does not satisfy"
                      & " the bound of '"
                      & Idents.Image (Get (Gens (I)).Param_Name) & "'");
               Path_Reported := True;
               return No_Symbol;
            end if;
         end loop;
         return Symbol_Id (Instantiate_Protocol (Natural (S), Args));
      end;
   end Protocol_Path;

   --  번역 시점에 접히는 정수 식 (의존 인자와 배열 길이, §6.11). 접히지
   --  않으면 알리고 False.
   function Check_Expr (N : Node_Id; Expected : Type_Id) return Type_Id;
   function Fold (E : Node_Id; V : out Big_Integer) return Boolean is
      R : constant Node := Get (E);
   begin
      case R.Kind is
         when N_Int_Lit | N_Char_Lit =>
            V := Int_Value (E);
            return True;
         when N_Unary =>
            if R.Op = P_Minus and then Fold (R.A, V) then
               V := -V;
               return True;
            elsif R.Op = P_Plus then
               return Fold (R.A, V);
            end if;
         when N_Binary =>
            declare
               A, B : Big_Integer;
               T    : constant Type_Id := Type_Id (R.Ty);

               --  결과를 그 정수 타입의 값으로 감싼다 (§6.5.1, §6.6)
               function Wrap (X : Big_Integer) return Big_Integer is
               begin
                  if T = No_Type or else not Is_Int (T) then
                     return X;
                  end if;
                  declare
                     W : constant Natural := 8 * Get (T).Cells;
                     M : constant Big_Integer := To_Big_Integer (2) ** W;
                     Y : Big_Integer := X mod M;
                  begin
                     if Get (T).Signed and then Y >= M / 2 then
                        Y := Y - M;
                     end if;
                     return Y;
                  end;
               end Wrap;
            begin
               if R.Op in P_Plus | P_Minus | P_Star | P_Slash | P_Percent
                 and then Fold (R.A, A) and then Fold (R.B, B)
               then
                  case R.Op is
                     when P_Plus  => V := A + B;
                     when P_Minus => V := A - B;
                     when P_Star  => V := A * B;
                     when others =>
                        if B = 0 then
                           V := 0;   --  a / 0 = 0 (§6.5.1)
                        else
                           V := (if R.Op = P_Slash then A / B else A rem B);
                        end if;
                  end case;
                  V := Wrap (V);
                  return True;
               elsif R.Op in P_Shl | P_Shr | P_Amp | P_Pipe | P_Caret
                 and then Fold (R.A, A) and then Fold (R.B, B)
                 and then T /= No_Type and then Is_Int (T)
               then
                  declare
                     W  : constant Natural := 8 * Get (T).Cells;
                     M  : constant Big_Integer := To_Big_Integer (2) ** W;
                     UA : constant Big_Integer := A mod M;
                     UB : constant Big_Integer := B mod M;
                     R2 : Big_Integer := 0;
                     Bit : Big_Integer := 1;
                  begin
                     case R.Op is
                        when P_Shl | P_Shr =>
                           --  음수면 반대 방향, W 이상이면 W (§6.6.2)
                           declare
                              K : constant Integer :=
                                (if B > To_Big_Integer (W) then W
                                 elsif B < -To_Big_Integer (W) then -W
                                 else To_Integer (B));
                              Left : constant Boolean :=
                                (R.Op = P_Shl) = (K >= 0);
                              N2   : constant Natural := abs K;
                           begin
                              if Left then
                                 V := Wrap (A * To_Big_Integer (2) ** N2);
                              elsif Get (T).Signed then
                                 --  산술 자리 옮김: 아래로 내림
                                 V := A / To_Big_Integer (2) ** N2;
                                 if A < 0
                                   and then A mod To_Big_Integer (2) ** N2 /= 0
                                 then
                                    V := V - 1;
                                 end if;
                              else
                                 V := UA / To_Big_Integer (2) ** N2;
                              end if;
                           end;
                        when others =>
                           for I in 1 .. W loop
                              declare
                                 X : constant Boolean :=
                                   (UA / Bit) mod 2 = 1;
                                 Y : constant Boolean :=
                                   (UB / Bit) mod 2 = 1;
                                 Z : constant Boolean :=
                                   (case R.Op is
                                      when P_Amp  => X and Y,
                                      when P_Pipe => X or Y,
                                      when others => X xor Y);
                              begin
                                 if Z then
                                    R2 := R2 + Bit;
                                 end if;
                              end;
                              Bit := Bit * 2;
                           end loop;
                           V := Wrap (R2);
                     end case;
                  end;
                  return True;
               end if;
            end;
         when N_Cast =>
            --  정수 사이 캐스트는 감싼다 (§6.9.2)
            declare
               A : Big_Integer;
               T : constant Type_Id := Type_Id (R.Ty);
            begin
               if not R.Flags (F_Reinterpret) and then T /= No_Type
                 and then Is_Int (T) and then Fold (R.A, A)
               then
                  declare
                     W : constant Natural := 8 * Get (T).Cells;
                     M : constant Big_Integer := To_Big_Integer (2) ** W;
                  begin
                     V := A mod M;
                     if Get (T).Signed and then V >= M / 2 then
                        V := V - M;
                     end if;
                  end;
                  return True;
               end if;
            end;
         when N_Intrinsic =>
            if Idents.Image (R.Name) /= "bound"
              and then Get (R.A).Ty /= 0
              and then not Is_Open (Type_Id (Get (R.A).Ty))
            then
               V := To_Big_Integer
                 (Intrinsic_Value (E, Type_Id (Get (R.A).Ty)));
               return True;
            end if;
         when N_Name =>
            if R.Sym /= 0
              and then Symbols.Get (Symbol_Id (R.Sym)).Kind = Sym_Static
              and then Symbols.Get (Symbol_Id (R.Sym)).Decl /= 0
              and then Get (Node_Id (Symbols.Get (Symbol_Id (R.Sym)).Decl))
                         .Flags (F_Const)
            then
               return Fold
                 (Get (Node_Id (Symbols.Get (Symbol_Id (R.Sym)).Decl)).B, V);
            end if;
         when others =>
            null;
      end case;
      Unimplemented (E, "translation-time values of this expression in a"
                     & " type (§6.11)");
      return False;
   end Fold;

   --  E를 타입 VT의 의존 인자로: Ty_Value, 또는 의존 매개변수
   function Dep_Value (E : Node_Id; VT : Type_Id) return Type_Id is
      T : Type_Id;
      V : Big_Integer;
   begin
      if Kind (E) = N_Name and then Get (E).A /= No_Node
        and then Get (Get (E).A).List.Count = 1
        and then Is_Dep (Generic_Lookup
                           (Get (Item (Get (Get (E).A).List, 1)).Name))
      then
         T := Generic_Lookup (Get (Item (Get (Get (E).A).List, 1)).Name);
         if Get (T).Target /= VT then
            Error (E, "expected a value of type " & Quote (VT) & ", found "
                   & Quote (Get (T).Target));
            return Error_Type;
         end if;
         return T;
      end if;
      T := Check_Expr (E, VT);
      if Kind (T) = Ty_Error then
         return Error_Type;
      elsif T /= VT then
         Error (E, "expected " & Quote (VT) & ", found " & Quote (T));
         return Error_Type;
      elsif not Fold (E, V) then
         return Error_Type;
      elsif not Fits (V, VT) then
         Error (E, "this value does not fit in " & Quote (VT));
         return Error_Type;
      end if;
      declare
         W : Big_Integer := V mod To_Big_Integer (2) ** 64;
      begin
         if W >= To_Big_Integer (2) ** 63 then
            W := W - To_Big_Integer (2) ** 64;
         end if;
         return Value_Of (VT, Long_Long_Integer'Value (To_String (W)));
      end;
   end Dep_Value;

   function Resolve_Arg (N : Node_Id; P : Type_Id) return Type_Id is
   begin
      if P /= No_Type and then Is_Dep (P) then
         if Kind (N) = N_Value_Arg then
            return Dep_Value (Get (N).A, Get (P).Target);
         elsif Kind (N) = N_Path
           and then Get (N).List.Count = 1
           and then (Builtin (Idents.Image (Get (Item (Get (N).List, 1)).Name))
                       /= No_Type
                     or else (Names.Lookup (Get (Item (Get (N).List, 1)).Name)
                                /= No_Symbol
                              and then Symbols.Get
                                (Names.Lookup (Get (Item (Get (N).List, 1))
                                                 .Name)).Kind = Sym_Type)
                     or else (Generic_Lookup
                                (Get (Item (Get (N).List, 1)).Name) /= No_Type
                              and then not Is_Dep (Generic_Lookup
                                (Get (Item (Get (N).List, 1)).Name))))
         then
            Error (N, "expected a value for the dependence parameter '"
                   & Idents.Image (Get (P).Param_Name) & "', found a type");
            return Error_Type;
         elsif Kind (N) = N_Path then
            --  이름으로 읽은 인자: 값의 이름이다
            declare
               X : Node := Get (N);
               E : Node_Id;
            begin
               X.Kind := N_Name;
               X.A := N;
               E := Add (X);
               return Dep_Value (E, Get (P).Target);
            end;
         end if;
         Error (N, "expected a value for the dependence parameter '"
                & Idents.Image (Get (P).Param_Name) & "'");
         return Error_Type;
      elsif Kind (N) = N_Value_Arg then
         Error (N, "expected a type, found a value");
         return Error_Type;
      end if;
      return Resolve_Type (N);
   end Resolve_Arg;

   function Resolve_Arg (N : Node_Id; Ps : Type_Vectors.Vector; I : Positive)
                         return Type_Id is
     (Resolve_Arg (N, (if I <= Natural (Ps.Length) then Ps (I)
                       else No_Type)));

   --  dyn P (§9.6)
   function Dyn_Of (N : Node_Id) return Type_Id is
      S : constant Symbol_Id := Protocol_Path (Get (N).A);
   begin
      if S = No_Symbol then
         if not Path_Reported then
            Error (N, "the path after 'dyn' shall denote a protocol");
         end if;
         return Error_Type;
      end if;
      return Dyn_Type (Natural (S), Symbols.Get (S).Name);
   end Dyn_Of;

   --  let·static의 타입 주석 안에서만 '?'를 받는다 (§5.12)
   Allow_Holes : Boolean := False;

   --  타입 노드가 selftype을 쓰는가
   function Mentions_Selftype (T : Node_Id) return Boolean is
   begin
      if T = No_Node then
         return False;
      end if;
      declare
         R : constant Node := Get (T);
      begin
         if R.Kind = N_Segment
           and then Idents.Image (R.Name) = "selftype"
         then
            return True;
         end if;
         if Mentions_Selftype (R.A) or else Mentions_Selftype (R.B) then
            return True;
         end if;
         for I in 1 .. R.List.Count loop
            if Mentions_Selftype (Item (R.List, I)) then
               return True;
            end if;
         end loop;
         return False;
      end;
   end Mentions_Selftype;

   function Fn_Type (N : Node_Id; Airside : Boolean) return Type_Id;

   function Resolve_Type (N : Node_Id) return Type_Id is
      R : constant Node := Get (N);
   begin
      case R.Kind is
         when N_Path =>
            return Resolve_Path_Type (N);
         when N_Dyn_Type =>
            Error (N, "a protocol type stands only as the referent type of"
                   & " a reference");
            return Error_Type;
         when N_Fn =>
            --  서브루틴 포인터 타입 (§5.10)
            return Canonical_Fn (Fn_Type (N, R.Flags (F_Airside)));
         when N_Ref_Type | N_Slice_Type =>
            if R.Op = T_EOF then
               Error (N, "a slice type appears only as a reference");
               return Error_Type;
            end if;
            declare
               T : constant Tribe := Ref_Tribe (R.Op);
               M : constant Modifiers := Mods_Of (R);
               Target : constant Type_Id :=
                 (if R.Kind = N_Ref_Type and then Kind (R.A) = N_Dyn_Type
                  then Dyn_Of (R.A) else Resolve_Type (R.A));
               Rec : Type_Rec;
            begin
               if not Valid_Mods (N, T, M) then
                  return Error_Type;
               end if;
               if T = Shared then
                  Check_Shared_Referent (N, Target);
               end if;
               if M.Atomic then
                  Check_Atomic_Referent (N, Target, R.Kind = N_Slice_Type);
               end if;
               Rec.Kind := (if R.Kind = N_Slice_Type then Ty_Slice
                            else Ty_Ref);
               Rec.Ref_Tribe := T;
               Rec.Mods := M;
               Rec.Target := Target;
               return Make (Rec);
            end;
         when N_Array_Type =>
            declare
               Elem : constant Type_Id := Resolve_Type (R.A);
            begin
               if Kind (R.B) = N_Infer_Type and then Allow_Holes then
                  return Array_Of (Elem, Hole_Length);
               end if;
               if Kind (R.B) /= N_Int_Lit or else Get (R.B).A /= No_Node
               then
                  --  의존 매개변수, 또는 번역 시점에 접히는 식 (§5.7, §6.11)
                  declare
                     L : constant Type_Id := Dep_Value (R.B, Uaddr);
                  begin
                     if Kind (L) = Ty_Error then
                        return Error_Type;
                     elsif Kind (L) = Ty_Param then
                        return Array_Of_Param (Elem, L);
                     elsif Get (L).Value < 0
                       or else Get (L).Value > Long_Long_Integer (Integer'Last)
                     then
                        Error (R.B, "array length out of range");
                        return Error_Type;
                     end if;
                     return Array_Of (Elem, Natural (Get (L).Value));
                  end;
               end if;
               Set_Type (R.B, Uaddr);
               if not Fits (Int_Value (R.B), Uaddr)
                 or else Int_Value (R.B) > To_Big_Integer (Integer'Last)
               then
                  Error (R.B, "array length out of range");
                  return Error_Type;
               end if;
               return Array_Of
                 (Elem, To_Integer (Int_Value (R.B)));
            end;
         when N_Never_Type =>
            return Never;
         when N_Anon_Type =>
            declare
               Fields : Type_Vectors.Vector;
            begin
               for I in 1 .. R.List.Count loop
                  Fields.Append (Resolve_Type (Item (R.List, I)));
               end loop;
               return Anon (Fields);
            end;
         when N_Infer_Type =>
            if Allow_Holes then
               return Hole;
            end if;
            Unimplemented (N, "the inferred type '?' (§5.12)");
            return Error_Type;
         when others =>
            Error (N, "expected type");
            return Error_Type;
      end case;
   end Resolve_Type;

   --  let·static의 타입 주석: '?'를 받는다. 전부 '?'면 No_Type (생략과
   --  같다, §5.12).
   function Annotation (N : Node_Id) return Type_Id is
      T : Type_Id;
   begin
      Allow_Holes := True;
      T := Resolve_Type (N);
      Allow_Holes := False;
      return (if Kind (T) = Ty_Hole then No_Type else T);
   end Annotation;

   ---------------------------------------------------------------------
   --  선언 수집 (§10.2 3단계)

   --  route_path가 가리키는 매개변수의 층 (§8.1.2)
   function Route_End_Of (Fn, P : Node_Id) return Route_End is
      R      : constant Node := Get (P);
      Params : constant List_Id := Get (Fn).List;
      E      : Route_End;
   begin
      if R.Flags (F_Static) then
         return (Kind => End_Static, others => <>);
      elsif R.Flags (F_Return) then
         return (Kind => End_Return, others => <>);
      elsif R.Flags (F_Self) then
         --  self는 첫 매개변수다
         if Params.Count > 0 and then Get (Item (Params, 1)).Flags (F_Self)
         then
            return (Kind => End_Layer, Param => 0, Layer => R.Sym,
                    Deeper => R.Flags (F_Ellipsis));
         end if;
         Error (P, "this subroutine has no self parameter");
         return E;
      end if;
      E := (Kind => End_Layer, Param => 0, Layer => R.Sym,
            Deeper => R.Flags (F_Ellipsis));
      if R.Name /= Idents.No_Ident then
         for I in 1 .. Params.Count loop
            if Get (Item (Params, I)).Name = R.Name then
               E.Param := I - 1;
               return E;
            end if;
         end loop;
         Error (P, "no parameter '" & Idents.Image (R.Name) & "'");
      else
         declare
            Pos : constant Natural := Natural'Value (To_String (R.Text));
         begin
            if Pos < Params.Count then
               E.Param := Pos;
               return E;
            end if;
            Error (P, "no parameter at position" & Pos'Image);
         end;
      end if;
      return E;
   end Route_End_Of;

   In_Protocol_Body : Boolean := False;
   In_Proto_Impl    : Boolean := False;

   --  제네릭 서브루틴 포인터 타입의 정규형 (§5.10): 같은 자리의 매개변수는
   --  bound가 같으면 같은 매개변수로 본다
   package Rec_Vectors is new Ada.Containers.Vectors (Positive, Type_Rec);
   Canon_Sigs : Rec_Vectors.Vector;
   Canon_Orders : Order_Vectors.Vector;
   Canon_Base : constant := 1_500_000_000;

   function Canonical_Param (I : Positive; P : Type_Id) return Type_Id is
      X   : Type_Rec := Get (P);
      Sig : Natural := 0;
      Ord : constant Int_Vectors.Vector :=
        (if Bound_Order.Contains (P) then Bound_Order (P)
         else Int_Vectors.Empty_Vector);
   begin
      X.Owner := 0;
      X.Index := 0;
      for K in 1 .. Natural (Canon_Sigs.Length) loop
         declare
            C : constant Type_Rec := Canon_Sigs (K);
         begin
            if C.Bound_Integer = X.Bound_Integer
              and then C.Bound_Numeric = X.Bound_Numeric
              and then C.Bound_Primitive = X.Bound_Primitive
              and then C.Bound_Copyable = X.Bound_Copyable
              and then C.Bound_Atomic = X.Bound_Atomic
              and then C.Bound_Transact = X.Bound_Transact
              and then C.Bound_Variadic = X.Bound_Variadic
              and then C.Dependence = X.Dependence
              and then C.Target = X.Target
              and then Type_Vectors."=" (C.Protocols, X.Protocols)
              and then Int_Vectors."=" (Canon_Orders (K), Ord)
            then
               Sig := K;
            end if;
         end;
      end loop;
      if Sig = 0 then
         Canon_Sigs.Append (X);
         Canon_Orders.Append (Ord);
         Sig := Natural (Canon_Sigs.Length);
      end if;
      X.Owner := Canon_Base + Sig;
      X.Index := I;
      declare
         C : constant Type_Id := Make (X);
      begin
         Bound_Order.Include (C, Ord);
         return C;
      end;
   end Canonical_Param;

   function Canonical_Fn (T : Type_Id) return Type_Id is
      FT   : Type_Rec := Get (T);
      From : constant Type_Vectors.Vector := FT.Generics;
      To   : Type_Vectors.Vector;
   begin
      if Kind (T) /= Ty_Fn or else From.Is_Empty then
         return T;
      end if;
      for I in 1 .. Natural (From.Length) loop
         To.Append (Canonical_Param (I, From (I)));
      end loop;
      for P of FT.Params loop
         P := Substitute (P, From, To);
      end loop;
      FT.Ret := Substitute (FT.Ret, From, To);
      for I in 1 .. Natural (FT.Subjects.Length) loop
         if I mod 2 = 1 then
            FT.Subjects.Replace_Element
              (I, Substitute (FT.Subjects (I), From, To));
         end if;
      end loop;
      FT.Generics := To;
      return Make (FT);
   end Canonical_Fn;

   function Fn_Type (N : Node_Id; Airside : Boolean) return Type_Id is
      R   : constant Node := Get (N);
      Rec : Type_Rec;
   begin
      Rec.Kind := Ty_Fn;
      Rec.Generics := Make_Generics (R.P, N);
      Push_Generics (Rec.Generics);
      for I in 1 .. R.List.Count loop
         Rec.Params.Append (Resolve_Type (Get (Item (R.List, I)).A));
      end loop;
      Rec.Ret := (if R.A = No_Node then Void else Resolve_Type (R.A));
      Rec.Variadic := R.Flags (F_Variadic);
      Rec.Airside := Airside;
      --  native는 생략한 것과 같은 호출 인터페이스다 (§4.2.2)
      Rec.Invocation :=
        (if R.Name2 /= Idents.No_Ident
           and then Idents.Image (R.Name2) = "native"
         then Idents.No_Ident else R.Name2);
      if R.C /= No_Node then
         Rec.Default_Routes := False;
         for I in 1 .. Get (R.C).List.Count loop
            declare
               RN : constant Node_Id := Item (Get (R.C).List, I);
               Rt : Route;
            begin
               for J in 1 .. Get (RN).List.Count loop
                  Rt.Sources.Append
                    (Route_End_Of (N, Item (Get (RN).List, J)));
               end loop;
               Rt.Target := Route_End_Of (N, Get (RN).A);
               if Rt.Target.Kind = End_Layer
                 and then Get (Get (RN).A).Sym = 0
               then
                  Error (Get (RN).A, "the target of a route is return, static,"
                         & " or a path that carries '*'");
               end if;
               Rec.Routes.Append (Rt);
            end;
         end loop;
      end if;
      if AST.Fn_Withs.Contains (N) then
         declare
            W    : constant Node := Get (AST.Fn_Withs (N));
            Subs : Subject_Vectors.Vector;
         begin
            for I in 1 .. W.List.Count loop
               declare
                  WI : constant Node_Id := Item (W.List, I);
                  WR : constant Node := Get (WI);
               begin
                  if WR.Name = Idents.No_Ident
                    or else Idents.Image (WR.Name) /= "impl"
                  then
                     Error (WI, "a with clause of a subroutine carries only"
                            & " subject bounds");
                  elsif Current_Selftype /= No_Type
                    and then Kind (Current_Selftype) = Ty_Param
                    and then Get (Current_Selftype).Owner < 1_000_000_000
                    and then Get (Current_Selftype).Index = 0
                    and then In_Protocol_Body
                    and then (Mentions_Selftype (WR.A)
                              or else Mentions_Selftype (WR.B))
                  then
                     Error (WI, "selftype shall not occur free in the subject"
                            & " of a subject bound of a protocol item, or in"
                            & " a generic argument of its protocol (§9.4.2)");
                  else
                     declare
                        T : constant Type_Id := Resolve_Type (WR.A);
                        P : constant Symbol_Id := Protocol_Path (WR.B);
                     begin
                        if P = No_Symbol then
                           if not Path_Reported then
                              Error (WR.B, "the path after 'as' shall denote"
                                     & " a protocol");
                           end if;
                        elsif Kind (T) = Ty_Error then
                           null;
                        elsif not In_Proto_Impl
                          and then not Is_Open (T)
                          and then not Is_Open_Protocol (Natural (P))
                        then
                           Error (WI, "a generic parameter shall occur free"
                                  & " in the subject of a subject bound or"
                                  & " in a generic argument of its protocol");
                        elsif not In_Proto_Impl and then Kind (T) = Ty_Param
                        then
                           Error (WI, "the subject of a subject bound shall"
                                  & " not be a type parameter");
                        elsif (for some X of Subs =>
                                 X.T = T and then X.P = Natural (P))
                        then
                           Error (WI, "this subject bound is repeated");
                        else
                           Subs.Append (Subject'(T, Natural (P)));
                        end if;
                     end;
                  end if;
               end;
            end loop;
            Fn_Subjects.Include (N, Subs);
            for X of Subs loop
               Rec.Subjects.Append (X.T);
               Rec.Subjects.Append (Type_Id (X.P));
            end loop;
         end;
      end if;
      Pop_Generics (Rec.Generics);
      return Make (Rec);
   end Fn_Type;

   In_Impl_Block : Boolean := False;

   function New_Fn_Symbol (N : Node_Id; Imported : Boolean) return Symbol_Id is
      R : constant Node := Get (N);
      S : Symbol;
   begin
      if R.Name2 /= Idents.No_Ident
        and then Idents.Image (R.Name2) /= "native"
      then
         Error (N, "unknown invocation interface '"
                & Idents.Image (R.Name2) & "'");
      end if;
      S.Kind := Sym_Fn;
      S.Name := R.Name;
      S.Pos := R.Pos;
      S.Decl := Natural (N);
      S.Imported := Imported;
      S.Pub := R.Flags (F_Pub);
      --  #extern 블록의 서브루틴은 airside fn이다 (§10.5)
      S.Ty := Natural (Fn_Type (N, R.Flags (F_Airside) or else Imported));
      if R.Flags (F_Symbol) then
         --  #symbol: 외부 이름은 그 문자열 (§4.16)
         S.Link_Name := R.Symbol_Text;
      elsif Imported
        or else (R.Flags (F_Extern) and then not In_Impl_Block)
      then
         --  extern이 붙은 implanted subroutine은 외부 이름을 갖지 않는다:
         --  extern은 호출 인터페이스만 고른다 (§4.2)
         S.Link_Name := To_Unbounded_String (Idents.Image (R.Name));
      end if;
      return Add (S);
   end New_Fn_Symbol;

   --  복합 타입 선언 1단계: 이름만 들인다 (선언 순서와 상관없이 참조)
   ---------------------------------------------------------------------
   --  블록 안의 항목 (§4.1): 이름은 그 블록에서만 보인다

   type Local_Name is record
      Name : Idents.Ident;
      Sym  : Symbol_Id;
   end record;
   package Local_Name_Vectors is new Ada.Containers.Vectors
     (Positive, Local_Name);
   package Block_Local_Maps is new Ada.Containers.Ordered_Maps
     (Node_Id, Local_Name_Vectors.Vector, "<", Local_Name_Vectors."=");
   Block_Locals  : Block_Local_Maps.Map;
   Context_Chain : Id_Vectors.Vector;

   procedure Declare_Item_Name (N : Node_Id; Name : Idents.Ident;
                                S : Symbol_Id) is
   begin
      if not Get (N).Flags (F_Local) then
         Names.Declare_Global (Name, S);
         return;
      end if;
      declare
         Chain : constant Id_Vectors.Vector := Chain_Of (N);
         B     : constant Node_Id := Chain.Last_Element;
         L     : Local_Name_Vectors.Vector :=
           (if Block_Locals.Contains (B) then Block_Locals (B)
            else Local_Name_Vectors.Empty_Vector);
      begin
         if (for some X of L => X.Name = Name) then
            Names.Report_Clash (Get (N).Pos, Name);
         end if;
         L.Append (Local_Name'(Name, S));
         Block_Locals.Include (B, L);
      end;
   end Declare_Item_Name;

   procedure Declare_Block_Locals (B : Node_Id) is
   begin
      if Block_Locals.Contains (B) then
         for X of Block_Locals (B) loop
            Names.Declare_Local (X.Name, X.Sym);
         end loop;
      end if;
   end Declare_Block_Locals;

   --  항목 N을 다루는 동안 그것을 둘러싼 블록들의 항목 이름이 보이게
   procedure Set_Context (N : Node_Id) is
      Want : constant Id_Vectors.Vector :=
        (if N = No_Node or else not Get (N).Flags (F_Local)
         then Id_Vectors.Empty_Vector else Chain_Of (N));
   begin
      Names.Current_Namespace :=
        (if N = No_Node then Space_Sym (Root_Unit) else Space_Of (N));
      if Id_Vectors."=" (Want, Context_Chain) then
         return;
      end if;
      for I in 1 .. Natural (Context_Chain.Length) loop
         Names.Pop_Scope;
      end loop;
      Context_Chain := Want;
      Alias_Blocks := Want;
      for B of Want loop
         Names.Push_Scope;
         Declare_Block_Locals (B);
      end loop;
   end Set_Context;

   procedure Declare_Composite (N : Node_Id) is
      R : constant Node := Get (N);
      C : Composite_Info;
      S : Symbol;
   begin
      C.Name := R.Name;
      C.Decl := Natural (N);
      C.Kind := (case R.Kind is
                    when N_Struct => Struct_Type,
                    when N_Enum   => Enum_Type,
                    when others   => Contract_Type);
      C.Inverted := R.Flags (F_Inverted);
      C.Generics := Make_Generics (R.P, N);
      S.Kind := Sym_Type;
      S.Name := R.Name;
      S.Pos := R.Pos;
      S.Decl := Natural (N);
      S.Pub := R.Flags (F_Pub);
      S.Ty := Natural (New_Composite (C));
      Nodes (Positive (N)).Sym := Natural (Add (S));
      Declare_Item_Name (N, R.Name, Symbol_Id (Get (N).Sym));
   end Declare_Composite;

   function Form_Of (R : Node) return Form_Kind is
     (if R.Flags (F_Unit) then Unit_Form
      elsif R.Flags (F_Named) then Named_Form else Unnamed_Form);

   function Field_List (L : List_Id) return Field_Vectors.Vector is
      Fields : Field_Vectors.Vector;
   begin
      for I in 1 .. L.Count loop
         declare
            FN : constant Node_Id := Item (L, I);
            FR : constant Node := Get (FN);
            F  : Field_Info;
         begin
            F.Name := FR.Name;
            F.Ty := Resolve_Type (FR.A);
            F.Pub := FR.Flags (F_Pub);
            F.Airside := FR.Flags (F_Airside);
            F.Mut := FR.Flags (F_Mut);
            F.Pad := FR.Flags (F_Pad);
            F.Default := Natural (FR.B);
            if F.Pad and then FR.B /= No_Node then
               Error (FN, "a '?' field has no default value");
            end if;
            if F.Name /= Idents.No_Ident then
               for G of Fields loop
                  if G.Name = F.Name then
                     Error (FN, "field '" & Idents.Image (F.Name)
                            & "' is declared twice");
                  end if;
               end loop;
            end if;
            Fields.Append (F);
         end;
      end loop;
      return Fields;
   end Field_List;

   --  2의 거듭제곱인 접미사 없는 정수 리터럴 (pack, align)
   function Power_Of_Two (N : Node_Id) return Natural is
   begin
      if Kind (N) = N_Int_Lit and then Get (N).A = No_Node then
         Set_Type (N, Uaddr);
         declare
            V : constant Big_Integer := Int_Value (N);
         begin
            if V > 0 and then V <= 4096 then
               declare
                  P : Natural := To_Integer (V);
               begin
                  while P mod 2 = 0 loop
                     P := P / 2;
                  end loop;
                  if P = 1 then
                     return To_Integer (V);
                  end if;
               end;
            end if;
         end;
      end if;
      Error (N, "expected a power of two greater than zero");
      return 0;
   end Power_Of_Two;

   --  값들을 모두 담는 가장 좁은 정수 타입 (§5.11.2의 3)
   function Smallest_Int (Lo, Hi : Long_Long_Integer) return Type_Id is
   begin
      for Cells of Natural_Array'(1, 2, 4) loop
         declare
            Bits : constant Natural := 8 * Cells;
         begin
            if Lo >= 0 and then Hi < 2 ** Bits then
               return Int (False, Cells);
            elsif Lo < 0 and then Lo >= -(2 ** (Bits - 1))
              and then Hi < 2 ** (Bits - 1)
            then
               return Int (True, Cells);
            end if;
         end;
      end loop;
      return Int (Lo < 0, 8);
   end Smallest_Int;

   function Wild_Count (C : Composite_Info) return Natural is
      Count : Natural := 0;
   begin
      for V of C.Variants loop
         if V.Wild then
            Count := Count + 1;
         end if;
      end loop;
      return Count;
   end Wild_Count;

   --  복합 타입 선언 2단계: 필드, 변형, 판별자, with 절
   procedure Define_Composite (N : Node_Id) is
      R : constant Node := Get (N);
      T : constant Type_Id := Type_Id (Symbols.Get (Symbol_Id (R.Sym)).Ty);
      C : Composite_Info := Info (T);
      Discrim_Given : Type_Id := No_Type;
      Explicit      : Boolean := False;  --  값을 직접 준 변형이 있다
   begin
      Push_Generics (C.Generics);
      if R.Kind = N_Struct then
         C.Form := Form_Of (R);
         C.Fields := Field_List (R.List);
      else
         for I in 1 .. R.List.Count loop
            declare
               VN : constant Node_Id := Item (R.List, I);
               VR : constant Node := Get (VN);
               V  : Variant_Info;
            begin
               V.Name := VR.Name;
               V.Form := Form_Of (VR);
               V.Fields := Field_List (VR.List);
               V.Wild := VR.Flags (F_Wild);
               for W of C.Variants loop
                  if W.Name = V.Name then
                     Error (VN, "variant '" & Idents.Image (V.Name)
                            & "' is declared twice");
                  end if;
               end loop;
               if VR.A /= No_Node then
                  declare
                     Value : Big_Integer := Int_Value (VR.A);
                     Lit   : constant Node := Get (VR.A);
                  begin
                     Set_Type (VR.A, Saddr);
                     if Lit.A /= No_Node then
                        --  접미사가 붙은 리터럴에 sign을 단항 연산으로
                        --  적용한 값 (§4.8): 부호 없는 타입이면 감싼다
                        declare
                           T    : constant Type_Id := Resolve_Type (Lit.A);
                           Bits : Natural;
                           Mag  : constant Big_Integer := abs Value;
                        begin
                           if Kind (T) = Ty_Error then
                              null;
                           elsif not Is_Int (T) then
                              Error (VR.A, "the type suffix of an integer"
                                     & " literal shall name an integer"
                                     & " type");
                           else
                              Bits := 8 * Get (T).Cells;
                              Set_Type (VR.A, T);
                              if (Get (T).Signed
                                  and then (Value
                                              < -(To_Big_Integer (2)
                                                  ** (Bits - 1))
                                            or else Value
                                              >= To_Big_Integer (2)
                                                 ** (Bits - 1)))
                                or else (not Get (T).Signed
                                         and then Mag
                                           >= To_Big_Integer (2) ** Bits)
                              then
                                 Error (VR.A, "the literal does not fit in "
                                        & Quote (T));
                              elsif not Get (T).Signed and then Value < 0
                              then
                                 Value := To_Big_Integer (2) ** Bits - Mag;
                              end if;
                           end if;
                        end;
                     end if;
                     if Value < -(To_Big_Integer (2) ** 63)
                       or else Value >= To_Big_Integer (2) ** 64
                     then
                        Unimplemented (VR.A, "discriminant values beyond"
                                       & " 64 bits (§4.8)");
                     else
                        --  64비트 비트 패턴으로 둔다 (부호는 판별자 타입이)
                        V.Value := Long_Long_Integer'Value
                          (To_String
                             (if Value >= To_Big_Integer (2) ** 63
                              then Value - To_Big_Integer (2) ** 64
                              else Value));
                        V.Canonical := True;
                        Explicit := True;
                     end if;
                  end;
               end if;
               C.Variants.Append (V);
            end;
         end loop;

         --  wild는 많아야 하나, 직접 준 값은 서로 달라야 한다
         if Wild_Count (C) > 1 then
            Error (N, "a type has at most one wild variant");
         end if;
         for I in C.Variants.First_Index .. C.Variants.Last_Index loop
            for J in I + 1 .. C.Variants.Last_Index loop
               if C.Variants (I).Canonical and then C.Variants (J).Canonical
                 and then C.Variants (I).Value = C.Variants (J).Value
               then
                  Error (N, "discriminant value"
                         & C.Variants (J).Value'Image & " is given twice");
               end if;
            end loop;
         end loop;

         --  자동 판별자 배정 (§4.8)
         for I in C.Variants.First_Index .. C.Variants.Last_Index loop
            if not C.Variants (I).Canonical then
               declare
                  V    : Variant_Info := C.Variants (I);
                  Cand : Long_Long_Integer := 0;
               begin
                  while (for some J in C.Variants.First_Index
                                       .. C.Variants.Last_Index =>
                           (C.Variants (J).Canonical or else J < I)
                           and then C.Variants (J).Value = Cand)
                  loop
                     Cand := Cand + 1;
                  end loop;
                  V.Value := Cand;
                  C.Variants.Replace_Element (I, V);
               end;
            end if;
         end loop;

         if R.Kind = N_Contract then
            if C.Variants.Length /= 2 then
               Error (N, "a contract declares exactly two variants");
            elsif Wild_Count (C) /= 1 then
               Error (N, "exactly one variant of a contract is wild");
            end if;
            for V of C.Variants loop
               if V.Form /= Unnamed_Form or else V.Fields.Length /= 1 then
                  Error (N, "each variant of a contract has exactly one"
                         & " unnamed field");
               end if;
            end loop;
         end if;
      end if;

      --  with 절 (§4.12)
      if R.C /= No_Node then
         for I in 1 .. Get (R.C).List.Count loop
            declare
               WN   : constant Node_Id := Item (Get (R.C).List, I);
               WR   : constant Node := Get (WN);
               Word : constant String := Idents.Image (WR.Name);
            begin
               if Word = "copyable" then
                  C.Copyable := True;
               elsif Word = "destruct" then
                  C.Destruct := Natural (WR.A);
               elsif Word = "variadic" then
                  if R.Kind /= N_Struct then
                     Error (WN, "only a struct declares with variadic");
                  end if;
                  C.Variadic_State := True;
               elsif Word = "inv" then
                  if R.Kind /= N_Contract then
                     Error (WN, "only a contract declares inv");
                  else
                     C.Inv := Resolve_Type (WR.A);
                  end if;
               elsif Word = "discrim" then
                  if R.Kind = N_Struct then
                     Error (WN, "a struct has no discriminant");
                  else
                     Discrim_Given := Resolve_Type (WR.A);
                     if not Is_Int (Discrim_Given)
                       and then Discrim_Given /= Void
                       and then Kind (Discrim_Given) /= Ty_Error
                     then
                        Error (WN, "the discrim argument shall be an integer"
                               & " type or void");
                        Discrim_Given := No_Type;
                     end if;
                  end if;
               elsif Word = "repr" then
                  if Idents.Image (WR.Name2) = "pack" then
                     C.Pack := Power_Of_Two (WR.A);
                  elsif Idents.Image (WR.Name2) /= "native" then
                     Error (WN, "unknown repr '" & Idents.Image (WR.Name2)
                            & "'");
                  end if;
               elsif Word = "align" then
                  C.Min_Align := Power_Of_Two (WR.A);
               end if;
            end;
         end loop;
      end if;

      if C.Variadic_State
        and then (C.Copyable or else C.Destruct /= 0 or else C.Pack /= 0)
      then
         Error (R.C, "a with clause shall not combine variadic with repr,"
                & " destruct, or copyable");
      end if;
      if C.Copyable and then C.Destruct /= 0 then
         Error (R.C, "a with clause shall not combine copyable with"
                & " destruct");
      end if;

      --  판별자 타입 (§5.11.2)
      if R.Kind /= N_Struct then
         declare
            Would_Be_Void : constant Boolean :=
              C.Variants.Length <= 1 and then not Explicit;
            Lo, Hi : Long_Long_Integer := 0;
         begin
            for V of C.Variants loop
               Lo := Long_Long_Integer'Min (Lo, V.Value);
               Hi := Long_Long_Integer'Max (Hi, V.Value);
            end loop;
            if Discrim_Given = Void then
               if not Would_Be_Void then
                  Error (N, "discrim(void) needs a type whose discriminant"
                         & " would be void");
               end if;
               C.Disc := Void;
            elsif Discrim_Given /= No_Type then
               if Is_Int (Discrim_Given)
                 and then (for some V of C.Variants =>
                             not V.Wild
                             and then not Fits
                               ((if not Get (Discrim_Given).Signed
                                   and then V.Value < 0
                                 then From_String (V.Value'Image)
                                      + To_Big_Integer (2) ** 64
                                 else From_String (V.Value'Image)),
                                Discrim_Given))
               then
                  Error (N, "a discriminant value does not fit in "
                         & Quote (Discrim_Given));
               end if;
               C.Disc := Discrim_Given;
            elsif Would_Be_Void then
               C.Disc := Void;
            else
               C.Disc := Smallest_Int (Lo, Hi);
            end if;
         end;
      end if;
      Set_Info (T, C);
      if not C.Generics.Is_Empty then
         Types.Refresh_Instances (T);
      end if;
      Pop_Generics (C.Generics);
   end Define_Composite;

   --  contract의 성공 쪽 변형 색인: contract면 wild 아닌 쪽, contract!면
   --  wild 쪽 (§7.2)
   function Success_Variant (T : Type_Id) return Positive is
      C : constant Composite_Info := Info (T);
   begin
      for I in C.Variants.First_Index .. C.Variants.Last_Index loop
         if C.Variants (I).Wild = C.Inverted then
            return I;
         end if;
      end loop;
      return 1;
   end Success_Variant;

   function Payload (T : Type_Id; Success : Boolean) return Type_Id is
   begin
      if Kind (T) = Ty_Verdict then
         return (if Success then Get (T).Pass else Get (T).Fail);
      end if;
      declare
         S : constant Positive := Success_Variant (T);
         C : constant Composite_Info := Info (T);
      begin
         for I in C.Variants.First_Index .. C.Variants.Last_Index loop
            if (I = S) = Success then
               return C.Variants (I).Fields.First_Element.Ty;
            end if;
         end loop;
         return Error_Type;
      end;
   end Payload;

   procedure Check_Against (N : Node_Id; Expected : Type_Id);

   --  복합 타입 선언 마무리: 레이아웃, 기본값, inv 짝
   procedure Finish_Composite (N : Node_Id) is
      R : constant Node := Get (N);
      T : constant Type_Id := Type_Id (Symbols.Get (Symbol_Id (R.Sym)).Ty);
   begin
      --  제네릭 틀은 인스턴스마다 레이아웃을 잡는다
      if not Is_Template (T) then
         begin
            if KSA.Size (T) = Natural'Last then
               raise Program_Error;
            end if;
         exception
            when KSA.Layout_Cycle =>
               Error (N, "the layout of '" & Idents.Image (R.Name)
                      & "' requires itself");
               return;
         end;
      end if;
      Push_Generics (Info (T).Generics);

      declare
         C : constant Composite_Info := Info (T);
      begin
         for F of C.Fields loop
            if F.Default /= 0 then
               Check_Against (Node_Id (F.Default), F.Ty);
            end if;
         end loop;
         for V of C.Variants loop
            for F of V.Fields loop
               if F.Default /= 0 then
                  Check_Against (Node_Id (F.Default), F.Ty);
               end if;
            end loop;
         end loop;

         if C.Inv /= No_Type and then Kind (C.Inv) /= Ty_Error then
            if Kind (C.Inv) /= Ty_Composite or else not Is_Contract (C.Inv)
              or else Info (C.Inv).Inv /= T
            then
               Error (N, "the type that inv names shall declare inv back to '"
                      & Idents.Image (R.Name) & "'");
            elsif Payload (C.Inv, True) /= Payload (T, False)
              or else Payload (C.Inv, False) /= Payload (T, True)
            then
               Error (N, "the payload types of an inverted pair shall be"
                      & " swapped");
            end if;
         end if;
      end;
      Pop_Generics (Info (T).Generics);
   end Finish_Composite;

   procedure Declare_Static (N : Node_Id);
   procedure Check_Static (N : Node_Id);

   --  평가해 둔 protocol의 기본 implanted constant (§9.1)
   package Default_Sets is new Ada.Containers.Ordered_Sets (Node_Id);
   Default_Consts : Default_Sets.Set;
   function Is_Default_Const (N : AST.Node_Id) return Boolean is
     (Default_Consts.Contains (N));

   Handler : Node_Id := No_Node;
   function Trap_Handler return Node_Id is (Handler);

   --  fn() -> ! (§7.10)
   function Trap_Type return Type_Id is
      Rec : Type_Rec;
   begin
      Rec.Kind := Ty_Fn;
      Rec.Ret := Never;
      return Make (Rec);
   end Trap_Type;

   --  검사 중에 만드는 식별자 패턴과 이름 식
   function Fresh_Pat (Name : Idents.Ident; At_N : Node_Id) return Node_Id is
      P : Node;
   begin
      P.Kind := N_Pat_Ident;
      P.Pos := Get (At_N).Pos;
      P.Name := Name;
      P.Flags (F_Bind) := True;
      return Add (P);
   end Fresh_Pat;

   function Fresh_Name (Name : Idents.Ident; At_N : Node_Id) return Node_Id
   is
      Seg  : Node;
      Path : Node;
      N    : Node;
   begin
      Seg.Kind := N_Segment;
      Seg.Pos := Get (At_N).Pos;
      Seg.Name := Name;
      Path.Kind := N_Path;
      Path.Pos := Seg.Pos;
      Path.List := Make_List (Id_Vectors.To_Vector (Add (Seg), 1));
      N.Kind := N_Name;
      N.Pos := Seg.Pos;
      N.A := Add (Path);
      return Add (N);
   end Fresh_Name;

   ---------------------------------------------------------------------
   --  번역 시점 평가의 뿌리 (§6.11)

   package Node_Sets is new Ada.Containers.Ordered_Sets (Node_Id);
   In_Check  : Node_Sets.Set;     --  초기식을 검사하는 중인 static·const
   Root_Set  : Node_Sets.Set;
   Root_List : Id_Vectors.Vector;
   package Cell_Maps is new Ada.Containers.Ordered_Maps
     (Node_Id, Evaluator.Byte_Vectors.Vector, "<", Evaluator.Byte_Vectors."=");
   Root_Values : Cell_Maps.Map;

   procedure Add_Root (N : Node_Id; T : Type_Id) is
   begin
      if Has_Refs (T) then
         Unimplemented (N, "translation-time evaluation of values that hold"
                        & " references (§6.11)");
      elsif Kind (T) = Ty_Composite and then Info (T).Destruct /= 0 then
         Unimplemented (N, "translation-time evaluation of values with"
                        & " destructors (§6.11)");
      elsif not Root_Set.Contains (N) then
         Root_Set.Include (N);
         Root_List.Append (N);
      end if;
   end Add_Root;

   function Is_Root (N : Node_Id) return Boolean is (Root_Set.Contains (N));

   --  #extern(xlat) 서브루틴의 호출: 인자도 번역 시점에 평가하므로 실행
   --  중의 바인딩을 쓸 수 없다 (§10.5, §6.11)
   procedure Xlat_Call (N : Node_Id; T : Type_Id) is
      procedure Walk (X : Node_Id) is
      begin
         if X = No_Node or else Kind (X) in Type_Node then
            return;
         end if;
         declare
            XR : constant Node := Get (X);
         begin
            if XR.Kind = N_Name and then XR.Sym /= 0
              and then Symbols.Get (Symbol_Id (XR.Sym)).Kind
                         in Sym_Local | Sym_Param | Sym_Dep
            then
               Error (X, "the operands of an invocation of a subroutine"
                      & " declared in an #extern(xlat) namespace are"
                      & " evaluated at translation time and shall not name"
                      & " '" & Idents.Image (Symbols.Get
                                              (Symbol_Id (XR.Sym)).Name)
                      & "'");
            end if;
            Walk (XR.A);
            Walk (XR.B);
            Walk (XR.C);
            for I in 1 .. XR.List.Count loop
               Walk (Item (XR.List, I));
            end loop;
         end;
      end Walk;
   begin
      for I in 1 .. Get (N).List.Count loop
         Walk (Item (Get (N).List, I));
      end loop;
      if Kind (T) in Ty_Ref | Ty_Slice | Ty_Fn then
         Unimplemented (N, "results of #extern(xlat) subroutines that hold"
                        & " addresses of the translation machine (§10.5)");
      elsif Kind (T) not in Ty_Error | Ty_Never then
         Add_Root (N, T);
      end if;
   end Xlat_Call;

   function Root_Expr (N : Node_Id) return Node_Id is
     (if Kind (N) = N_Const_Block then Get (N).A
      elsif Kind (N) = N_Call then N else Get (N).B);

   function Root_Type (N : Node_Id) return Type_Id is (Type_Of (N));

   procedure Set_Value (N : Node_Id; Cells : Evaluator.Byte_Vectors.Vector)
   is
   begin
      Root_Values.Include (N, Cells);
   end Set_Value;

   function Value_Of (N : Node_Id) return Evaluator.Byte_Vectors.Vector is
     (Root_Values (N));

   --  뿌리가 평가하는 동안 읽을 수 있는 다른 뿌리: 식과, 식에서 이름으로
   --  닿는 서브루틴 본문에 나오는 뿌리 static·const와 const 블록
   procedure Root_Deps (E : Node_Id; Self : Node_Id;
                        Seen : in out Node_Sets.Set;
                        Into : in out Node_Sets.Set) is
   begin
      if E = No_Node then
         return;
      end if;
      declare
         R : constant Node := Get (E);
      begin
         if R.Kind = N_Const_Block and then E /= Self then
            if Root_Set.Contains (E) then
               Into.Include (E);
            end if;
            return;
         elsif R.Kind = N_Name and then R.Sym /= 0 then
            declare
               S : constant Symbol := Symbols.Get (Symbol_Id (R.Sym));
            begin
               if S.Kind = Sym_Static and then S.Decl /= 0
                 and then Root_Set.Contains (Node_Id (S.Decl))
               then
                  Into.Include (Node_Id (S.Decl));
               elsif S.Kind = Sym_Static and then Const_Impls.Contains (R.Sym)
               then
                  --  어느 implantation의 상수인지는 인스턴스가 정한다
                  for C of Const_Impls (R.Sym) loop
                     if Root_Set.Contains (C) then
                        Into.Include (C);
                     end if;
                  end loop;
               elsif S.Kind = Sym_Fn and then S.Decl /= 0
                 and then not Seen.Contains (Node_Id (S.Decl))
               then
                  Seen.Include (Node_Id (S.Decl));
                  Root_Deps (Get (Node_Id (S.Decl)).B, Self, Seen, Into);
               end if;
            end;
         end if;
         Root_Deps (R.A, Self, Seen, Into);
         Root_Deps (R.B, Self, Seen, Into);
         Root_Deps (R.C, Self, Seen, Into);
         Root_Deps (R.D, Self, Seen, Into);
         Root_Deps (R.P, Self, Seen, Into);
         for I in 1 .. R.List.Count loop
            Root_Deps (Item (R.List, I), Self, Seen, Into);
         end loop;
      end;
   end Root_Deps;

   function Roots return Id_Vectors.Vector is
      Order : Id_Vectors.Vector;
      Done, Active : Node_Sets.Set;

      procedure Visit (N : Node_Id) is
         Seen, Deps : Node_Sets.Set;
      begin
         if Done.Contains (N) then
            return;
         elsif Active.Contains (N) then
            Error (N, "this translation-time evaluation reads its own value"
                   & " (§6.11)");
            return;
         end if;
         Active.Include (N);
         Root_Deps (Root_Expr (N), N, Seen, Deps);
         for D of Deps loop
            Visit (D);
         end loop;
         Active.Exclude (N);
         Done.Include (N);
         Order.Append (N);
      end Visit;
   begin
      for N of Root_List loop
         Visit (N);
      end loop;
      return Order;
   end Roots;

   --  protocol 선언 (§9.3): selftype은 그 protocol을 bound로 갖는 타입
   --  매개변수이고, 항목은 그것을 첫 타입 매개변수로 갖는 제네릭이다
   procedure Declare_Protocol (N : Node_Id) is
      R    : constant Node := Get (N);
      Info : Protocol_Info :=
        (if Protocols.Contains (R.Sym) then Protocols (R.Sym)
         else (others => <>));
   begin
      Push_Generics (Info.Gens);
      In_Protocol_Body := True;
      if R.A /= No_Node then
         for J in 1 .. Get (R.A).List.Count loop
            declare
               B    : constant Node := Get (Item (Get (R.A).List, J));
               S    : constant Symbol_Id :=
                 (if B.A = No_Node then No_Symbol else Protocol_Path (B.A));
            begin
               if B.A = No_Node then
                  Info.Builtins.Append (Node_Id (B.Name));
               elsif S = No_Symbol then
                  if not Path_Reported then
                     Error (Item (Get (R.A).List, J), "the path of a bound"
                            & " element shall denote a protocol");
                  end if;
               else
                  Info.Supers.Append (Type_Id (S));
               end if;
            end;
         end loop;
      end if;
      Protocols.Include (R.Sym, Info);
      if (for some Q of Info.Supers => Entails (Natural (Q), R.Sym)) then
         Error (N, "a protocol shall not entail itself");
         Info.Supers.Clear;
         Protocols.Include (R.Sym, Info);
      end if;
      Info.Self := Type_Param
        (Natural (N), 0, Idents.Intern ("selftype"),
         Entails_Builtin (R.Sym, "integer"),
         Entails_Builtin (R.Sym, "numeric"),
         Entails_Builtin (R.Sym, "primitive"),
         Entails_Builtin (R.Sym, "copyable"),
         Type_Vectors.To_Vector (Type_Id (R.Sym), 1),
         Entails_Builtin (R.Sym, "atomic"),
         Entails_Builtin (R.Sym, "transact"),
         Entails_Builtin (R.Sym, "variadic"));
      --  selftype의 bound는 그 protocol 하나 (§9.2, zone 3)
      Bound_Order.Include
        (Info.Self, Int_Vectors.To_Vector (Integer (R.Sym), 1));
      Current_Selftype := Info.Self;
      for J in 1 .. R.List.Count loop
         declare
            F  : constant Node_Id := Item (R.List, J);
            FR : constant Node := Get (F);
            S  : Symbol_Id;
            Key : constant Long_Long_Integer := Item_Key (0, FR.Name);
         begin
            if Info.Methods.Contains (Key) or else Info.Consts.Contains (Key)
            then
               Error (F, "'" & Idents.Image (FR.Name)
                      & "' is declared twice in this protocol");
            elsif FR.Kind = N_Static then
               --  implanted constant (§9.3): 타입에 selftype이 나올 수 있다
               declare
                  C : Symbol;
               begin
                  C.Kind := Sym_Static;
                  C.Name := FR.Name;
                  C.Pos := FR.Pos;
                  C.Decl := Natural (F);
                  C.Pub := True;
                  C.Ty := Natural (Resolve_Type (FR.A));
                  S := Add (C);
                  Nodes (Positive (F)).Sym := Natural (S);
                  Nodes (Positive (F)).Ty := C.Ty;
                  Info.Consts.Insert (Key, S);
                  Method_Owner.Include (Natural (S), R.Sym);
               end;
            else
               In_Impl_Block := True;
               S := New_Fn_Symbol (F, False);
               In_Impl_Block := False;
               declare
                  Sym : Symbol := Symbols.Get (S);
                  FT  : Type_Rec := Get (Type_Id (Sym.Ty));
               begin
                  --  selftype이 항목 자신의 매개변수보다 앞선다 (§9.2)
                  FT.Generics.Prepend (Info.Self);
                  Sym.Ty := Natural (Make (FT));
                  Symbols.Table (Positive (S)) := Sym;
               end;
               Nodes (Positive (F)).Sym := Natural (S);
               Info.Methods.Insert (Key, S);
               Method_Owner.Include (Natural (S), R.Sym);
            end if;
         end;
      end loop;
      Current_Selftype := No_Type;
      Protocols.Include (R.Sym, Info);
      Pop_Generics (Info.Gens);
      In_Protocol_Body := False;
   end Declare_Protocol;

   --  항목 N(의 타입과 식)이 제네릭 매개변수 Gens의 이름을 쓰는가
   function Names_Generic (N : Node_Id; Gens : Type_Vectors.Vector)
                           return Boolean is
      function Walk (X : Node_Id) return Boolean is
      begin
         if X = No_Node then
            return False;
         end if;
         declare
            R : constant Node := Get (X);
         begin
            if R.Kind = N_Segment
              and then (for some G of Gens =>
                          Get (G).Param_Name = R.Name)
            then
               return True;
            end if;
            if Walk (R.A) or else Walk (R.B) or else Walk (R.C) then
               return True;
            end if;
            for I in 1 .. R.List.Count loop
               if Walk (Item (R.List, I)) then
                  return True;
               end if;
            end loop;
            return False;
         end;
      end Walk;
   begin
      return not Gens.Is_Empty and then Walk (N);
   end Names_Generic;

   --  T에 맞는 impl(…) 블록이 P에 준 항목 Key
   function Blanket_Const (T : Type_Id; P : Natural; Key : Long_Long_Integer)
                           return Symbol_Id is
      BA : Type_Vectors.Vector;
      BI : constant Natural := Find_Proto_Blanket (T, P, BA);
   begin
      if BI /= 0 and then Proto_Blankets (BI).Items.Contains (Key) then
         return Proto_Blankets (BI).Items (Key);
      end if;
      return No_Symbol;
   end Blanket_Const;

   --  protocol impl 블록 (§9.4)
   procedure Declare_Protocol_Impl_1 (N : Node_Id;
                                      Gens : Type_Vectors.Vector) is
      R    : constant Node := Get (N);
      T    : constant Type_Id := Resolve_Type (R.A);
      P    : constant Symbol_Id := Protocol_Path (R.B);
      Provided : Item_Maps.Map;
   begin
      Nodes (Positive (N)).Ty := Natural (T);
      if P = No_Symbol then
         if not Path_Reported then
            Error (R.B, "the path after 'as' shall denote a protocol");
         end if;
         return;
      elsif Kind (T) = Ty_Error then
         return;
      elsif Has_Impl (T, Natural (P)) then
         Error (N, Quote (T) & " already implants '"
                & Idents.Image (Symbols.Get (P).Name) & "'");
         return;
      end if;
      if not Gens.Is_Empty then
         declare
            Probe : Type_Vectors.Vector;
         begin
            Probe.Append (No_Type, Gens.Length);
            Unify (T, T, Gens, Probe);
            for I in 1 .. Natural (Gens.Length) loop
               if Probe (I) = No_Type then
                  Error (N, "the parameter '"
                         & Idents.Image (Get (Gens (I)).Param_Name)
                         & "' has no parameter anchor");
                  return;
               end if;
            end loop;
         end;
         --  이미 있는 impl과 겹치면 안 된다 (§9.4)
         for C in Proto_Impls.Iterate loop
            declare
               K    : constant Long_Long_Integer := Impl_Maps.Key (C);
               Args : Type_Vectors.Vector;
            begin
               if K mod 2 ** 32 = Long_Long_Integer (P)
                 and then Blanket_Match (T, Gens, Type_Id (K / 2 ** 32), Args)
               then
                  Error (N, "this implantation of '"
                         & Idents.Image (Symbols.Get (P).Name)
                         & "' overlaps the one on "
                         & Quote (Type_Id (K / 2 ** 32)));
                  return;
               end if;
            end;
         end loop;
         for I in 1 .. Get (R.P).List.Count loop
            if Get (Item (Get (R.P).List, I)).List.Count > 0 then
               Error (Item (Get (R.P).List, I), "the impl(...) parameter list"
                      & " of a protocol impl block shall place no bound"
                      & " upon a parameter");
            end if;
         end loop;
      end if;
      --  protocol이 entail하는 bound를 대상 타입이 만족해야 한다 (§9.4)
      if not Satisfies
        (T, Type_Param (Natural (N), 0, Idents.Intern ("selftype"),
                        Get (Protocols (Natural (P)).Self).Bound_Integer,
                        Get (Protocols (Natural (P)).Self).Bound_Numeric,
                        Get (Protocols (Natural (P)).Self).Bound_Primitive,
                        Get (Protocols (Natural (P)).Self).Bound_Copyable,
                        Type_Vectors.Empty_Vector,
                        Get (Protocols (Natural (P)).Self).Bound_Atomic,
                        Get (Protocols (Natural (P)).Self).Bound_Transact,
                        Get (Protocols (Natural (P)).Self).Bound_Variadic))
      then
         Error (N, Quote (T) & " does not satisfy the bound that '"
                & Idents.Image (Symbols.Get (P).Name) & "' entails");
      end if;
      Nodes (Positive (N)).Sym := Natural (P);
      declare
         PI : constant Protocol_Info := Protocols (Natural (P));
      begin
         Current_Selftype := T;
         for J in 1 .. R.List.Count loop
            declare
               F   : constant Node_Id := Item (R.List, J);
               FR  : constant Node := Get (F);
               Key : constant Long_Long_Integer := Item_Key (0, FR.Name);
               S   : Symbol_Id;
            begin
               if FR.Kind = N_Static and then Names_Generic (F, Gens) then
                  Unimplemented (F, "implanted constants of generic protocol"
                                 & " implantations that name the generic"
                                 & " parameters (§9.1)");
               elsif FR.Kind = N_Static then
                  if not PI.Consts.Contains (Key) then
                     Error (F, "'" & Idents.Image (Symbols.Get (P).Name)
                            & "' declares no constant '"
                            & Idents.Image (FR.Name) & "'");
                  elsif Provided.Contains (Key) then
                     Error (F, "'" & Idents.Image (FR.Name)
                            & "' is provided twice");
                  else
                     declare
                        Want : constant Type_Id :=
                          Substitute (Type_Id (Symbols.Get
                                                 (PI.Consts.Element (Key)).Ty),
                                      Type_Vectors.To_Vector (PI.Self, 1),
                                      Type_Vectors.To_Vector (T, 1));
                        C    : Symbol;
                        PC   : constant Natural :=
                          Natural (PI.Consts.Element (Key));
                        L    : Id_Vectors.Vector :=
                          (if Const_Impls.Contains (PC)
                           then Const_Impls.Element (PC)
                           else Id_Vectors.Empty_Vector);
                     begin
                        if FR.A /= No_Node and then Resolve_Type (FR.A) /= Want
                        then
                           Error (F, "'" & Idents.Image (FR.Name) & "' shall"
                                  & " have type " & Quote (Want));
                        end if;
                        Const_Expected.Include (F, Want);
                        C.Kind := Sym_Static;
                        C.Name := FR.Name;
                        C.Pos := FR.Pos;
                        C.Decl := Natural (F);
                        S := Add (C);
                        Nodes (Positive (F)).Sym := Natural (S);
                        Provided.Insert (Key, S);
                        L.Append (F);
                        Const_Impls.Include (PC, L);
                     end;
                  end if;
               elsif not PI.Methods.Contains (Key) then
                  Error (F, "'" & Idents.Image (Symbols.Get (P).Name)
                         & "' declares no item '" & Idents.Image (FR.Name)
                         & "'");
               elsif Provided.Contains (Key) then
                  Error (F, "'" & Idents.Image (FR.Name)
                         & "' is provided twice");
               else
                  In_Impl_Block := True;
                  S := New_Fn_Symbol (F, False);
                  In_Impl_Block := False;
                  if not Gens.Is_Empty then
                     Blanket_Item_Syms.Include (Natural (S));
                     declare
                        Sym : Symbol := Symbols.Get (S);
                        FT  : Type_Rec := Get (Type_Id (Sym.Ty));
                     begin
                        FT.Generics.Prepend_Vector (Gens);
                        Sym.Ty := Natural (Make (FT));
                        Symbols.Table (Positive (S)) := Sym;
                     end;
                  end if;
                  declare
                     Sym  : Symbol := Symbols.Get (S);
                     Mine : constant Type_Rec := Get (Type_Id (Sym.Ty));
                     Decl : Type_Rec :=
                       Get (Type_Id (Symbols.Get (PI.Methods (Key)).Ty));
                     Img  : String := Image (T) & "_"
                       & Idents.Image (Symbols.Get (P).Name);
                  begin
                     --  protocol의 선언에서 selftype을 대상 타입으로, 항목
                     --  자신의 매개변수를 impl의 것으로 바꾼 것과 같아야
                     --  한다 (§9.3 protocol congruence와 같은 비교)
                     declare
                        From : Type_Vectors.Vector :=
                          Type_Vectors.To_Vector (PI.Self, 1);
                        To   : Type_Vectors.Vector :=
                          Type_Vectors.To_Vector (T, 1);
                        Own  : constant Natural :=
                          Natural (Decl.Generics.Length) - 1;
                        Base : constant Integer :=
                          Integer (Mine.Generics.Length) - Own;
                     begin
                        if Natural (Mine.Generics.Length)
                             /= Natural (Gens.Length) + Own
                        then
                           Error (F, "'" & Idents.Image (FR.Name) & "' shall"
                                  & " declare" & Own'Image
                                  & " generic parameter"
                                  & (if Own = 1 then "" else "s"));
                        else
                           for I in 1 .. Own loop
                              declare
                                 A : constant Type_Rec :=
                                   Get (Decl.Generics (I + 1));
                                 B : constant Type_Rec :=
                                   Get (Mine.Generics (Base + I));
                              begin
                                 if A.Bound_Integer /= B.Bound_Integer
                                   or else A.Bound_Numeric /= B.Bound_Numeric
                                   or else A.Bound_Primitive
                                             /= B.Bound_Primitive
                                   or else A.Bound_Copyable
                                             /= B.Bound_Copyable
                                   or else A.Bound_Atomic /= B.Bound_Atomic
                                   or else A.Bound_Transact
                                             /= B.Bound_Transact
                                   or else A.Bound_Variadic
                                             /= B.Bound_Variadic
                                   or else Type_Vectors."/="
                                             (A.Protocols, B.Protocols)
                                 then
                                    Error (F, "the generic parameter '"
                                           & Idents.Image (B.Param_Name)
                                           & "' shall bear the bound the"
                                           & " protocol declares");
                                 end if;
                              end;
                              From.Append (Decl.Generics (I + 1));
                              To.Append (Mine.Generics (Base + I));
                           end loop;
                        end if;
                        Decl := Get (Substitute (Make (Decl), From, To));
                     end;
                     if Type_Vectors."/=" (Mine.Params, Decl.Params)
                       or else Mine.Ret /= Decl.Ret
                       or else Mine.Variadic /= Decl.Variadic
                       or else Mine.Airside /= Decl.Airside
                       or else Mine.Invocation /= Decl.Invocation
                       or else Mine.Default_Routes /= Decl.Default_Routes
                       or else Route_Vectors."/=" (Mine.Routes, Decl.Routes)
                     then
                        Error (F, "'" & Idents.Image (FR.Name) & "' does not"
                               & " state the signature the protocol"
                               & " declares");
                     end if;
                     for C of Img loop
                        if C not in 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' then
                           C := '_';
                        end if;
                     end loop;
                     Sym.Link_Name := To_Unbounded_String
                       ("kp_" & Img & "_" & Idents.Image (FR.Name));
                     Symbols.Table (Positive (S)) := Sym;
                  end;
                  Nodes (Positive (F)).Sym := Natural (S);
                  Provided.Insert (Key, S);
               end if;
            end;
         end loop;
         Current_Selftype := No_Type;
         --  본문이 없는 원형은 모두 주어야 한다
         for C in PI.Methods.Iterate loop
            declare
               M : constant Symbol_Id := Item_Maps.Element (C);
            begin
               if not Provided.Contains (Item_Maps.Key (C))
                 and then Get (Node_Id (Symbols.Get (M).Decl)).B = No_Node
               then
                  Error (N, "'" & Idents.Image (Symbols.Get (M).Name)
                         & "' of '" & Idents.Image (Symbols.Get (P).Name)
                         & "' is not provided");
               end if;
            end;
         end loop;
         for C in PI.Consts.Iterate loop
            declare
               M : constant Symbol_Id := Item_Maps.Element (C);
            begin
               if not Provided.Contains (Item_Maps.Key (C)) then
                  if Get (Node_Id (Symbols.Get (M).Decl)).B = No_Node then
                     Error (N, "the constant '"
                            & Idents.Image (Symbols.Get (M).Name) & "' of '"
                            & Idents.Image (Symbols.Get (P).Name)
                            & "' is not provided");
                  elsif Mentions_Selftype
                          (Get (Node_Id (Symbols.Get (M).Decl)).A)
                    or else Mentions_Selftype
                              (Get (Node_Id (Symbols.Get (M).Decl)).B)
                  then
                     Unimplemented (N, "default implanted constants of"
                                    & " protocols that name selftype"
                                    & " (§9.1)");
                  else
                     --  기본값을 그대로: protocol의 상수가 이 impl의 상수다
                     Provided.Insert (Item_Maps.Key (C), M);
                  end if;
               end if;
            end;
         end loop;
      end;
      if Gens.Is_Empty then
         Proto_Impls.Include (Impl_Key (T, Natural (P)), Provided);
      else
         Proto_Blankets.Append
           (Proto_Blanket'(T, Gens, Natural (P), Provided));
      end if;
   end Declare_Protocol_Impl_1;

   procedure Declare_Protocol_Impl (N : Node_Id) is
      Gens : constant Type_Vectors.Vector :=
        Inherit_Bounds (Inherit_Bounds (Make_Generics (Get (N).P, N),
                                        Get (N).A), Get (N).B);
   begin
      Push_Generics (Gens);
      In_Proto_Impl := True;
      Declare_Protocol_Impl_1 (N, Gens);
      In_Proto_Impl := False;
      Pop_Generics (Gens);
   end Declare_Protocol_Impl;

   ---------------------------------------------------------------------
   --  use (§4.13.2): 경로가 가리키는 것을 지금 이름공간에 다시 들인다

   Uses_Done : Node_Sets.Set;

   function Has_Variant (T : Type_Id; M : Idents.Ident) return Boolean is
     (Kind (T) = Ty_Composite and then Is_Variant (T)
      and then (for some V of Info (T).Variants => V.Name = M));

   --  이름 Name을 경로 Prefix(와 Child)의 별칭으로 지금 이름공간에
   procedure Add_Use_Alias (N, E : Node_Id; Name : Idents.Ident;
                            Prefix : Node_Id;
                            Child : Idents.Ident := Idents.No_Ident) is
      K : constant String :=
        (if Get (N).Flags (F_Local)
         then Block_Alias_Key (Chain_Of (N).Last_Element, Name)
         else Alias_Key (Names.Current_Namespace, Name));
      P : Node := Get (Prefix);
   begin
      if Names.Clash (Name) /= No_Symbol or else Use_Aliases.Contains (K) then
         --  '*'는 이미 있는 이름을 건너뛴다
         if Child = Idents.No_Ident then
            Names.Report_Clash (Get (E).Pos, Name);
         end if;
         return;
      end if;
      if Child /= Idents.No_Ident then
         declare
            Segs : Id_Vectors.Vector;
            C    : Node := Get (Item (P.List, P.List.Count));
         begin
            for I in 1 .. P.List.Count loop
               Segs.Append (Item (P.List, I));
            end loop;
            C.Name := Child;
            C.List := Empty_List;
            Segs.Append (Add (C));
            P.List := Make_List (Segs);
         end;
      end if;
      Use_Aliases.Include (K, Add (P));
   end Add_Use_Alias;

   --  T에 inherent impl이 준 항목의 이름들
   function Inherent_Names (T : Type_Id) return Id_Name_Vectors.Vector is
      R : Id_Name_Vectors.Vector;
      U : constant Node := Get (Root_Unit);
   begin
      for I in 1 .. U.List.Count loop
         declare
            X : constant Node := Get (Item (U.List, I));
         begin
            if X.Kind = N_Impl and then X.B = No_Node then
               for J in 1 .. X.List.Count loop
                  declare
                     It : constant Node := Get (Item (X.List, J));
                  begin
                     if It.Name /= Idents.No_Ident
                       and then Impl_Items.Contains (Item_Key (T, It.Name))
                       and then not R.Contains (It.Name)
                     then
                        R.Append (It.Name);
                     end if;
                  end;
               end loop;
            end if;
         end;
      end loop;
      return R;
   end Inherent_Names;

   procedure Resolve_Uses (Unit : Node_Id; Final : Boolean) is
      U        : constant Node := Get (Unit);
      Progress : Boolean := True;

      --  항목 하나를 풀면 True
      function Try (N, E : Node_Id) return Boolean is
         R    : constant Node := Get (E);
         Path : constant Node := Get (R.A);
         S    : Symbol_Id := No_Symbol;
         Pub  : constant Boolean := Get (N).Flags (F_Pub);
      begin
         if Path.List.Count = 0 then
            return False;
         end if;
         S := First_Segment (Get (Item (Path.List, 1)).Name, E);
         for I in 2 .. Path.List.Count loop
            if S = No_Symbol then
               return False;
            elsif Symbols.Get (S).Kind = Sym_Type
              and then I = Path.List.Count
            then
               --  T::v, T::item: variant나 implanted item (§4.13.2)
               if not Final then
                  return False;
               end if;
               declare
                  T  : constant Type_Id := Type_Id (Symbols.Get (S).Ty);
                  M  : constant Idents.Ident := Get (Item (Path.List, I)).Name;
                  Am : Boolean := False;
               begin
                  if not (Has_Variant (T, M)
                          or else Impl_Items.Contains (Item_Key (T, M))
                          or else Blanket_Item (T, M, Am) /= No_Symbol)
                  then
                     Error (E, Quote (T) & " has no variant or implanted item"
                            & " '" & Idents.Image (M) & "'");
                  elsif Pub then
                     Unimplemented (E, "pub use of variants and implanted"
                                    & " items (§4.13.2)");
                  else
                     Add_Use_Alias (N, E, R.Name, R.A);
                  end if;
               end;
               return True;
            elsif Symbols.Get (S).Kind /= Sym_Namespace then
               return False;
            end if;
            S := Member (S, Get (Item (Path.List, I)).Name, E);
         end loop;
         if S = No_Symbol then
            return False;
         end if;
         if R.Flags (F_Ellipsis) then
            --  보이는 자식 전부: 모든 선언이 들어온 뒤에
            if not Final then
               return False;
            elsif Symbols.Get (S).Kind = Sym_Type then
               --  타입의 자식: variant와 inherent impl의 항목 (§4.13.2)
               declare
                  T : constant Type_Id := Type_Id (Symbols.Get (S).Ty);
               begin
                  if Pub then
                     Unimplemented (E, "pub use of the children of a type"
                                    & " (§4.13.2)");
                     return True;
                  end if;
                  if Is_Variant (T) and then Kind (T) = Ty_Composite then
                     for V of Info (T).Variants loop
                        Add_Use_Alias (N, E, V.Name, R.A, V.Name);
                     end loop;
                  end if;
                  for Name of Inherent_Names (T) loop
                     Add_Use_Alias (N, E, Name, R.A, Name);
                  end loop;
               end;
               return True;
            elsif Symbols.Get (S).Kind /= Sym_Namespace then
               Error (E, "the path before '*' shall reach a namespace or a"
                      & " type");
               return True;
            end if;
            declare
               T : constant Symbol_Id :=
                 (if Alias_Target.Contains (S) then Alias_Target (S) else S);
               Owner : constant Symbol_Id :=
                 (if Extern_Space.Contains (T) then Extern_Space (T) else T);
            begin
               for X of Names.Members (T) loop
                  if (X.Pub or else Inside (Names.Current_Namespace, Owner))
                    and then Names.Clash (X.Name) = No_Symbol
                  then
                     if Get (N).Flags (F_Local) then
                        Declare_Item_Name (N, X.Name, X.Sym);
                     else
                        Names.Declare_Global (X.Name, X.Sym, Pub);
                     end if;
                  end if;
               end loop;
            end;
            return True;
         end if;
         if Get (N).Flags (F_Local) then
            Declare_Item_Name (N, R.Name, S);
         elsif Names.Clash (R.Name) /= No_Symbol then
            Names.Report_Clash (R.Pos, R.Name);
         else
            Names.Declare_Global (R.Name, S, Pub);
         end if;
         return True;
      end Try;
   begin
      while Progress loop
         Progress := False;
         for I in 1 .. U.List.Count loop
            if Kind (Item (U.List, I)) = N_Use then
               Set_Context (Item (U.List, I));
               declare
                  N : constant Node_Id := Item (U.List, I);
               begin
                  for J in 1 .. Get (N).List.Count loop
                     declare
                        E : constant Node_Id := Item (Get (N).List, J);
                     begin
                        if not Uses_Done.Contains (E)
                          and then Try (N, E)
                        then
                           Uses_Done.Include (E);
                           Progress := True;
                        end if;
                     end;
                  end loop;
               end;
            end if;
         end loop;
      end loop;
      if Final then
         for I in 1 .. U.List.Count loop
            if Kind (Item (U.List, I)) = N_Use then
               for J in 1 .. Get (Item (U.List, I)).List.Count loop
                  if not Uses_Done.Contains
                           (Item (Get (Item (U.List, I)).List, J))
                  then
                     Error (Item (Get (Item (U.List, I)).List, J),
                            "this use path names nothing that is visible"
                            & " here");
                  end if;
               end loop;
            end if;
         end loop;
      end if;
      Set_Context (No_Node);
   end Resolve_Uses;

   procedure Collect (Unit : Node_Id) is
      U : constant Node := Get (Unit);
   begin
      Root_Unit := Unit;
      Names.Current_Namespace := Space_Sym (Unit);
      --  0단계: protocol의 이름 (복합 타입의 bound가 먼저 쓴다)
      for I in 1 .. U.List.Count loop
         Set_Context (Item (U.List, I));
         declare
            N : constant Node_Id := Item (U.List, I);
            R : constant Node := Get (N);
            S : Symbol;
         begin
            if R.Kind = N_Protocol then
               if Names.Clash (R.Name) /= No_Symbol then
                  Names.Report_Clash (R.Pos, R.Name);
               end if;
               S.Kind := Sym_Protocol;
               S.Name := R.Name;
               S.Pos := R.Pos;
               S.Decl := Natural (N);
               S.Pub := R.Flags (F_Pub);
               Nodes (Positive (N)).Sym := Natural (Add (S));
               Declare_Item_Name (N, R.Name, Symbol_Id (Get (N).Sym));
            end if;
         end;
      end loop;

      --  protocol의 제네릭 매개변수 (§9.3): 경로 P[args]가 인자 수를 본다
      for I in 1 .. U.List.Count loop
         Set_Context (Item (U.List, I));
         if Kind (Item (U.List, I)) = N_Protocol then
            declare
               N    : constant Node_Id := Item (U.List, I);
               Info : Protocol_Info;
            begin
               Info.Gens := Make_Generics (Get (N).P, N);
               Info.Args := Info.Gens;
               Info.Origin := Get (N).Sym;
               Protocols.Include (Get (N).Sym, Info);
            end;
         end if;
      end loop;

      --  1단계: 이름
      for I in 1 .. U.List.Count loop
         Set_Context (Item (U.List, I));
         declare
            N : constant Node_Id := Item (U.List, I);
            R : constant Node := Get (N);
         begin
            if R.Kind = N_Protocol then
               goto Named;
            end if;
            if Names.Clash (R.Name) /= No_Symbol then
               Names.Report_Clash (R.Pos, R.Name);
            end if;
            if R.Kind in N_Struct | N_Enum | N_Contract then
               Declare_Composite (N);
            elsif R.Kind = N_Module then
               Declare_Item_Name (N, R.Name, Space_Sym (N));
            elsif R.Kind = N_Add then
               --  가져온 단위의 이름공간에 이름을 붙인다 (§10.4)
               for J in 1 .. R.List.Count loop
                  declare
                     E : constant Node := Get (Item (R.List, J));
                     A : Symbol;
                     X : Symbol_Id;
                  begin
                     A.Kind := Sym_Namespace;
                     A.Name := E.Name;
                     A.Pos := E.Pos;
                     A.Pub := R.Flags (F_Pub);
                     A.Decl := Natural (Item (R.List, J));
                     X := Add (A);
                     if E.Sym /= 0 then
                        Alias_Target.Include (X, Space_Sym (Node_Id (E.Sym)));
                     end if;
                     Declare_Item_Name (N, E.Name, X);
                  end;
               end loop;
            elsif R.Kind = N_Type_Alias then
               declare
                  S : Symbol;
               begin
                  S.Kind := Sym_Type;
                  S.Name := R.Name;
                  S.Pos := R.Pos;
                  S.Decl := Natural (N);
                  S.Pub := R.Flags (F_Pub);
                  S.Ty := 0;
                  Nodes (Positive (N)).Sym := Natural (Add (S));
                  Declare_Item_Name (N, R.Name, Symbol_Id (Get (N).Sym));
               end;
            end if;
            <<Named>>
         end;
      end loop;

      Resolve_Uses (Unit, Final => False);

      --  2단계: 타입의 내용
      for I in 1 .. U.List.Count loop
         Set_Context (Item (U.List, I));
         if Kind (Item (U.List, I)) in N_Struct | N_Enum | N_Contract then
            Define_Composite (Item (U.List, I));
         end if;
      end loop;

      --  별칭이 가리키는 타입 (값 경로가 그 타입을 쓰기 전에)
      for I in 1 .. U.List.Count loop
         Set_Context (Item (U.List, I));
         if Kind (Item (U.List, I)) = N_Type_Alias then
            declare
               Ignored : constant Type_Id :=
                 Alias_Type (Symbol_Id (Get (Item (U.List, I)).Sym));
            begin
               null;
            end;
         end if;
      end loop;

      Composites_Ready := True;
      for D of Deferred_Referents loop
         if D.Atomic then
            Check_Atomic_Referent (D.Node, D.Target, D.Slice);
         else
            Check_Shared_Referent (D.Node, D.Target);
         end if;
      end loop;
      Deferred_Referents.Clear;

      --  protocol의 bound와 항목 (§9.3): impl 블록보다 먼저
      Impl_Generics.Clear;
      for I in 1 .. U.List.Count loop
         Set_Context (Item (U.List, I));
         if Kind (Item (U.List, I)) = N_Protocol then
            Declare_Protocol (Item (U.List, I));
         end if;
      end loop;
      --  선언이 모두 갖춰졌으니 지금까지 만든 인스턴스를 채운다
      Protocols_Ready := True;
      declare
         Pending : Type_Vectors.Vector;
      begin
         for C in Proto_Instances.Iterate loop
            Pending.Append (Type_Id (Inst_Key_Maps.Element (C)));
         end loop;
         for X of Pending loop
            Fill_Instance (Natural (X));
         end loop;
      end;

      --  3단계: 서브루틴과 #extern
      for I in 1 .. U.List.Count loop
         Set_Context (Item (U.List, I));
         declare
            N : constant Node_Id := Item (U.List, I);
            R : constant Node := Get (N);
         begin
            case R.Kind is
               when N_Static =>
                  Declare_Static (N);
               when N_Impl =>
                  if R.B /= No_Node then
                     Declare_Protocol_Impl (N);
                     goto Next_Item;
                  end if;
                  --  inherent impl 블록 (§9.1). impl(...)이 있으면 그
                  --  매개변수는 각 implanted subroutine의 타입 매개변수다.
                  Impl_Generics :=
                    Inherit_Bounds (Make_Generics (R.P, N), R.A);
                  Push_Generics (Impl_Generics);
                  declare
                     T0 : constant Type_Id := Resolve_Type (R.A);
                     T  : constant Type_Id :=
                       (if Impl_Generics.Is_Empty then T0
                        else Template_Of (T0));
                  begin
                     if not Impl_Generics.Is_Empty
                       and then (Kind (T0) /= Ty_Composite or else T = T0)
                       and then Kind (T0) /= Ty_Error
                     then
                        --  impl(T) T 같은 것: 맞춰 보아 그 타입 위에 있다
                        declare
                           Probe : Type_Vectors.Vector;
                        begin
                           Probe.Append (No_Type, Impl_Generics.Length);
                           Unify (T0, T0, Impl_Generics, Probe);
                           for I in 1 .. Natural (Impl_Generics.Length) loop
                              if Probe (I) = No_Type then
                                 Error (N, "the parameter '"
                                        & Idents.Image
                                            (Get (Impl_Generics (I))
                                               .Param_Name)
                                        & "' has no parameter anchor");
                              end if;
                           end loop;
                        end;
                        Blankets.Append (Blanket'(T0, Impl_Generics));
                     end if;
                     Nodes (Positive (N)).Ty := Natural (T0);
                     Current_Selftype := T0;
                     for J in 1 .. R.List.Count loop
                        declare
                           F   : constant Node_Id := Item (R.List, J);
                           FR  : constant Node := Get (F);
                           S   : Symbol_Id;
                           Key : constant Long_Long_Integer :=
                             Item_Key (T, FR.Name);
                        begin
                           if Kind (T) = Ty_Error then
                              null;
                           elsif Impl_Items.Contains (Key) then
                              Error (F, "'" & Idents.Image (FR.Name)
                                     & "' is already implanted on "
                                     & Quote (T));
                           elsif FR.Kind = N_Static then
                              --  implanted constant (§9.1): 번역 시점 상수
                              if Names_Generic (F, Impl_Generics) then
                                 Unimplemented
                                   (F, "implanted constants of generic"
                                    & " implantations that name the"
                                    & " generic parameters (§9.1)");
                              end if;
                              declare
                                 C : Symbol;
                              begin
                                 C.Kind := Sym_Static;
                                 C.Name := FR.Name;
                                 C.Pos := FR.Pos;
                                 C.Decl := Natural (F);
                                 C.Pub := FR.Flags (F_Pub);
                                 S := Add (C);
                                 Nodes (Positive (F)).Sym := Natural (S);
                                 Impl_Items.Insert (Key, S);
                              end;
                           else
                              In_Impl_Block := True;
                              S := New_Fn_Symbol (F, False);
                              In_Impl_Block := False;
                              declare
                                 Sym : Symbol := Symbols.Get (S);
                                 Img : String := Image (T);
                                 FT  : Type_Rec := Get (Type_Id (Sym.Ty));
                              begin
                                 FT.Generics.Prepend_Vector (Impl_Generics);
                                 Sym.Ty := Natural (Make (FT));
                                 for C of Img loop
                                    if C not in 'a' .. 'z' | 'A' .. 'Z'
                                                | '0' .. '9' | '_'
                                    then
                                       C := '_';
                                    end if;
                                 end loop;
                                 Sym.Link_Name := To_Unbounded_String
                                   ("km_" & Img & "_"
                                    & Idents.Image (FR.Name));
                                 Symbols.Table (Positive (S)) := Sym;
                              end;
                              Nodes (Positive (F)).Sym := Natural (S);
                              Impl_Items.Insert (Key, S);
                              if not Impl_Generics.Is_Empty then
                                 Impl_Targets.Include (Natural (S), T0);
                              end if;
                           end if;
                        end;
                     end loop;
                     Current_Selftype := No_Type;
                  end;
                  Pop_Generics (Impl_Generics);
               when N_Fn =>
                  declare
                     S : constant Symbol_Id := New_Fn_Symbol (N, False);
                  begin
                     Nodes (Positive (N)).Sym := Natural (S);
                     if (R.Flags (F_Local)
                         or else Namespace_Of (N) /= Root_Unit)
                       and then not R.Flags (F_Extern)
                       and then not R.Flags (F_Symbol)
                     then
                        --  블록·이름공간마다 같은 이름이 있을 수 있다
                        declare
                           Sym : Symbol := Symbols.Get (S);
                        begin
                           Sym.Link_Name := To_Unbounded_String
                             ("kf_" & Idents.Image (R.Name) & "_"
                              & Img (Natural (N)));
                           Symbols.Table.Replace_Element (Positive (S), Sym);
                        end;
                     end if;
                     if R.Flags (F_Static) then
                        --  trap 처리기: 이름을 들이지 않는다 (§7.10.1)
                        if Handler /= No_Node then
                           Error (N, "a translation unit shall declare at"
                                  & " most one trap handler");
                        end if;
                        Handler := N;
                     else
                        Declare_Item_Name (N, R.Name, S);
                     end if;
                  end;
               when N_Extern =>
                  declare
                     NS_Rec : Symbol;
                     NS     : Symbol_Id;
                  begin
                     NS_Rec.Kind := Sym_Namespace;
                     NS_Rec.Name := R.Name;
                     NS_Rec.Pos := R.Pos;
                     NS_Rec.Decl := Natural (N);
                     NS_Rec.Pub := R.Flags (F_Pub);
                     NS := Add (NS_Rec);
                     Nodes (Positive (N)).Sym := Natural (NS);
                     Extern_Space.Include (NS, Names.Current_Namespace);
                     Declare_Item_Name (N, R.Name, NS);
                     for J in 1 .. R.List.Count loop
                        declare
                           M  : constant Node_Id := Item (R.List, J);
                           MR : constant Node := Get (M);
                           S  : Symbol_Id;
                        begin
                           if Names.Lookup_Member (NS, MR.Name) /= No_Symbol
                           then
                              Names.Report_Clash (MR.Pos, MR.Name);
                           end if;
                           if MR.Kind = N_Static then
                              --  가져온 permanent object (§10.5)
                              declare
                                 X : Symbol;
                                 T : constant Type_Id := Resolve_Type (MR.A);
                              begin
                                 X.Kind := Sym_Static;
                                 X.Name := MR.Name;
                                 X.Pos := MR.Pos;
                                 X.Ty := Natural (T);
                                 X.Decl := Natural (M);
                                 X.Mutable := MR.Flags (F_Mut);
                                 X.Pub := MR.Flags (F_Pub);
                                 X.Imported := True;
                                 X.Link_Name :=
                                   (if MR.Flags (F_Symbol) then MR.Symbol_Text
                                    else To_Unbounded_String
                                           (Idents.Image (MR.Name)));
                                 S := Add (X);
                                 Nodes (Positive (M)).Ty := Natural (T);
                                 if Has_Exclusive (T) then
                                    Error (M, "the type of a static"
                                           & " declaration shall not be or"
                                           & " have an exclusive reference"
                                           & " type");
                                 end if;
                              end;
                           else
                              S := New_Fn_Symbol (M, True);
                           end if;
                           if R.Flags (F_Xlat) then
                              if MR.Kind = N_Static then
                                 Unimplemented (M, "permanent objects of an"
                                                & " #extern(xlat) namespace"
                                                & " (§10.5)");
                              end if;
                              declare
                                 X : Symbol := Symbols.Get (S);
                              begin
                                 X.Xlat := True;
                                 Symbols.Table (Positive (S)) := X;
                              end;
                           end if;
                           Nodes (Positive (M)).Sym := Natural (S);
                           Names.Declare_Member (NS, MR.Name, S);
                        end;
                     end loop;
                  end;
               when others =>
                  null;
            end case;
         end;
         <<Next_Item>>
      end loop;

      Resolve_Uses (Unit, Final => True);

      --  한 번역 단위에서 외부 이름은 겹치지 않는다 (§4.16)
      declare
         package Name_Sets is new Ada.Containers.Indefinite_Ordered_Sets
           (String);
         Seen : Name_Sets.Set;
      begin
         for I in 1 .. U.List.Count loop
            declare
               N : constant Node_Id := Item (U.List, I);
               R : constant Node := Get (N);
            begin
               if R.Kind in N_Fn | N_Static and then R.Sym /= 0
                 and then (R.Kind = N_Static or else R.B /= No_Node)
                 and then Length (Symbols.Get (Symbol_Id (R.Sym)).Link_Name)
                          > 0
               then
                  declare
                     L : constant String :=
                       To_String (Symbols.Get (Symbol_Id (R.Sym)).Link_Name);
                  begin
                     if Seen.Contains (L) then
                        Error (N, "the external name '" & L & "' is carried"
                               & " by another definition");
                     else
                        Seen.Include (L);
                     end if;
                  end;
               end if;
            end;
         end loop;
      end;

      --  protocol impl의 대상은 protocol의 bound도 만족해야 한다 (§9.4)
      for I in 1 .. U.List.Count loop
         Set_Context (Item (U.List, I));
         declare
            R : constant Node := Get (Item (U.List, I));
         begin
            if R.Kind = N_Impl and then R.B /= No_Node and then R.Sym /= 0
              and then Protocols.Contains (R.Sym)
            then
               for Q of Protocols (R.Sym).Supers loop
                  if not Witnessed (Type_Id (R.Ty), Natural (Q)) then
                     Error (Item (U.List, I), Quote (Type_Id (R.Ty))
                            & " does not implant '"
                            & Idents.Image (Symbols.Get (Symbol_Id (Q)).Name)
                            & "', which '"
                            & Idents.Image (Symbols.Get (Symbol_Id (R.Sym))
                                              .Name)
                            & "' requires");
                  end if;
               end loop;
            end if;
         end;
      end loop;

      --  4단계: 레이아웃과 기본값
      for I in 1 .. U.List.Count loop
         Set_Context (Item (U.List, I));
         if Kind (Item (U.List, I)) in N_Struct | N_Enum | N_Contract then
            Finish_Composite (Item (U.List, I));
         end if;
      end loop;

      --  static·const의 초기식 (§4.4, §4.5, §6.11)
      for I in 1 .. U.List.Count loop
         Set_Context (Item (U.List, I));
         if Kind (Item (U.List, I)) = N_Static then
            Check_Static (Item (U.List, I));
         elsif Kind (Item (U.List, I)) = N_Impl then
            --  implanted constant: selftype은 그 impl의 대상 (§9.1)
            Current_Selftype := Type_Id (Get (Item (U.List, I)).Ty);
            for J in 1 .. Get (Item (U.List, I)).List.Count loop
               if Kind (Item (Get (Item (U.List, I)).List, J)) = N_Static
               then
                  Check_Static (Item (Get (Item (U.List, I)).List, J));
               end if;
            end loop;
            Current_Selftype := No_Type;
         elsif Kind (Item (U.List, I)) = N_Protocol then
            --  기본 implanted constant (§9.1): selftype을 쓰지 않으면 한
            --  번 평가해 모든 impl이 함께 쓴다
            for J in 1 .. Get (Item (U.List, I)).List.Count loop
               declare
                  C : constant Node_Id :=
                    Item (Get (Item (U.List, I)).List, J);
               begin
                  if Kind (C) = N_Static and then Get (C).B /= No_Node
                    and then Get (C).Sym /= 0
                    and then not Mentions_Selftype (Get (C).A)
                    and then not Mentions_Selftype (Get (C).B)
                  then
                     Check_Static (C);
                     Default_Consts.Include (C);
                  end if;
               end;
            end loop;
         end if;
      end loop;
      Set_Context (No_Node);
   end Collect;

   ---------------------------------------------------------------------
   --  식 검사

   --  §8.2.3 참조 캐스트의 네 가지 변환
   type Conversion is (Same, Landside, Needs_Airside, Forbidden);

   function Ref_Conversion (From, To : Type_Id) return Conversion is
      F      : constant Type_Rec := Get (From);
      T      : constant Type_Rec := Get (To);
      Result : Conversion := Landside;

      F_Mut  : constant Boolean := F.Mods.Mut;
      T_Mut  : constant Boolean := T.Mods.Mut;
      F_Atom : constant Boolean := F.Mods.Atomic;
      T_Atom : constant Boolean := T.Mods.Atomic;

      procedure Note (C : Conversion; Modifier : Boolean := True) is
         --  비관리 원천에서는 수식자 변환의 실패가 airside 요구가 된다
         Effective : constant Conversion :=
           (if C = Forbidden and then Modifier and then F.Ref_Tribe = Unmanaged
            then Needs_Airside else C);
      begin
         if Effective > Result then
            Result := Effective;
         end if;
      end Note;

   begin
      if From = To then
         return Same;
      end if;
      case F.Ref_Tribe is
         when Exclusive => null;
         when Shared =>
            if T.Ref_Tribe = Exclusive then
               Note (Forbidden, Modifier => False);
            end if;
         when Unmanaged =>
            if T.Ref_Tribe /= Unmanaged then
               Note (Needs_Airside, Modifier => False);
            end if;
      end case;
      if F.Mods.Volatile and then not T.Mods.Volatile then
         Note (Forbidden);
      end if;
      if T_Mut and then not F_Mut then
         Note (Forbidden);
      end if;
      if F_Atom and then not T_Atom then
         Note (Needs_Airside);
      end if;
      return Result;
   end Ref_Conversion;

   --  decay: 대상 타입이 같고 airside 없이 허용되는 캐스트 (§8.2.3)
   function Decays (From, To : Type_Id) return Boolean is
     ((Kind (From) = Ty_Ref and then Kind (To) = Ty_Ref
       and then Get (From).Target = Get (To).Target
       and then Ref_Conversion (From, To) in Same | Landside)
      --  &[T; N]은 대응하는 slice 참조로 (§8.2.5), 그 앞에 참조 사이의
      --  decay가 올 수 있다 (§6.8)
      or else (Kind (From) = Ty_Ref and then Kind (To) = Ty_Slice
               and then Kind (Get (From).Target) = Ty_Array
               and then Get (Get (From).Target).Target = Get (To).Target
               and then Ref_Conversion
                          (From, Ref (Get (From).Target, Get (To).Ref_Tribe,
                                      Get (To).Mods)) in Same | Landside));

   --  &T는 같은 tribe와 수식자의 &dyn P로 decay한다: T에 P의
   --  implantation이 witnessed될 때 (§9.6)
   function Dyn_Decays (From, To : Type_Id) return Boolean is
     (Kind (From) = Ty_Ref and then Is_Dyn_Ref (To)
      and then Kind (Get (From).Target) /= Ty_Dyn
      and then Get (From).Ref_Tribe = Get (To).Ref_Tribe
      and then Get (From).Ref_Tribe /= Unmanaged
      and then Get (From).Mods = Get (To).Mods
      and then Witnessed (Get (From).Target, Get (Get (To).Target).Index));

   package Decay_Maps is new Ada.Containers.Ordered_Maps (Node_Id, Type_Id);
   Decay_Map : Decay_Maps.Map;

   function Decayed (N : AST.Node_Id) return Natural is
     (if Decay_Map.Contains (N) then Natural (Decay_Map.Element (N))
      else 0);

   --  N을 검사하고 그 타입이 Expected에 배정될 수 있는지 본다 (§6.8)
   procedure Check_Against (N : Node_Id; Expected : Type_Id) is
      T : constant Type_Id := Check_Expr (N, Expected);
   begin
      if T = Expected or else Kind (T) in Ty_Error | Ty_Never
        or else Kind (Expected) = Ty_Error
      then
         return;
      elsif Decays (T, Expected) or else Dyn_Decays (T, Expected) then
         Decay_Map.Include (N, Expected);
         return;
      end if;
      Error (N, "expected " & Quote (Expected) & ", found " & Quote (T));
   end Check_Against;

   --  초기식의 타입이 합성으로 정해지지 않아 이용 지점을 기다리는 바인딩
   --  (§5.12 use site). 그 타입은 기대 타입이 있는 첫 이용 지점이 정하고,
   --  기대 타입 없이 먼저 쓰이면 기본 타입이 된다.
   type Literal_Binding is record
      Init    : Node_Id := No_Node;
      Assigns : AST.Id_Vectors.Vector;   --  타입이 정해진 뒤 검사할 대입
   end record;
   package Literal_Maps is new Ada.Containers.Ordered_Maps
     (Natural, Literal_Binding);
   Literal_Bindings : Literal_Maps.Map;
   Defaulted        : AST.Id_Vectors.Vector;  --  기본 타입이 된 그런 바인딩

   --  이름 하나짜리 식이 이용 지점을 기다리는 바인딩을 가리키면 그 심볼
   function Literal_Binding_Of (N : Node_Id) return Natural is
   begin
      if Kind (N) /= N_Name or else Get (N).A = No_Node
        or else Get (Get (N).A).List.Count /= 1
        or else Get (Item (Get (Get (N).A).List, 1)).List.Count /= 0
      then
         return 0;
      end if;
      declare
         S : constant Symbol_Id :=
           Names.Lookup (Get (Item (Get (Get (N).A).List, 1)).Name);
      begin
         return (if Literal_Bindings.Contains (Natural (S)) then Natural (S)
                 else 0);
      end;
   end Literal_Binding_Of;

   --  합성으로 타입이 정해지지 않는 식: 접미사 없는 정수 리터럴과 그
   --  부호 붙임, 그런 피연산자끼리의 산술, 그리고 이용 지점을 기다리는
   --  바인딩의 이름 (§5.12)
   function Undetermined (N : Node_Id) return Boolean is
      R : constant Node := (if N = No_Node then (others => <>) else Get (N));
   begin
      case R.Kind is
         when N_Name =>
            return Literal_Binding_Of (N) /= 0;
         when N_Int_Lit | N_Float_Lit =>
            return R.A = No_Node;
         when N_Unary =>
            return R.Op in P_Minus | P_Plus | P_Bang
              and then Undetermined (R.A);
         when N_Binary =>
            return R.Op in P_Plus | P_Minus | P_Star | P_Slash | P_Percent
                         | P_Amp | P_Pipe | P_Caret
              and then Undetermined (R.A) and then Undetermined (R.B);
         when N_Cast =>
            --  e as ?: 대상은 checking이 정한다 (§5.12)
            return Kind (R.B) = N_Infer_Type;
         when others =>
            return False;
      end case;
   end Undetermined;

   --  범위 검사 없이 리터럴의 타입만 정한다
   function Literal_Type (N : Node_Id; Expected : Type_Id) return Type_Id
   is
      R : constant Node := Get (N);
      T : Type_Id;
   begin
      if R.A /= No_Node then
         T := Resolve_Type (R.A);
         if Kind (T) = Ty_Error then
            return T;
         elsif not Is_Int (T) then
            Error (N, "the type suffix of an integer literal shall name an"
                   & " integer type");
            return Error_Type;
         end if;
      elsif Int_Like (Expected) or else Is_Float (Expected) then
         --  기대 타입이 부동소수점이면 자릿값을 반올림한다 (§3.5.1)
         T := Expected;
      elsif Expected = No_Type then
         --  합성이 정해지지 않으면 기본 타입 (§3.5.1, §5.3.1)
         T := (if R.Flags (F_Cellbits) then Uaddr else Saddr);
      elsif Kind (Expected) = Ty_Error then
         return Expected;
      else
         Error (N, "an integer literal cannot have type " & Quote (Expected));
         return Error_Type;
      end if;
      return T;
   end Literal_Type;

   --  부동소수점 리터럴 (§3.5.2): 접미, 기대 타입, 아니면 fe8s23
   package Big_Maps is new Ada.Containers.Ordered_Maps
     (Node_Id, Big_Integer);
   Float_Literal_Bits : Big_Maps.Map;

   function Check_Float_Literal (N : Node_Id; Expected : Type_Id)
                                 return Type_Id
   is
      R    : constant Node := Get (N);
      T    : Type_Id;
      Bits : Big_Integer;
      Why  : Unbounded_String;
   begin
      if R.A /= No_Node then
         T := Resolve_Type (R.A);
         if Kind (T) = Ty_Error then
            return T;
         elsif not Is_Float (T) then
            Error (N, "the type suffix of a floating radix point number"
                   & " literal shall name a floating radix point number"
                   & " type");
            return Error_Type;
         end if;
      elsif Is_Float (Expected) then
         T := Expected;
      elsif Expected = No_Type then
         T := Default_Float;
      elsif Kind (Expected) = Ty_Error then
         return Expected;
      else
         Error (N, "a floating radix point number literal cannot have type "
                & Quote (Expected));
         return Error_Type;
      end if;
      declare
         Text : constant String := To_String (R.Text);
         Neg  : constant Boolean :=
           Text'Length > 0 and then Text (Text'First) = '-';
      begin
         --  패턴의 리터럴은 부호를 글자로 갖는다 (§4.11)
         Floats.Literal ((if Neg then Text (Text'First + 1 .. Text'Last)
                          else Text),
                         Get (T).Exp_Bits, Get (T).Sig_Bits, Bits, Why);
         if Neg then
            Bits := Bits + To_Big_Integer (2)
                      ** (Get (T).Exp_Bits + Get (T).Sig_Bits);
         end if;
      end;
      if Length (Why) > 0 then
         Error (N, To_String (Why));
         return Error_Type;
      end if;
      Float_Literal_Bits.Include (N, Bits);
      return T;
   end Check_Float_Literal;

   function Literal_Bits (N : Node_Id) return Big_Integer is
     (if Kind (N) = N_Float_Lit then Float_Literal_Bits (N)
      else Floats.Integer_Bits (Int_Value (N), Get (Type_Of (N)).Exp_Bits,
                                Get (Type_Of (N)).Sig_Bits));

   --  리터럴의 전순서 키 (§5.4.3): W비트 비트열을 부호 없이 비교하면
   --  전순서가 되게 바꾼 값
   function Float_Key (N : Node_Id) return Big_Integer is
      W    : constant Natural := 8 * Get (Type_Of (N)).Cells;
      Bits : constant Big_Integer := Literal_Bits (N);
      Half : constant Big_Integer := To_Big_Integer (2) ** (W - 1);
   begin
      if Bits >= Half then
         return To_Big_Integer (2) ** W - 1 - Bits;
      end if;
      return Bits + Half;
   end Float_Key;

   function Check_Int_Literal (N : Node_Id; Expected : Type_Id)
                               return Type_Id
   is
      T : constant Type_Id := Literal_Type (N, Expected);
   begin
      if Int_Like (T) and then not Fits (Int_Value (N), T) then
         Error (N, "value does not fit in " & Quote (T));
         return Error_Type;
      end if;
      return T;
   end Check_Int_Literal;

   --  airside 안에서만 허용되는 연산 (§2.7)
   procedure Require_Airside (N : Node_Id; What : String) is
   begin
      if Airside_Depth = 0 then
         Error (N, What & " requires airside");
      end if;
   end Require_Airside;

   --  값 위치의 경로가 가리키는 것: 바인딩이나 서브루틴, 타입, 변형
   type Value_Kind is (V_None, V_Symbol, V_Type, V_Variant);

   type Value_Target is record
      Kind    : Value_Kind := V_None;
      Sym     : Symbol_Id := No_Symbol;
      --  V_Type, V_Variant. 인자를 생략한 verdict면 No_Type.
      Ty      : Type_Id := No_Type;
      Variant : Natural := 0;
   end record;

   function Resolve_Value_1 (N : Node_Id) return Value_Target;
   function Resolve_Value (N : Node_Id) return Value_Target is
   begin
      Expand_Use (Get (N).A);
      return Resolve_Value_1 (N);
   end Resolve_Value;

   function Resolve_Value_1 (N : Node_Id) return Value_Target is
      Path   : constant Node := Get (Get (N).A);
      Count  : constant Natural := Path.List.Count;
      First  : constant Node := Get (Item (Path.List, 1));
      Name   : constant String := Idents.Image (First.Name);
      S      : Symbol_Id := First_Segment (First.Name, N);
      Result : Value_Target;

      function Seg (I : Positive) return Node is (Get (Item (Path.List, I)));

      function Not_Found (What : Idents.Ident) return Value_Target is
      begin
         Error (N, "unknown name '" & Idents.Image (What) & "'");
         return (others => <>);
      end Not_Found;

      --  T::Name이 implanted item이면 그 심볼, 없으면 No_Symbol (§9.2.1).
      --  inherent impl 둘이 주면 알리고 Ambiguous.
      Ambiguous : Boolean := False;
      function Implanted (T : Type_Id; Name : Idents.Ident) return Symbol_Id
      is
         B : constant Symbol_Id := Blanket_Item (T, Name, Ambiguous);
      begin
         if Ambiguous or else (B /= No_Symbol
                               and then Impl_Items.Contains
                                          (Item_Key (T, Name)))
         then
            Ambiguous := True;
            Error (N, "'" & Idents.Image (Name) & "' is ambiguous: two"
                   & " inherent impl blocks on " & Quote (T) & " provide it");
            return No_Symbol;
         elsif Impl_Items.Contains (Item_Key (T, Name)) then
            return Impl_Items (Item_Key (T, Name));
         elsif B /= No_Symbol then
            Path_Selves.Include (N, T);
            return B;
         end if;
         return No_Symbol;
      end Implanted;

   begin
      if First.Kind = N_Qual_Segment then
         --  (T impl P)::item (§9.2.1): P만 선언한 것으로 찾는다
         declare
            T  : constant Type_Id := Resolve_Type (First.A);
            P  : constant Symbol_Id := Protocol_Path (First.B);
         begin
            if P = No_Symbol then
               if not Path_Reported then
                  Error (N, "the path after 'impl' shall denote a protocol");
               end if;
               return Result;
            elsif Kind (T) = Ty_Error then
               return Result;
            elsif not Witnessed (T, Natural (P)) then
               Error (N, Quote (T) & " does not implant '"
                      & Idents.Image (Symbols.Get (P).Name) & "'");
               return Result;
            elsif Count /= 2 then
               Error (N, "expected one item after a qualified segment");
               return Result;
            end if;
            declare
               Key : constant Long_Long_Integer :=
                 Item_Key (0, Seg (2).Name);
               PI  : constant Protocol_Info := Protocols (Natural (P));
               X   : Symbol_Id := No_Symbol;
            begin
               if PI.Consts.Contains (Key) then
                  if Is_Open (T) then
                     --  인스턴스에서 구체 타입의 상수를 고른다
                     Qual_Selves.Include (N, T);
                     X := PI.Consts (Key);
                  elsif Proto_Impls.Contains (Impl_Key (T, Natural (P)))
                    and then Proto_Impls (Impl_Key (T, Natural (P)))
                               .Contains (Key)
                  then
                     X := Proto_Impls (Impl_Key (T, Natural (P))) (Key);
                  elsif Blanket_Const (T, Natural (P), Key) /= No_Symbol then
                     --  impl(…) 블록이 준 상수 (§9.1)
                     X := Blanket_Const (T, Natural (P), Key);
                  else
                     --  impl이 주지 않았다: protocol의 기본값 (§9.1)
                     X := PI.Consts (Key);
                     if Get (Node_Id (Symbols.Get (X).Decl)).B = No_Node then
                        Error (N, Quote (T) & " implants no '"
                               & Idents.Image (Seg (2).Name) & "', and the"
                               & " protocol gives it no default");
                        return Result;
                     elsif Mentions_Selftype
                             (Get (Node_Id (Symbols.Get (X).Decl)).A)
                     then
                        Unimplemented (N, "default implanted constants of"
                                       & " protocols whose types name"
                                       & " selftype (§9.1)");
                        return Result;
                     end if;
                  end if;
               elsif PI.Methods.Contains (Key) then
                  --  protocol의 서브루틴 자체로: selftype은 T (§9.2.1).
                  --  impl이 준 본문인지 기본 본문인지는 인스턴스가 정한다.
                  X := PI.Methods (Key);
                  Path_Selves.Include (N, T);
               else
                  return Not_Found (Seg (2).Name);
               end if;
               Nodes (Positive (N)).Sym := Natural (X);
               return (V_Symbol, X, No_Type, 0);
            end;
         end;
      end if;
      for I in 1 .. Count loop
         if Seg (I).List.Count > 0
           and then not (I = 1 and then S = No_Symbol
                         and then Name = "verdict")
           and then not (I = Count and then S /= No_Symbol
                         and then Symbols.Get (S).Kind in Sym_Fn | Sym_Type)
           and then not (I = 1 and then S /= No_Symbol
                         and then Symbols.Get (S).Kind = Sym_Type)
         then
            Unimplemented (N, "generic arguments (§4.10)");
            return Result;
         end if;
      end loop;

      if S = No_Symbol and then Name = "selftype"
        and then Current_Selftype /= No_Type and then Count <= 2
      then
         --  selftype, selftype::item, selftype::variant (§9.2)
         declare
            T : constant Type_Id := Current_Selftype;
         begin
            if Count = 1 then
               return (V_Type, No_Symbol, T, 0);
            end if;
            S := Implanted (T, Seg (2).Name);
            if S /= No_Symbol then
               Nodes (Positive (N)).Sym := Natural (S);
               return (V_Symbol, S, No_Type, 0);
            elsif Ambiguous then
               return Result;
            elsif Is_Variant (T) and then Kind (T) = Ty_Composite then
               for V in Info (T).Variants.First_Index
                        .. Info (T).Variants.Last_Index
               loop
                  if Variant (T, V).Name = Seg (2).Name then
                     return (V_Variant, No_Symbol, T, V);
                  end if;
               end loop;
            end if;
            return Not_Found (Seg (2).Name);
         end;
      elsif S = No_Symbol and then Name in "super" | "srcroot" then
         return Result;   --  First_Segment가 이미 알렸다
      elsif S = No_Symbol then
         if Name = "verdict" then
            if First.List.Count = 2 then
               Result.Ty := Verdict (Resolve_Type (Item (First.List, 1)),
                                     Resolve_Type (Item (First.List, 2)));
            elsif First.List.Count /= 0 then
               Error (N, "'verdict' takes two generic arguments");
               return Result;
            end if;
            if Count = 1 then
               Result.Kind := V_Type;
            elsif Count = 2 and then Idents.Image (Seg (2).Name) = "Pass" then
               Result := (V_Variant, No_Symbol, Result.Ty, 1);
            elsif Count = 2 and then Idents.Image (Seg (2).Name) = "Fail" then
               Result := (V_Variant, No_Symbol, Result.Ty, 2);
            else
               return Not_Found (Seg (Count).Name);
            end if;
            return Result;
         elsif Builtin (Name) /= No_Type and then Count = 1 then
            return (V_Type, No_Symbol, Builtin (Name), 0);
         elsif Builtin (Name) /= No_Type and then Count = 2 then
            --  Type::item (§9.2.1)
            S := Implanted (Builtin (Name), Seg (2).Name);
            if S /= No_Symbol then
               Nodes (Positive (N)).Sym := Natural (S);
               return (V_Symbol, S, No_Type, 0);
            elsif Ambiguous then
               return Result;
            end if;
         end if;
         return Not_Found (First.Name);
      end if;

      for I in 2 .. Count loop
         case Symbols.Get (S).Kind is
            when Sym_Namespace =>
               S := Member (S, Seg (I).Name, N);
               if S = No_Symbol then
                  return Not_Found (Seg (I).Name);
               end if;
            when Sym_Type =>
               declare
                  T : constant Type_Id := Type_Id (Symbols.Get (S).Ty);
               begin
                  if I = Count
                    and then Impl_Items.Contains (Item_Key (T, Seg (I).Name))
                    and then not (Seg (1).List.Count = 0
                                  and then Blanket_Item
                                    (T, Seg (I).Name, Ambiguous) /= No_Symbol)
                  then
                     S := Impl_Items (Item_Key (T, Seg (I).Name));
                     Nodes (Positive (N)).Sym := Natural (S);
                     return (V_Symbol, S, No_Type, 0);
                  end if;
                  if I = Count and then Seg (1).List.Count = 0 then
                     S := Implanted (T, Seg (I).Name);
                     if S /= No_Symbol then
                        Nodes (Positive (N)).Sym := Natural (S);
                        return (V_Symbol, S, No_Type, 0);
                     elsif Ambiguous then
                        return Result;
                     end if;
                  end if;
                  if I = Count and then Is_Variant (T) then
                     for V in Info (T).Variants.First_Index
                              .. Info (T).Variants.Last_Index
                     loop
                        if Variant (T, V).Name = Seg (I).Name then
                           return (V_Variant, S, T, V);
                        end if;
                     end loop;
                  end if;
                  return Not_Found (Seg (I).Name);
               end;
            when others =>
               Error (N, "'" & Idents.Image (Symbols.Get (S).Name)
                      & "' is not a namespace");
               return Result;
         end case;
      end loop;

      if Symbols.Get (S).Kind = Sym_Type then
         return (V_Type, S, Type_Id (Symbols.Get (S).Ty), 0);
      end if;
      Nodes (Positive (N)).Sym := Natural (S);
      return (V_Symbol, S, No_Type, 0);
   end Resolve_Value_1;

   --  바인딩이나 서브루틴을 가리켜야 하는 이름 식의 심볼
   function Resolve_Name (N : Node_Id) return Symbol_Id is
      V : constant Value_Target := Resolve_Value (N);
   begin
      if V.Kind = V_Symbol then
         return V.Sym;
      elsif V.Kind /= V_None then
         Error (N, "expected a subroutine or a binding, found a type");
      end if;
      return No_Symbol;
   end Resolve_Name;

   function Field_Of (T : Type_Id; Index : Positive) return Field_Info;

   --  필드 식의 receiver 타입 (참조 투명성 뒤)
   function Receiver_Base (N : Node_Id) return Type_Id is
     (if Kind (Type_Of (Get (N).A)) = Ty_Ref
      then Get (Type_Of (Get (N).A)).Target else Type_Of (Get (N).A));

   --  field mutability를 가진 필드를 가리키는 필드 식 (§4.6.1)
   function Names_Mut_Field (N : Node_Id) return Boolean is
     (Kind (N) = N_Field and then Get (N).Sym /= 0
      and then Kind (Receiver_Base (N)) in Ty_Composite | Ty_Anon
      and then Field_Of (Receiver_Base (N), Get (N).Sym).Mut);

   --  저장을 허락하는가 (§6.3.2, §8.1): 다중 대입 바인딩, mut을 가진
   --  참조를 거친 역참조, 다중 대입 필드(airside 안의 field mutability),
   --  또는 그런 객체 안을 참조 없이 고르는 필드 식
   function Storable (N : Node_Id) return Boolean is
      R : constant Node := Get (N);
   begin
      case R.Kind is
         when N_Name =>
            return R.Sym /= 0
              and then Symbols.Get (Symbol_Id (R.Sym)).Kind
                       in Sym_Local | Sym_Param | Sym_Static
              and then Symbols.Get (Symbol_Id (R.Sym)).Mutable;
         when N_Unary =>
            return R.Op = P_Star and then Kind (Type_Of (R.A)) = Ty_Ref
              and then Get (Type_Of (R.A)).Mods.Mut;
         when N_Field =>
            if Airside_Depth > 0 and then Names_Mut_Field (N) then
               return True;
            elsif Kind (Type_Of (R.A)) = Ty_Ref then
               return Get (Type_Of (R.A)).Mods.Mut;
            end if;
            return Storable (R.A);
         when others =>
            return False;
      end case;
   end Storable;

   --  airside였다면 저장할 수 있었는가: 참조를 거치지 않는 필드 선택
   --  경로에 field mutability를 가진 필드가 있다
   function Through_Mut_Field (N : Node_Id) return Boolean is
     (Kind (N) = N_Field
      and then (Names_Mut_Field (N)
                or else (Kind (Type_Of (Get (N).A)) /= Ty_Ref
                         and then Through_Mut_Field (Get (N).A))));

   --  구조체·익명 구조체의 receiver 타입에서 필드 정보 (Index는 1부터)
   function Field_Of (T : Type_Id; Index : Positive) return Field_Info is
   begin
      if Kind (T) = Ty_Anon then
         return F : Field_Info do
            F.Ty := Get (T).Params (Index);
            F.Pub := True;
         end return;
      end if;
      return Field (T, Index);
   end Field_Of;

   --  저장할 수 있는 객체 식인가 (§6.8)
   procedure Check_Place (N : Node_Id) is
      R : constant Node := Get (N);
   begin
      case R.Kind is
         when N_Name =>
            if R.Sym /= 0 then
               declare
                  S : constant Symbol := Symbols.Get (Symbol_Id (R.Sym));
               begin
                  if S.Kind = Sym_Static and then not S.Mutable then
                     --  §4.5: 어느 지점에서도 저장할 수 없다
                     Error (N, "'" & Idents.Image (S.Name)
                            & "' is a single-assignment static binding");
                  elsif S.Kind = Sym_Static then
                     null;
                  elsif S.Kind not in Sym_Local | Sym_Param then
                     Error (N, "'" & Idents.Image (S.Name)
                            & "' is not an object");
                  elsif Filter_Syms.Contains (Node_Id (R.Sym)) then
                     Error (N, "a filter clause shall not store through '"
                            & Idents.Image (S.Name) & "'");
                  elsif not S.Mutable and then not S.Deferred then
                     --  지연 초기화한 바인딩은 흐름 분석이 경로마다 한
                     --  번인지 본다
                     Error (N, "'" & Idents.Image (S.Name)
                            & "' is a single-assignment binding");
                  end if;
               end;
            end if;
         when N_Field =>
            if Kind (Type_Of (R.A)) in Ty_Array then
               Error (N, "a projection is a value");
            elsif Kind (Type_Of (R.A)) = Ty_Slice then
               --  비관리 slice 참조의 필드만 다중 대입이다 (§8.2.5)
               if Get (Type_Of (R.A)).Ref_Tribe /= Unmanaged then
                  Error (N, "a store through a field of a managed wide"
                         & " reference shall not appear");
               else
                  Check_Place (R.A);
               end if;
            elsif R.Sym /= 0 and then not Storable (N) then
               if Through_Mut_Field (N) then
                  --  airside에서만 다중 대입 필드다 (§4.6.1, §6.3.2)
                  Require_Airside (N, "a store through field mutability");
               else
                  Error (N, "a store to this field is not permitted");
               end if;
            end if;
         when N_Unary =>
            if R.Op = P_Star then
               declare
                  RT : constant Type_Id := Type_Of (R.A);
               begin
                  if Kind (RT) = Ty_Ref and then not Get (RT).Mods.Mut then
                     Error (N, "a store through " & Quote (RT)
                            & " is not permitted");
                  end if;
               end;
            else
               Error (N, "expected an object expression");
            end if;
         when others =>
            Error (N, "expected an object expression");
      end case;
   end Check_Place;

   function Check_Call (N : Node_Id) return Type_Id;

   --  제네릭 서브루틴 호출 (§4.10, §5.12): 인자를 적었으면 그것으로,
   --  아니면 인자의 타입에서 타입 매개변수를 정한다
   function Check_Generic_Call (N : Node_Id; S : Symbol_Id; Fn : Type_Rec)
                                return Type_Id
   is
      R      : constant Node := Get (N);
      Ps     : constant Type_Vectors.Vector := Fn.Generics;
      Args   : Type_Vectors.Vector;
      Params : constant Natural := Natural (Fn.Params.Length);
      Path   : constant Node_Id :=
        (if Kind (R.A) = N_Name then Get (R.A).A else No_Node);
      Last   : constant Node :=
        (if Path = No_Node then (others => <>)
         else Get (Item (Get (Path).List, Get (Path).List.Count)));
      --  e.m[T…](…): 메서드 자신의 매개변수만 준다, 앞의 impl 매개변수는
      --  receiver에서 추론한다 (§4.10)
      Given  : constant List_Id :=
        (if Pointer_Args.Contains (N) then Pointer_Args (N)
         elsif Path = No_Node and then Kind (R.A) = N_Name
         then Get (R.A).List else Last.List);
      Pointer : constant Boolean := S = No_Symbol;
      function Callee return String is
        (if Pointer then "this subroutine"
         else "'" & Idents.Image (Symbols.Get (S).Name) & "'");
   begin
      if R.List.Count /= Params then
         Error (N, Callee & " takes"
                & Params'Image & " argument"
                & (if Params = 1 then "" else "s") & ", given"
                & R.List.Count'Image);
         return Error_Type;
      end if;
      if (Path = No_Node or else Pointer) and then Given.Count > 0 then
         if Given.Count > Natural (Ps.Length) then
            Error (N, Callee & " takes"
                   & Ps.Length'Image & " generic arguments, given"
                   & Given.Count'Image);
            return Error_Type;
         end if;
         Args.Append
           (No_Type, Ps.Length - Ada.Containers.Count_Type (Given.Count));
         for I in 1 .. Given.Count loop
            Args.Append (Resolve_Arg (Item (Given, I), Ps,
                                      Natural (Ps.Length) - Given.Count + I));
         end loop;
         for I in 1 .. Params loop
            if Is_Open (Fn.Params (I))
              and then not Undetermined (Item (R.List, I))
            then
               Unify (Fn.Params (I), Check_Expr (Item (R.List, I), No_Type),
                      Ps, Args);
            end if;
         end loop;
         for I in 1 .. Natural (Ps.Length) loop
            if Args (I) = No_Type then
               Error (N, "the generic argument for '"
                      & Idents.Image (Get (Ps (I)).Param_Name)
                      & "' cannot be inferred here");
               return Error_Type;
            end if;
         end loop;
      elsif Last.List.Count > 0 then
         for I in 1 .. Last.List.Count loop
            Args.Append (Resolve_Arg (Item (Last.List, I), Ps, I));
         end loop;
         if Args.Length /= Ps.Length then
            Error (N, Callee & " takes"
                   & Ps.Length'Image & " generic arguments, given"
                   & Args.Length'Image);
            return Error_Type;
         end if;
      else
         Args.Append (No_Type, Ps.Length);
         if Path /= No_Node and then Path_Selves.Contains (R.A)
           and then Impl_Targets.Contains (Natural (S))
         then
            Unify (Impl_Targets (Natural (S)), Path_Selves (R.A), Ps, Args);
         end if;
         if Path /= No_Node and then Path_Selves.Contains (R.A)
           and then Is_Protocol_Method (S) and then not Ps.Is_Empty
         then
            --  (T impl P)::item: selftype은 T (§9.2.1)
            Args.Replace_Element (1, Path_Selves (R.A));
         end if;
         --  Type[args]::item: 타입의 인자에서 impl의 매개변수를 정한다
         if Path /= No_Node and then Get (Path).List.Count >= 2
           and then Impl_Targets.Contains (Natural (S))
           and then Get (Item (Get (Path).List, 1)).List.Count > 0
         then
            declare
               First : constant Node := Get (Item (Get (Path).List, 1));
               TA    : Type_Vectors.Vector;
               Tgt   : constant Type_Id := Impl_Targets (Natural (S));
            begin
               for I in 1 .. First.List.Count loop
                  TA.Append (Resolve_Arg (Item (First.List, I),
                                          Info (Template_Of (Tgt)).Generics,
                                          I));
               end loop;
               Unify (Tgt, Make_Instance (N, Template_Of (Tgt), TA), Ps,
                      Args);
            end;
         end if;
         --  합성으로 타입이 정해지는 인자부터
         for I in 1 .. Params loop
            if Is_Open (Fn.Params (I))
              and then not Undetermined (Item (R.List, I))
            then
               Unify (Fn.Params (I), Check_Expr (Item (R.List, I), No_Type),
                      Ps, Args);
            end if;
         end loop;
         --  남은 리터럴 인자는 기본 타입
         for I in 1 .. Params loop
            if Is_Open (Fn.Params (I)) and then Undetermined (Item (R.List, I))
              and then Kind (Fn.Params (I)) = Ty_Param
            then
               Unify (Fn.Params (I), Saddr, Ps, Args);
            end if;
         end loop;
         for I in 1 .. Natural (Ps.Length) loop
            if Args (I) = No_Type then
               Error (N, "the generic argument for '"
                      & Idents.Image (Get (Ps (I)).Param_Name)
                      & "' cannot be inferred here");
               return Error_Type;
            end if;
         end loop;
      end if;
      for I in 1 .. Natural (Ps.Length) loop
         if Kind (Args (I)) = Ty_Error then
            return Error_Type;
         elsif not Satisfies (Args (I), Ps (I), Ps, Args) then
            Error (N, Quote (Args (I)) & " does not satisfy the bound of '"
                   & Idents.Image (Get (Ps (I)).Param_Name) & "'");
            return Error_Type;
         end if;
      end loop;
      --  subject bound: 인자를 대입한 implantation이 여기서 witnessed여야
      --  한다 (§9.4.2)
      if S /= No_Symbol
        and then Fn_Subjects.Contains (Node_Id (Symbols.Get (S).Decl))
      then
         for X of Fn_Subjects (Node_Id (Symbols.Get (S).Decl)) loop
            declare
               T  : constant Type_Id := Substitute (X.T, Ps, Args);
               PA : Type_Vectors.Vector := Protocols (X.P).Args;
               P  : Natural := X.P;
            begin
               if not PA.Is_Empty and then Protocols (X.P).Origin /= X.P then
                  for E of PA loop
                     E := Substitute (E, Ps, Args);
                  end loop;
                  declare
                     O : constant Natural := Protocols.Element (X.P).Origin;
                  begin
                     P := Instantiate_Protocol (O, PA);
                  end;
               end if;
               if not Witnessed (T, P) then
                  Error (N, "no implantation of '"
                         & Idents.Image (Symbols.Get (Symbol_Id (P)).Name)
                         & "' for " & Quote (T) & " is witnessed here");
                  return Error_Type;
               end if;
            end;
         end loop;
      end if;
      Call_Instances.Include (N, Args);
      for I in 1 .. Params loop
         Check_Against (Item (R.List, I),
                        Substitute (Fn.Params (I), Ps, Args));
      end loop;
      if Fn.Airside then
         Require_Airside (N, "invoking an airside subroutine");
      end if;
      return Substitute (Fn.Ret, Ps, Args);
   end Check_Generic_Call;

   --  §9.2.1: 2단계, protocol을 찾는다. 타입 매개변수면 그 bound의
   --  protocol을, 아니면 그 타입에 witnessed된 implantation의 protocol을.
   --  protocol 항목의 제네릭 가운데 selftype이 아닌 것 (§9.2.1)
   function Own_Of (FT : Type_Rec) return Type_Vectors.Vector is
      R : Type_Vectors.Vector := FT.Generics;
   begin
      if not R.Is_Empty then
         R.Delete_First;
      end if;
      return R;
   end Own_Of;

   function Protocol_Method (Base : Type_Id; Name : Idents.Ident;
                             At_N : Node_Id) return Symbol_Id
   is
      Key   : constant Long_Long_Integer := Item_Key (0, Name);
      Found : Type_Vectors.Vector;   --  메서드가 있는 protocol들

      procedure Search (P : Natural) is
      begin
         if not Protocols.Contains (P) then
            return;
         elsif Protocols (P).Methods.Contains (Key) then
            if not Found.Contains (Type_Id (P)) then
               Found.Append (Type_Id (P));
            end if;
            return;
         end if;
         for Q of Protocols (P).Supers loop
            Search (Natural (Q));
         end loop;
      end Search;
   begin
      if Kind (Base) = Ty_Param then
         for Q of Get (Base).Protocols loop
            Search (Natural (Q));
         end loop;
      elsif Kind (Base) = Ty_Dyn then
         Search (Get (Base).Index);
      else
         declare
            Cands : Type_Vectors.Vector := Blanket_Protocols (Base);
         begin
            for C in Proto_Impls.Iterate loop
               if Impl_Maps.Key (C) / 2 ** 32 = Long_Long_Integer (Base) then
                  Cands.Append (Type_Id (Impl_Maps.Key (C) mod 2 ** 32));
               end if;
            end loop;
            for Q of Cands loop
               if Protocols (Natural (Q)).Methods.Contains (Key)
                 and then not Found.Contains (Q)
               then
                  Found.Append (Q);
               end if;
            end loop;
            --  subject bound가 witnessed로 하는 것 (§9.4.2)
            for X of Current_Subjects loop
               if X.T = Base then
                  Search (X.P);
               end if;
            end loop;
         end;
      end if;
      if Found.Is_Empty then
         Error (At_N, Quote (Base) & " has no method '"
                & Idents.Image (Name) & "'");
         return No_Symbol;
      elsif Natural (Found.Length) > 1 then
         Error (At_N, "the method '" & Idents.Image (Name) & "' of "
                & Quote (Base) & " is ambiguous");
         return No_Symbol;
      end if;
      declare
         First : constant Type_Id := Found.First_Element;
         S     : constant Symbol_Id :=
           Protocols (Natural (First)).Methods (Key);
         FT    : constant Type_Rec := Get (Type_Id (Symbols.Get (S).Ty));
      begin
         if Kind (Base) = Ty_Dyn
           and then (FT.Params.Is_Empty
                     or else Kind (FT.Params (1)) /= Ty_Ref
                     or else (for some I in 2 .. Natural (FT.Params.Length) =>
                                Is_Open_Except (FT.Params (I), Own_Of (FT)))
                     or else Is_Open_Except (FT.Ret, Own_Of (FT)))
         then
            --  §9.2.1: selftype을 self의 referent 말고도 쓰는 메서드
            Error (At_N, "'" & Idents.Image (Name) & "' cannot be invoked"
                   & " through " & Quote (Base));
            return No_Symbol;
         end if;
         return S;
      end;
   end Protocol_Method;

   --  (e impl P)의 P가 선언한 메서드 (§6.3.3)
   function Qualified_Method (Q : Node_Id; Name : Idents.Ident;
                              Report : Boolean := True) return Symbol_Id
   is
      P    : constant Symbol_Id := Protocol_Path (Get (Q).B);
      Key  : constant Long_Long_Integer := Item_Key (0, Name);
   begin
      if P = No_Symbol or else not Protocols.Contains (Natural (P)) then
         if Report then
            if not Path_Reported then
               Error (Q, "the path after 'impl' shall denote a protocol");
            end if;
         end if;
         return No_Symbol;
      elsif not Protocols (Natural (P)).Methods.Contains (Key) then
         if Report then
            Error (Q, "'" & Idents.Image (Symbols.Get (P).Name)
                   & "' declares no method '" & Idents.Image (Name) & "'");
         end if;
         return No_Symbol;
      end if;
      return Protocols (Natural (P)).Methods (Key);
   end Qualified_Method;

   --  메서드 호출 e.m(args) (§6.3.3): 메서드의 서브루틴을 부르는 호출로
   --  바꾸고, 받는 쪽은 자동 참조로 맞춘다 (§6.3.6)
   function Check_Method_Call (N : Node_Id) return Type_Id is
      R     : constant Node := Get (N);
      F     : constant Node := Get (R.A);
      --  (e impl P).m(args): P가 선언한 m만 본다 (§9.2.1)
      Qual  : constant Boolean := Kind (F.A) = N_Qualified;
      Recv  : constant Node_Id := (if Qual then Get (F.A).A else F.A);
      RT    : constant Type_Id := Check_Expr (Recv, No_Type);
      Base  : constant Type_Id :=
        (if Kind (RT) = Ty_Ref then Get (RT).Target else RT);
      Blanket_S : Symbol_Id := No_Symbol;
      Amb       : Boolean := False;
      Bracket   : Boolean := False;

      function Is_Bracketed (M : Symbol_Id) return Boolean is
        (Get (Node_Id (Symbols.Get (M).Decl)).List.Count > 0
         and then Get (Item (Get (Node_Id (Symbols.Get (M).Decl)).List, 1))
                    .Flags (F_Bracketed));

      --  T 위의 inherent impl이 주는 메서드: bracketed self인 것만 또는
      --  그렇지 않은 것만 (§9.2.1). 둘이 주면 Amb.
      function Find (T : Type_Id; Brk : Boolean) return Symbol_Id is
         K  : constant Long_Long_Integer :=
           (if Impl_Items.Contains (Item_Key (T, F.Name))
            then Item_Key (T, F.Name)
            else Item_Key (Template_Of (T), F.Name));
         A  : Boolean;
         B  : Symbol_Id := Blanket_Item (T, F.Name, A);
         X  : Symbol_Id :=
           (if Impl_Items.Contains (K) then Impl_Items (K) else No_Symbol);
      begin
         if B /= No_Symbol and then Is_Bracketed (B) /= Brk then
            B := No_Symbol;
            A := False;
         end if;
         if X /= No_Symbol and then Is_Bracketed (X) /= Brk then
            X := No_Symbol;
         end if;
         if A or else (B /= No_Symbol and then X /= No_Symbol) then
            Amb := True;
         end if;
         return (if X /= No_Symbol then X else B);
      end Find;
   begin
      --  실패하면 피호출 식은 오류 타입으로 남긴다
      Set_Type (R.A, Error_Type);
      if Kind (RT) = Ty_Error then
         return Error_Type;
      end if;
      if not Qual then
         if Kind (RT) = Ty_Slice then
            --  slice 참조의 referent: 원소 타입의 bracketed 메서드
            Blanket_S := Find (Get (RT).Target, True);
            Bracket := True;
         else
            Blanket_S := Find (Base, False);
            if Blanket_S = No_Symbol and then not Amb
              and then Kind (Base) = Ty_Array
            then
               Blanket_S := Find (Get (Base).Target, True);
               Bracket := Blanket_S /= No_Symbol;
            end if;
         end if;
         if Amb then
            Error (R.A, "the invocation of '" & Idents.Image (F.Name)
                   & "' is ambiguous: two inherent impl blocks on "
                   & Quote (Base) & " provide it");
            return Error_Type;
         end if;
      end if;
      declare
         S      : constant Symbol_Id :=
           (if Qual then Qualified_Method (F.A, F.Name)
            elsif Blanket_S /= No_Symbol then Blanket_S
            else Protocol_Method (Base, F.Name, R.A));
      begin
         if S = No_Symbol then
            return Error_Type;
         elsif Is_Bracketed (S) and then not Bracket then
            Unimplemented (R.A, "bracketed self parameters reached through"
                           & " a protocol (§9.2.1)");
            return Error_Type;
         end if;
      end;
      declare
         S      : constant Symbol_Id :=
           (if Qual then Qualified_Method (F.A, F.Name, Report => False)
            elsif Blanket_S /= No_Symbol then Blanket_S
            else Protocol_Method (Base, F.Name, R.A));
         Decl   : constant Node := Get (Node_Id (Symbols.Get (S).Decl));
         FT     : constant Type_Id := Type_Id (Symbols.Get (S).Ty);
         Callee : Node := F;
         Args   : Id_Vectors.Vector;
      begin
         if Decl.List.Count = 0
           or else not Get (Item (Decl.List, 1)).Flags (F_Self)
         then
            Error (R.A, "'" & Idents.Image (F.Name) & "' is not a method"
                   & " (it has no self parameter)");
            return Error_Type;
         end if;
         declare
            Self_T : constant Type_Id := Get (FT).Params (1);
            Target : Node_Id := Recv;
         begin
            if Kind (RT) = Ty_Slice then
               --  slice 참조는 그대로 self로 (Check_Call이 맞춘다)
               null;
            elsif Kind (RT) = Ty_Ref then
               --  참조 투명성: 받는 쪽은 참조가 가리키는 객체
               declare
                  D : Node := Get (Recv);
               begin
                  D.Kind := N_Unary;
                  D.Op := P_Star;
                  D.A := Recv;
                  D.B := No_Node;
                  D.C := No_Node;
                  D.List := (others => <>);
                  D.Sym := 0;
                  D.Flags := No_Flags;
                  Target := Add (D);
               end;
            end if;
            if Kind (Self_T) in Ty_Ref | Ty_Slice
              and then Kind (RT) /= Ty_Slice
            then
               --  자동 참조: self 매개변수의 tribe와 수식자로 (§6.3.6)
               declare
                  A : Node := Get (Recv);
               begin
                  A.Kind := N_Unary;
                  A.Op := (case Get (Self_T).Ref_Tribe is
                             when Shared    => P_Amp,
                             when Exclusive => P_Dollar,
                             when Unmanaged => P_Percent);
                  A.A := Target;
                  A.B := No_Node;
                  A.C := No_Node;
                  A.List := (others => <>);
                  A.Sym := 0;
                  A.Flags := No_Flags;
                  A.Flags (F_Mut) := Get (Self_T).Mods.Mut;
                  A.Flags (F_Volatile) := Get (Self_T).Mods.Volatile;
                  A.Flags (F_Atomic) := Get (Self_T).Mods.Atomic;
                  Target := Add (A);
               end;
            end if;
            Args.Append (Target);
         end;
         for I in 1 .. R.List.Count loop
            Args.Append (Item (R.List, I));
         end loop;
         --  피호출 식은 메서드를 가리키는 이름이 된다
         Callee.Kind := N_Name;
         Callee.A := No_Node;
         Callee.Sym := Natural (S);
         Callee.Ty := Natural (FT);
         declare
            Callee_Id : constant Node_Id := Add (Callee);
            Arg_List  : constant List_Id := Make_List (Args);
         begin
            Nodes (Positive (N)).A := Callee_Id;
            Nodes (Positive (N)).List := Arg_List;
         end;
      end;
      return Check_Call (N);
   end Check_Method_Call;

   function Check_Call (N : Node_Id) return Type_Id is
      R      : constant Node := Get (N);
      S      : Symbol_Id := No_Symbol;
      Fn     : Type_Rec;
      Params : Natural;
   begin
      if Kind (R.A) = N_Field and then Get (R.A).Name /= Idents.No_Ident
        and then not Get (R.A).Flags (F_Paren)
      then
         return Check_Method_Call (N);
      elsif Kind (R.A) = N_Name and then Get (R.A).A = No_Node
        and then Get (R.A).Sym /= 0
      then
         --  메서드 호출을 바꾼 것: 피호출이 이미 정해졌다
         S := Symbol_Id (Get (R.A).Sym);
         goto Resolved;
      end if;
      if Kind (R.A) = N_Name and then Get (R.A).A /= No_Node
        and then Get (Get (R.A).A).List.Count = 1
        and then Get (Item (Get (Get (R.A).A).List, 1)).List.Count > 0
        and then Names.Lookup (Get (Item (Get (Get (R.A).A).List, 1)).Name)
                   /= No_Symbol
        and then Symbols.Get (Names.Lookup
                   (Get (Item (Get (Get (R.A).A).List, 1)).Name)).Kind
                 in Sym_Local | Sym_Param | Sym_Static
      then
         --  제네릭 서브루틴 포인터에 적은 인자는 따로 두고 이름만 본다
         --  (§5.10)
         declare
            Last : constant Node_Id := Item (Get (Get (R.A).A).List, 1);
         begin
            Pointer_Args.Include (N, Get (Last).List);
            Nodes (Positive (Last)).List := (others => <>);
         end;
      end if;
      if Kind (R.A) = N_Name then
         S := Resolve_Name (R.A);
         if S = No_Symbol then
            return Error_Type;
         end if;
      end if;
      <<Resolved>>
      if S = No_Symbol or else Symbols.Get (S).Kind /= Sym_Fn then
         --  서브루틴 포인터를 거친 호출 (§6.3.1). 제네릭 포인터에 적은
         --  인자는 따로 두고 이름만 검사한다 (§5.10)
         declare
            CT : constant Type_Id := Check_Expr (R.A, No_Type);
         begin
            if Kind (CT) = Ty_Error then
               return Error_Type;
            elsif Kind (CT) /= Ty_Fn then
               Error (R.A, "the leading expression of an invocation shall"
                      & " be a subroutine, not " & Quote (CT));
               return Error_Type;
            end if;
            Fn := Get (CT);
            S := No_Symbol;
         end;
      else
         Fn := Get (Type_Id (Symbols.Get (S).Ty));
         Set_Type (R.A, Type_Id (Symbols.Get (S).Ty));
      end if;
      Params := Natural (Fn.Params.Length);
      if not Fn.Generics.Is_Empty then
         return Check_Generic_Call (N, S, Fn);
      end if;

      if R.List.Count < Params
        or else (R.List.Count > Params and then not Fn.Variadic)
      then
         Error (N, (if S = No_Symbol then "this subroutine"
                    else "'" & Idents.Image (Symbols.Get (S).Name) & "'")
                & " takes"
                & Params'Image & " argument"
                & (if Params = 1 then "" else "s") & ", given"
                & R.List.Count'Image);
      end if;

      for I in 1 .. R.List.Count loop
         declare
            Arg : constant Node_Id := Item (R.List, I);
         begin
            if I <= Params then
               Check_Against (Arg, Fn.Params.Element (I));
            else
               --  가변 인자: variadic bound를 만족하는 타입 (§9.7.5)
               declare
                  T : constant Type_Id := Check_Expr (Arg, No_Type);
               begin
                  if Kind (T) not in Ty_Int | Ty_Ref | Ty_Error
                    and then not (Is_Float (T) and then Get (T).Cells = 8)
                  then
                     Unimplemented (Arg, "variadic arguments of type "
                                    & Quote (T) & " (§9.7.5)");
                  end if;
               end;
            end if;
         end;
      end loop;

      if Fn.Airside then
         Require_Airside (N, "invoking an airside subroutine");
      end if;
      if S /= No_Symbol and then Symbols.Get (S).Xlat then
         --  번역 기계의 서브루틴: 그 호출은 번역 시점에 평가한다 (§10.5)
         Xlat_Call (N, Fn.Ret);
      end if;
      return Fn.Ret;
   end Check_Call;

   --  객체 식인가: 바인딩, 필드, 역참조 (§6.1)
   function Is_Object_Expr (N : Node_Id) return Boolean is
      R : constant Node := Get (N);
   begin
      case R.Kind is
         when N_Name =>
            return R.Sym /= 0
              and then Symbols.Get (Symbol_Id (R.Sym)).Kind
                       in Sym_Local | Sym_Param | Sym_Static;
         when N_Field =>
            return R.Sym /= 0;
         when N_Unary =>
            return R.Op = P_Star;
         when others =>
            return False;
      end case;
   end Is_Object_Expr;

   --  객체 식이 객체에 닿을 때 거치는 가장 가까운 참조의 타입
   function Nearest_Ref (N : Node_Id) return Type_Id is
      R : constant Node := Get (N);
   begin
      case R.Kind is
         when N_Unary =>
            return (if R.Op = P_Star then Type_Of (R.A) else No_Type);
         when N_Field =>
            if Kind (Type_Of (R.A)) = Ty_Ref then
               return Type_Of (R.A);
            end if;
            return Nearest_Ref (R.A);
         when others =>
            return No_Type;
      end case;
   end Nearest_Ref;

   --  참조 만들기 (§6.4.4)와 재참조 (§8.2.3)
   function Check_Reference (N : Node_Id) return Type_Id is
      R      : constant Node := Get (N);
      T      : constant Tribe := Ref_Tribe (R.Op);
      M      : Modifiers := Mods_Of (R);
      Stores : constant Boolean := M.Mut;
   begin
      if not Valid_Mods (N, T, M) then
         return Error_Type;
      end if;

      if Kind (R.A) = N_Unary and then Get (R.A).Op = P_Star then
         declare
            Src : constant Type_Id := Check_Expr (Get (R.A).A, No_Type);
         begin
            if Kind (Src) = Ty_Error then
               return Src;
            elsif Kind (Src) /= Ty_Ref then
               Error (R.A, "operand of '*' shall be a thin reference");
               return Error_Type;
            end if;
            Set_Type (R.A, Get (Src).Target);
            declare
               Target : constant Type_Id := Ref (Get (Src).Target, T, M);
            begin
               case Ref_Conversion (Src, Target) is
                  when Forbidden =>
                     Error (N, Quote (Src) & " cannot become "
                            & Quote (Target));
                     return Error_Type;
                  when Needs_Airside =>
                     Require_Airside (N, "this re-reference");
                  when Same | Landside =>
                     null;
               end case;
               if T = Shared then
                  Check_Shared_Referent (N, Get (Src).Target);
               end if;
               return Target;
            end;
         end;
      end if;

      --  피연산자와 참조를 거치지 않는 receiver 열은 접근하지 않는다
      declare
         X : Node_Id := R.A;
      begin
         while Kind (X) in N_Field | N_Unary loop
            exit when Kind (X) = N_Unary and then Get (X).Op /= P_Star;
            No_Access.Append (X);
            exit when Kind (X) = N_Unary;
            X := Get (X).A;
         end loop;
      end;
      declare
         Operand : constant Type_Id := Check_Expr (R.A, No_Type);
      begin
         if Kind (Operand) = Ty_Error then
            return Operand;
         elsif Kind (Operand) in Ty_Void | Ty_Never then
            Error (N, "no reference to a value of type " & Quote (Operand));
            return Error_Type;
         end if;
         if Is_Object_Expr (R.A) then
            declare
               Near : constant Type_Id := Nearest_Ref (R.A);
            begin
               if T /= Unmanaged and then Near /= No_Type
                 and then Get (Near).Ref_Tribe = Unmanaged
               then
                  Require_Airside (N, "a managed reference to an object"
                                   & " reached through an unmanaged"
                                   & " reference");
               end if;
               if T = Exclusive and then Near /= No_Type
                 and then Get (Near).Ref_Tribe = Shared
               then
                  --  §6.4.4: shared 참조를 거쳐 exclusive를 만들 수 없다
                  Error (N, "an exclusive reference to an object reached"
                         & " through " & Quote (Near));
               end if;
               declare
                  X : Node_Id := R.A;
               begin
                  while Kind (X) = N_Field
                    and then Kind (Type_Of (Get (X).A)) /= Ty_Ref
                  loop
                     X := Get (X).A;
                  end loop;
                  if Stores and then Kind (X) = N_Name
                    and then Filter_Syms.Contains (Node_Id (Get (X).Sym))
                  then
                     Error (N, "a filter clause shall not create a"
                            & " store-permitting reference through a name"
                            & " its pattern binds");
                  end if;
               end;
               if Stores and then not Storable (R.A) then
                  if Through_Mut_Field (R.A) then
                     Require_Airside (N, "a store-permitting reference"
                                      & " through field mutability");
                  else
                     Error (N, "a store-permitting reference needs a"
                            & " storable object");
                  end if;
               end if;
               if Near /= No_Type and then Get (Near).Mods.Volatile then
                  M.Volatile := True;
               end if;
            end;
         elsif Stores and then T /= Unmanaged then
            --  값 식은 임시 객체를 가리킨다: 저장 가능한 객체가 아니다
            Error (N, "a store-permitting managed reference needs a storable"
                   & " object");
         end if;
         if T = Shared then
            Check_Shared_Referent (N, Operand);
         end if;
         return Ref (Operand, T, M);
      end;
   end Check_Reference;

   function Check_Unary (N : Node_Id; Expected : Type_Id) return Type_Id is
      R : constant Node := Get (N);
   begin
      case R.Op is
         when P_Minus | P_Plus =>
            --  음수 리터럴: '-'와 리터럴이 함께 부정을 나타낸다 (§3.5.1)
            if R.Op = P_Minus and then Kind (R.A) = N_Int_Lit then
               declare
                  T : constant Type_Id := Literal_Type (R.A, Expected);
               begin
                  Set_Type (R.A, T);
                  if Is_Int (T) and then Fits (-Int_Value (R.A), T) then
                     declare
                        Folded : Node := Get (N);
                     begin
                        Folded.Kind := N_Int_Lit;
                        Folded.Text := "-" & Get (R.A).Text;
                        Folded.A := Get (R.A).A;
                        Nodes.Replace_Element (Positive (N), Folded);
                     end;
                     return T;
                  elsif Is_Int (T) and then not Fits (Int_Value (R.A), T)
                  then
                     Error (R.A, "value does not fit in " & Quote (T));
                     return Error_Type;
                  end if;
                  --  부정이 맞지 않으면 리터럴은 제 값을 나타내고 '-'는
                  --  보통의 단항 부정이다
                  return T;
               end;
            end if;
            declare
               T : constant Type_Id :=
                 Check_Expr (R.A, (if Numeric (Expected) then Expected
                                   else No_Type));
            begin
               if Kind (T) /= Ty_Error and then not Is_Int (T)
                 and then not Is_Float (T)
               then
                  Error (N, "operand of '" & Spelling (R.Op)
                         & "' shall satisfy 'numeric'");
                  return Error_Type;
               end if;
               return T;
            end;

         when P_Bang =>
            declare
               T : constant Type_Id :=
                 Check_Expr (R.A, (if Is_Int (Expected) then Expected
                                   else No_Type));
            begin
               if Kind (T) = Ty_Verdict then
                  --  극성 반전: verdict[T, F] → verdict[F, T] (§7.2.1)
                  return Verdict (Get (T).Fail, Get (T).Pass);
               elsif Is_Contract (T) then
                  if Info (T).Inv = No_Type then
                     Error (N, "contract '" & Image (T)
                            & "' declares no inv");
                     return Error_Type;
                  end if;
                  return Info (T).Inv;
               elsif Kind (T) /= Ty_Error and then not Is_Int (T) then
                  Error (N, "operand of '!' shall be an integer or a"
                         & " contract");
                  return Error_Type;
               end if;
               return T;
            end;

         when P_Star =>
            declare
               T : constant Type_Id := Check_Expr (R.A, No_Type);
            begin
               if Kind (T) = Ty_Error then
                  return T;
               elsif Kind (T) /= Ty_Ref then
                  Error (N, "operand of '*' shall be a thin reference");
                  return Error_Type;
               end if;
               if Get (T).Ref_Tribe = Unmanaged then
                  Require_Airside
                    (N, "dereferencing an unmanaged reference");
               elsif Get (T).Ref_Tribe = Shared and then Get (T).Mods.Mut
                 and then not Get (T).Mods.Atomic
                 and then not No_Access.Contains (N)
               then
                  --  §8.1: 공유 mut 참조를 거친 접근
                  Require_Airside (N, "an access through a shared mut"
                                   & " reference");
               end if;
               return Get (T).Target;
            end;

         when P_Amp | P_Dollar | P_Percent =>
            declare
               RT : constant Type_Id := Check_Reference (N);
            begin
               if Kind (RT) = Ty_Ref and then Get (RT).Mods.Atomic then
                  Check_Atomic_Referent (N, Get (RT).Target, False);
               end if;
               return RT;
            end;

         when others =>
            Error (N, "unknown unary operator");
            return Error_Type;
      end case;
   end Check_Unary;

   --  레지스터 하나에 담기지 않는 값 (정수·참조가 아닌 것)
   function Is_Aggregate_Value (T : Type_Id) return Boolean is
     (Kind (T) not in Ty_Int | Ty_Ref | Ty_Fn);

   --  정해지지 않은 리터럴 식의 기본 타입: 부동소수점 리터럴이 있으면
   --  fe8s23, 아니면 saddr (§3.5)
   function Has_Float_Literal (N : Node_Id) return Boolean is
   begin
      if N = No_Node then
         return False;
      end if;
      case Kind (N) is
         when N_Float_Lit =>
            return True;
         when N_Unary =>
            return Has_Float_Literal (Get (N).A);
         when N_Binary =>
            return Has_Float_Literal (Get (N).A)
              or else Has_Float_Literal (Get (N).B);
         when N_Name =>
            --  정해지지 않은 리터럴 바인딩: 그 초기식과 대입들
            declare
               L : constant Natural := Literal_Binding_Of (N);
            begin
               if L = 0 or else not Literal_Bindings.Contains (L) then
                  return False;
               end if;
               declare
                  B : constant Literal_Binding := Literal_Bindings (L);
               begin
                  return Has_Float_Literal (B.Init)
                    or else (for some A of B.Assigns =>
                               Has_Float_Literal (Get (A).B));
               end;
            end;
         when others =>
            return False;
      end case;
   end Has_Float_Literal;

   function Literal_Default (N : Node_Id) return Type_Id is
     (if Has_Float_Literal (N) then Default_Float
      elsif N /= No_Node and then Kind (N) = N_Int_Lit
        and then Get (N).Flags (F_Cellbits)
      then Uaddr else Saddr);

   function Is_Unmanaged_Ref (T : Type_Id) return Boolean is
     (Kind (T) in Ty_Ref | Ty_Slice and then Get (T).Ref_Tribe = Unmanaged
      and then not Is_Dyn_Ref (T));

   function Element_Of (T : Type_Id) return Type_Id is (Get (T).Target);

   function Check_Binary (N : Node_Id; Expected : Type_Id) return Type_Id is
      R : constant Node := Get (N);
      L, Rt : Type_Id;

      --  두 피연산자를 같은 타입으로 맞춘다. 앞쪽이 합성되지 않으면
      --  뒤쪽을 먼저 본다 (검사 순서일 뿐, 평가 순서는 아니다).
      procedure Operands (Hint : Type_Id) is
      begin
         if Undetermined (R.A) and then not Undetermined (R.B) then
            Rt := Check_Expr (R.B, No_Type);
            L := Check_Expr (R.A, Rt);
         else
            L := Check_Expr (R.A, (if Undetermined (R.A) then Hint
                                   else No_Type));
            Rt := Check_Expr (R.B, L);
         end if;
         if L /= Rt and then Kind (L) /= Ty_Error
           and then Kind (Rt) /= Ty_Error
         then
            Error (N, "operands of '" & Spelling (R.Op) & "' have types "
                   & Quote (L) & " and " & Quote (Rt));
            L := Error_Type;
         end if;
      end Operands;

   begin
      if R.Op in P_Plus | P_Minus and then not Undetermined (R.A) then
         L := Check_Expr (R.A, No_Type);
         if Is_Unmanaged_Ref (L) then
            --  비관리 참조 산술: 뒤쪽은 uaddr (§8.5)
            Check_Against (R.B, Uaddr);
            if KSA.Size (Element_Of (L)) = 0 then
               Diagnostics.Warn
                 (R.Pos, "the referent type of this arithmetic has size 0");
            end if;
            return L;
         end if;
         Rt := Check_Expr (R.B, L);
         if Kind (L) = Ty_Error or else Kind (Rt) = Ty_Error then
            return Error_Type;
         elsif L /= Rt then
            Error (N, "operands of '" & Spelling (R.Op) & "' have types "
                   & Quote (L) & " and " & Quote (Rt));
            return Error_Type;
         elsif not Numeric (L) then
            Error (N, "operands of '" & Spelling (R.Op)
                   & "' shall satisfy 'numeric' or, for the leading operand,"
                   & " be an unmanaged reference");
            return Error_Type;
         end if;
         return L;
      end if;
      case R.Op is
         when P_Plus | P_Minus | P_Star | P_Slash | P_Percent
            | P_Amp | P_Pipe | P_Caret | P_Shl | P_Shr
            | P_Plus_Pipe | P_Minus_Pipe | P_Star_Pipe | P_Slash_Pipe =>
            Operands (if Numeric (Expected) then Expected
                      elsif Undetermined (N) then Literal_Default (N)
                      else No_Type);
            if (Is_Float (L) or else Numeric (L))
              and then R.Op in P_Plus | P_Minus | P_Star | P_Slash
                             | P_Percent
            then
               return L;
            elsif Kind (L) /= Ty_Error and then not Int_Like (L) then
               Error (N, "operands of '" & Spelling (R.Op)
                      & "' shall be integers");
               return Error_Type;
            end if;
            return L;

         when P_Plus_At | P_Star_At =>
            --  결과는 .{T, T}: 낮은 쪽, 높은 쪽 (§6.5.3)
            Operands (No_Type);
            if Kind (L) = Ty_Error then
               return Error_Type;
            elsif not Int_Like (L) then
               Error (N, "operands of '" & Spelling (R.Op)
                      & "' shall be integers");
               return Error_Type;
            end if;
            declare
               Two : Type_Vectors.Vector;
            begin
               Two.Append (L);
               Two.Append (L);
               return Anon (Two);
            end;

         when P_Eq_Eq | P_Ne | P_Lt | P_Gt | P_Le | P_Ge =>
            Operands (if Undetermined (R.A) and then Undetermined (R.B)
                      then Literal_Default (N) else No_Type);
            if Kind (L) /= Ty_Error and then not Numeric (L) then
               Error (N, "the operands of '" & Spelling (R.Op) & "' shall"
                      & " satisfy 'numeric', and " & Quote (L) & " does not");
               return Error_Type;
            end if;
            return Bool;

         when K_And | K_Or | K_Xor =>
            L := Check_Expr (R.A, No_Type);
            Rt := Check_Expr (R.B, No_Type);
            if (Kind (L) /= Ty_Error and then not Is_Contract (L))
              or else (Kind (Rt) /= Ty_Error and then not Is_Contract (Rt))
            then
               Error (N, "operands of '" & Spelling (R.Op)
                      & "' shall be of a contract type");
            end if;
            return Bool;

         when others =>
            Error (N, "unknown binary operator");
            return Error_Type;
      end case;
   end Check_Binary;

   ---------------------------------------------------------------------
   --  초기식도 타입 표기도 없는 let의 타입 (§5.12)
   --
   --  바인딩의 타입은 그 바인딩을 앞 피연산자로 하는 단순 대입들의 뒤
   --  피연산자들(그런 바인딩을 언급하는 것은 빼고)의 공통 타입이다.
   --  선언 뒤의 스코프를 훑어 그런 피연산자를 센다. 모두 합성으로
   --  타입이 정해지지 않는 리터럴이면 기본 타입 saddr, 하나도 없으면
   --  void다. 합성되는 피연산자가 있으면 바인딩은 보류 상태(타입 0)로
   --  두고, 검사 순서에서 처음 만나는 그것의 타입으로 정한다. 그 전의
   --  리터럴 피연산자는 그때 검사한다. 보류 중인 바인딩을 쓰는 것은
   --  이 구현이 아직 다루지 못한다.

   type Pending_Assign is record
      Sym     : Symbol_Id;
      Assign  : Node_Id;
      Checked : Boolean;  --  뒤 피연산자를 이미 검사했다(발산식)
      --  뒤 피연산자가 다른 group의 보류 중인 바인딩을 가리켜 그 타입을
      --  기다린다 (§5.12)
      Waiting : Boolean := False;
   end record;
   package Pending_Vectors is new Ada.Containers.Vectors
     (Positive, Pending_Assign);

   Pending : Pending_Vectors.Vector;

   --  본문을 미리 훑어 얻는 것: 그런 바인딩(타입 표기도 초기식도 없는
   --  let)으로의 단순 대입과, 그 뒤 피연산자가 가리키는 그런 바인딩.
   --  바인딩은 let 노드로 나타낸다.
   type Assign_Info is record
      Assign   : Node_Id;
      Target   : Node_Id;
      Excluded : Boolean := False;  --  Target에 draws on하는 바인딩을 가리킨다
   end record;
   package Assign_Vectors is new Ada.Containers.Vectors
     (Positive, Assign_Info);

   type Edge is record
      From, To : Node_Id;  --  From의 대입 Via가 To를 가리킨다
      Via      : Node_Id;
   end record;
   package Edge_Vectors is new Ada.Containers.Vectors (Positive, Edge);

   Assigns : Assign_Vectors.Vector;
   Edges   : Edge_Vectors.Vector;
   Untyped : Id_Vectors.Vector;  --  그런 바인딩의 let 전부

   --  group의 대표(가장 작은 let 노드)와 group이 얻은 타입
   package Node_Maps is new Ada.Containers.Ordered_Maps (Node_Id, Node_Id);
   package Group_Type_Maps is new Ada.Containers.Ordered_Maps
     (Node_Id, Type_Id);
   Group_Of    : Node_Maps.Map;
   Group_Types : Group_Type_Maps.Map;

   --  경로 하나짜리 이름 식의 이름, 아니면 No_Ident
   function Simple_Name (N : Node_Id) return Idents.Ident is
   begin
      if Kind (N) /= N_Name or else Get (N).A = No_Node
        or else Get (Get (N).A).List.Count /= 1
        or else Get (Item (Get (Get (N).A).List, 1)).List.Count /= 0
      then
         return Idents.No_Ident;
      end if;
      return Get (Item (Get (Get (N).A).List, 1)).Name;
   end Simple_Name;

   --  타입 노드에 ?가 들어 있는가 (부분 주석, §5.12)
   function Has_Infer (T : Node_Id) return Boolean is
   begin
      if T = No_Node then
         return False;
      end if;
      declare
         R : constant Node := Get (T);
      begin
         if R.Kind = N_Infer_Type then
            return True;
         end if;
         if Has_Infer (R.A) or else Has_Infer (R.B) then
            return True;
         end if;
         for I in 1 .. R.List.Count loop
            if Has_Infer (Item (R.List, I)) then
               return True;
            end if;
         end loop;
         return False;
      end;
   end Has_Infer;

   procedure Collect_Untyped (Body_N : Node_Id) is
      Visible : Id_Vectors.Vector;  --  보이는 그런 바인딩의 let

      function Resolve (N : Node_Id) return Node_Id is
         Name : constant Idents.Ident := Simple_Name (N);
      begin
         if Name /= Idents.No_Ident then
            for I in reverse 1 .. Natural (Visible.Length) loop
               if Get (Visible (I)).Name = Name then
                  return Visible (I);
               end if;
            end loop;
         end if;
         return No_Node;
      end Resolve;

      procedure Names_In (N : Node_Id; From, Via : Node_Id) is
      begin
         if N = No_Node or else Kind (N) in Type_Node | N_Fn then
            return;
         end if;
         declare
            R : constant Node := Get (N);
            Z : constant Node_Id := Resolve (N);
         begin
            if Z /= No_Node then
               Edges.Append (Edge'(From, Z, Via));
               return;
            end if;
            Names_In (R.A, From, Via);
            Names_In (R.B, From, Via);
            Names_In (R.C, From, Via);
            for I in 1 .. R.List.Count loop
               Names_In (Item (R.List, I), From, Via);
            end loop;
         end;
      end Names_In;

      procedure Walk (N : Node_Id) is
      begin
         if N = No_Node or else Kind (N) in Type_Node | N_Fn then
            return;
         end if;
         declare
            R : constant Node := Get (N);
         begin
            if R.Kind = N_Block then
               declare
                  Mark : constant Ada.Containers.Count_Type := Visible.Length;
               begin
                  for I in 1 .. R.List.Count loop
                     declare
                        It : constant Node_Id := Item (R.List, I);
                     begin
                        Walk (It);
                        if Kind (It) = N_Let
                          and then (Get (It).A = No_Node
                                    or else Has_Infer (Get (It).A))
                          and then Get (It).B = No_Node
                          and then Get (It).P = No_Node
                        then
                           Visible.Append (It);
                           Untyped.Append (It);
                        end if;
                     end;
                  end loop;
                  Visible.Set_Length (Mark);
               end;
               return;
            end if;
            if R.Kind = N_Assign and then R.Op = P_Eq then
               declare
                  L : constant Node_Id := Resolve (R.A);
               begin
                  if L /= No_Node then
                     Assigns.Append (Assign_Info'(N, L, False));
                     Names_In (R.B, L, N);
                  end if;
               end;
            end if;
            Walk (R.A);
            Walk (R.B);
            Walk (R.C);
            for I in 1 .. R.List.Count loop
               Walk (Item (R.List, I));
            end loop;
         end;
      end Walk;

      --  From이 To에 draws on하는가 (From = To 포함)
      function Reaches (From, To : Node_Id) return Boolean is
         Seen  : Id_Vectors.Vector;
         Stack : Id_Vectors.Vector;
      begin
         Stack.Append (From);
         while not Stack.Is_Empty loop
            declare
               X : constant Node_Id := Stack.Last_Element;
            begin
               Stack.Delete_Last;
               if X = To then
                  return True;
               elsif not Seen.Contains (X) then
                  Seen.Append (X);
                  for E of Edges loop
                     if E.From = X then
                        Stack.Append (E.To);
                     end if;
                  end loop;
               end if;
            end;
         end loop;
         return False;
      end Reaches;
   begin
      Assigns.Clear;
      Edges.Clear;
      Untyped.Clear;
      Group_Of.Clear;
      Group_Types.Clear;
      Walk (Body_N);
      --  서로 draws on하는 바인딩들이 group을 이룬다
      for L of Untyped loop
         declare
            Rep : Node_Id := L;
         begin
            for M of Untyped loop
               if M < Rep and then Reaches (L, M) and then Reaches (M, L)
               then
                  Rep := M;
               end if;
            end loop;
            Group_Of.Insert (L, Rep);
         end;
      end loop;
      --  group의 바인딩을 가리키는 피연산자는 공통 타입에서 빠진다
      for A of Assigns loop
         for E of Edges loop
            if E.Via = A.Assign
              and then Group_Of (E.To) = Group_Of (A.Target)
            then
               A.Excluded := True;
            end if;
         end loop;
      end loop;
   end Collect_Untyped;

   function Info_Of (Assign : Node_Id) return Assign_Info is
   begin
      for A of Assigns loop
         if A.Assign = Assign then
            return A;
         end if;
      end loop;
      return (No_Node, No_Node, False);
   end Info_Of;

   function Is_Pending (S : Symbol_Id) return Boolean is
     (S /= No_Symbol and then Symbols.Get (S).Kind = Sym_Local
      and then Symbols.Get (S).Ty = 0
      and then not Literal_Bindings.Contains (Natural (S)));

   --  식 E가 타입이 보류 중인 바인딩을 가리키는가
   function Mentions_Pending (E : Node_Id) return Boolean is
   begin
      if E = No_Node or else Kind (E) in Type_Node | N_Fn then
         return False;
      end if;
      declare
         R : constant Node := Get (E);
      begin
         if R.Kind = N_Name and then Simple_Name (E) /= Idents.No_Ident
           and then Is_Pending (Names.Lookup (Simple_Name (E)))
         then
            return True;
         end if;
         if Mentions_Pending (R.A) or else Mentions_Pending (R.B)
           or else Mentions_Pending (R.C)
         then
            return True;
         end if;
         for I in 1 .. R.List.Count loop
            if Mentions_Pending (Item (R.List, I)) then
               return True;
            end if;
         end loop;
      end;
      return False;
   end Mentions_Pending;

   function Group_Of_Symbol (S : Symbol_Id) return Node_Id is
     (Group_Of (Node_Id (Symbols.Get (S).Decl)));

   --  보류한 바인딩의 group 전체의 타입을 T로 정하고 미뤄 둔 대입을
   --  검사한다. 아직 선언하지 않은 구성원은 선언할 때 이 타입을 얻는다.
   package Partial_Maps is new Ada.Containers.Ordered_Maps (Node_Id, Type_Id);
   Partial_Lets : Partial_Maps.Map;

   procedure Resolve_Pending (S : Symbol_Id; T : Type_Id) is
      Rep : constant Node_Id := Group_Of_Symbol (S);
      I   : Positive := 1;
   begin
      Group_Types.Include (Rep, T);
      for L of Untyped loop
         if Group_Of (L) = Rep and then Partial_Lets.Contains (L)
           and then Kind (T) /= Ty_Error
           and then not Fills (Partial_Lets (L), T)
         then
            Error (L, "the type " & Quote (T) & " that the assignments give"
                   & " does not fill the annotation "
                   & Quote (Partial_Lets (L)));
         end if;
         if Group_Of (L) = Rep and then Get (L).Sym /= 0
           and then Is_Pending (Symbol_Id (Get (L).Sym))
         then
            Symbols.Table (Get (L).Sym).Ty := Natural (T);
            Set_Type (L, T);
         end if;
      end loop;
      while I <= Pending.Last_Index loop
         if Group_Of_Symbol (Pending (I).Sym) = Rep then
            declare
               P : constant Pending_Assign := Pending (I);
            begin
               Set_Type (Get (P.Assign).A, T);
               if not P.Checked then
                  Check_Against (Get (P.Assign).B, T);
               end if;
               Pending.Delete (I);
            end;
         else
            I := I + 1;
         end if;
      end loop;
      --  이 group을 기다리던 대입: 이제 뒤 피연산자의 타입이 정해지면 그
      --  group의 타입을 정한다
      I := 1;
      while I <= Pending.Last_Index loop
         if Pending (I).Waiting
           and then not Mentions_Pending (Get (Pending (I).Assign).B)
         then
            declare
               P  : constant Pending_Assign := Pending (I);
               TB : Type_Id;
            begin
               Pending.Delete (I);
               TB := Check_Expr (Get (P.Assign).B, No_Type);
               if Kind (TB) = Ty_Never then
                  Pending.Append (Pending_Assign'(P.Sym, P.Assign, True,
                                                  False));
               elsif Is_Pending (P.Sym) then
                  Resolve_Pending (P.Sym, TB);
                  Set_Type (Get (P.Assign).A, TB);
               else
                  Set_Type (Get (P.Assign).A,
                            Type_Id (Symbols.Get (P.Sym).Ty));
                  Check_Against (Get (P.Assign).B,
                                 Type_Id (Symbols.Get (P.Sym).Ty));
               end if;
               I := 1;   --  연쇄로 목록이 바뀌었다
            end;
         else
            I := I + 1;
         end if;
      end loop;
   end Resolve_Pending;

   --  스코프가 끝날 때까지 보류된 바인딩: 리터럴만 남았으면 saddr
   procedure Settle_Pending (S : Symbol_Id) is
   begin
      if Is_Pending (S) then
         Resolve_Pending
           (S, (if (for some P of Pending =>
                      Group_Of_Symbol (P.Sym) = Group_Of_Symbol (S)
                      and then not P.Checked)
                then Saddr else Void));
      end if;
   end Settle_Pending;

   --  보류 중인 바인딩으로의 단순 대입
   procedure Check_Pending_Assign (N : Node_Id; S : Symbol_Id) is
      R : constant Node := Get (N);
   begin
      Nodes (Positive (R.A)).Sym := Natural (S);
      if Info_Of (N).Excluded then
         --  공통 타입에서 빠진다. 타입이 정해진 뒤 검사한다.
         Pending.Append (Pending_Assign'(S, N, False, False));
      elsif Mentions_Pending (R.B) then
         --  다른 group의 타입을 기다린다
         Pending.Append (Pending_Assign'(S, N, False, True));
      elsif Undetermined (R.B) then
         Pending.Append (Pending_Assign'(S, N, False, False));
      else
         declare
            D : constant Node_Id := Node_Id (Symbols.Get (S).Decl);
            T : constant Type_Id :=
              (if Partial_Lets.Contains (D)
               then Check_Expr (R.B, Partial_Lets (D))
               else Check_Expr (R.B, No_Type));
         begin
            if Kind (T) = Ty_Never then
               --  발산식은 공통 타입에서 빠진다
               Pending.Append (Pending_Assign'(S, N, True, False));
            else
               Resolve_Pending (S, T);
               Set_Type (R.A, T);
            end if;
         end;
      end if;
   end Check_Pending_Assign;

   procedure Check_Assign_Rest (N : Node_Id; L : Type_Id);

   --  이용 지점을 기다리던 바인딩의 타입을 T로 정한다
   procedure Resolve_Literal (S : Natural; T : Type_Id; By_Default : Boolean)
   is
      B : constant Literal_Binding := Literal_Bindings (S);
   begin
      Literal_Bindings.Delete (S);
      Symbols.Table (S).Ty := Natural (T);
      Set_Type (Node_Id (Symbols.Get (Symbol_Id (S)).Decl), T);
      if By_Default then
         Defaulted.Append (Node_Id (S));
      end if;
      Check_Against (B.Init, T);
      for A of B.Assigns loop
         Set_Type (Get (A).A, T);
         Check_Place (Get (A).A);
         Check_Assign_Rest (A, T);
      end loop;
   end Resolve_Literal;

   --  단순 대입의 앞 피연산자가 보류 중인 바인딩이면 그 심볼
   function Pending_Target (N : Node_Id) return Symbol_Id is
      R    : constant Node := Get (N);
      Name : constant Idents.Ident :=
        (if R.Op = P_Eq then Simple_Name (R.A) else Idents.No_Ident);
      S    : constant Symbol_Id :=
        (if Name = Idents.No_Ident then No_Symbol else Names.Lookup (Name));
   begin
      return (if Is_Pending (S) then S else No_Symbol);
   end Pending_Target;

   function Check_Assign (N : Node_Id) return Type_Id is
      R : constant Node := Get (N);
      S : constant Symbol_Id := Pending_Target (N);
   begin
      if S /= No_Symbol then
         Check_Pending_Assign (N, S);
         return Void;
      end if;
      if Literal_Binding_Of (R.A) /= 0 and then Undetermined (R.B) then
         --  이 대입은 타입을 정하지 않는다: 정해진 뒤 검사한다
         declare
            L : constant Natural := Literal_Binding_Of (R.A);
            B : Literal_Binding := Literal_Bindings (L);
         begin
            Nodes (Positive (R.A)).Sym := L;
            B.Assigns.Append (N);
            Literal_Bindings.Replace (L, B);
         end;
         return Void;
      end if;
      declare
         L : constant Type_Id := Check_Expr (R.A, No_Type);
      begin
         Check_Place (R.A);
         Check_Assign_Rest (N, L);
      end;
      return Void;
   end Check_Assign;

   procedure Check_Assign_Rest (N : Node_Id; L : Type_Id) is
      R : constant Node := Get (N);
   begin
      if R.Op = P_Eq then
         Check_Against (R.B, L);
      elsif R.Op in P_Plus_Eq | P_Minus_Eq and then Is_Unmanaged_Ref (L) then
         Check_Against (R.B, Uaddr);   --  §8.5
      elsif Kind (R.A) = N_Unary and then Get (R.A).Op = P_Star
        and then Kind (Type_Of (Get (R.A).A)) = Ty_Ref
        and then Get (Type_Of (Get (R.A).A)).Mods.Atomic
      then
         Error (N, "an access through an atomic reference shall be a load,"
                & " a store, or a compare-and-swap of its referent (§8.4)");
      elsif Is_Float (L)
        and then R.Op in P_Plus_Eq | P_Minus_Eq | P_Star_Eq | P_Slash_Eq
      then
         Check_Against (R.B, L);
      else
         if Kind (L) /= Ty_Error and then not Int_Like (L) then
            Error (N, "operands of '" & Spelling (R.Op)
                   & "' shall be integers");
         end if;
         Check_Against (R.B, L);
      end if;
   end Check_Assign_Rest;

   --  정수·참조·uaddr 사이의 캐스트
   function Numeric_Like (T : Type_Id) return Boolean is
     (Is_Int (T) or else Is_Float (T)
      or else (Kind (T) = Ty_Param
               and then (Get (T).Bound_Integer or else Get (T).Bound_Numeric
                         or else Get (T).Bound_Primitive)));

   function Check_Plain_Cast (N : Node_Id; Source, Target : Type_Id)
                              return Type_Id is
   begin
      if Get (N).Flags (F_Reinterpret) then
         --  Γ 열을 그대로 두고 해석만 바꾼다 (§6.9.8)
         if Kind (Source) = Ty_Error or else Kind (Target) = Ty_Error then
            return Error_Type;
         end if;
         Require_Airside (N, "a reinterpretation");
         if Is_Open (Source) or else Is_Open (Target) then
            Unimplemented (N, "reinterpretations of open types (§6.9.8)");
            return Error_Type;
         elsif Kind (Source) in Ty_Void | Ty_Never | Ty_Dyn
           or else Kind (Target) in Ty_Void | Ty_Never | Ty_Dyn
           or else KSA.Size (Source) /= KSA.Size (Target)
         then
            Error (N, "a reinterpretation keeps the size: " & Quote (Source)
                   & " has" & KSA.Size (Source)'Image & " cells and "
                   & Quote (Target) & " has" & KSA.Size (Target)'Image);
            return Error_Type;
         end if;
         return Target;
      elsif Kind (Source) = Ty_Error or else Kind (Target) = Ty_Error then
         return Error_Type;
      elsif Is_Int (Source) and then Is_Int (Target) then
         return Target;
      elsif (Is_Int (Source) or else Is_Float (Source))
        and then (Is_Int (Target) or else Is_Float (Target))
      then
         --  §6.9.3–§6.9.5
         return Target;
      elsif Numeric_Like (Source) and then Numeric_Like (Target) then
         --  numeric·integer·primitive bound를 단 매개변수: 어느 해석에서도
         --  수 사이의 cast다 (§6.9, §9.7)
         return Target;
      elsif Kind (Source) in Ty_Ref | Ty_Slice and then Target = Uaddr then
         return Target;
      elsif Kind (Source) = Ty_Ref and then Kind (Target) = Ty_Ref then
         if Get (Target).Ref_Tribe /= Unmanaged
           and then Get (Source).Target /= Get (Target).Target
         then
            Error (N, "a cast to a managed reference keeps the referent"
                   & " type");
            return Error_Type;
         end if;
         case Ref_Conversion (Source, Target) is
            when Forbidden =>
               Error (N, Quote (Source) & " cannot become " & Quote (Target));
               return Error_Type;
            when Needs_Airside =>
               Require_Airside (N, "this reference cast");
            when Same | Landside =>
               null;
         end case;
         return Target;
      elsif Kind (Source) = Ty_Slice and then Kind (Target) = Ty_Slice
        and then Get (Source).Target = Get (Target).Target
      then
         --  slice 참조 사이: 원소 타입을 지킨다 (§8.2.3, §8.2.5)
         case Ref_Conversion (Source, Target) is
            when Forbidden =>
               Error (N, Quote (Source) & " cannot become " & Quote (Target));
               return Error_Type;
            when Needs_Airside =>
               Require_Airside (N, "this reference cast");
            when Same | Landside =>
               null;
         end case;
         return Target;
      elsif Source = Uaddr and then Kind (Target) = Ty_Ref then
         if Get (Target).Ref_Tribe /= Unmanaged then
            Error (N, "a cast from 'uaddr' reaches only an unmanaged"
                   & " reference");
            return Error_Type;
         end if;
         return Target;
      end if;
      Unimplemented (N, "cast from " & Quote (Source) & " to "
                     & Quote (Target) & " (§6.9, §8.2.3)");
      return Error_Type;
   end Check_Plain_Cast;

   function Check_Cast (N : Node_Id; Expected : Type_Id := No_Type)
                        return Type_Id is
      R      : constant Node := Get (N);
      Source : constant Type_Id := Check_Expr (R.A, No_Type);
   begin
      if Kind (R.B) = N_Infer_Type
        and then (not Is_Variant (Source) or else R.Flags (F_Reinterpret))
      then
         --  e as ?: 대상은 checking이 정한다 (§5.12)
         if Expected = No_Type or else Is_Partial (Expected) then
            Error (N, "the target type of this cast cannot be determined;"
                   & " it needs an expected type (§5.12)");
            return Error_Type;
         end if;
         Set_Type (R.B, Expected);
         return Check_Plain_Cast (N, Source, Expected);
      end if;
      if not Is_Variant (Source) or else R.Flags (F_Reinterpret) then
         return Check_Plain_Cast (N, Source, Resolve_Type (R.B));
      end if;
      --  판별자 추출 (§6.9.6)
      if Kind (R.B) = N_Infer_Type then
         return KSA.Disc_Type (Source);
      end if;
      declare
         Target : constant Type_Id := Resolve_Type (R.B);
      begin
         if Is_Int (Target) or else Target = KSA.Disc_Type (Source)
           or else Kind (Target) = Ty_Error
         then
            return Target;
         end if;
         Error (N, "a cast from a variant type reaches an integer type or"
                & " its discriminant type");
         return Error_Type;
      end;
   end Check_Cast;

   --  타입 질의 (§6.13). 질의하는 타입은 그 타입 노드의 Ty에, offset의
   --  필드는 Index(1부터)에, 변형은 Sym(1부터, 0이면 구조체)에 둔다.
   function Check_Intrinsic (N : Node_Id) return Type_Id is
      R    : constant Node := Get (N);
      T    : constant Type_Id := Resolve_Type (R.A);
      Word : constant String := Idents.Image (R.Name);
   begin
      if Kind (T) = Ty_Error then
         return Error_Type;
      end if;
      Nodes (Positive (R.A)).Ty := Natural (T);
      --  세 기계 모두 AArch64 배치다: 중재 기계의 폭은 프로그램 기계와
      --  번역 기계 폭의 큰 쪽이다 (§6.11.2)
      if R.Op /= T_EOF and then Is_Open (T) then
         Error (N, "a qualified type intrinsic shall query a closed type");
         return Error_Type;
      end if;
      if Word = "bound" then
         --  bound descriptor emission (§6.13.2): 만족 여부는 의미 분석이
         --  정한다
         declare
            Name : constant String :=
              (if R.Name2 = Idents.No_Ident then ""
               else Idents.Image (R.Name2));
            Code : Integer := 0;
            Pass : Boolean := True;
            Q    : Type_Rec := (Kind => Ty_Param, others => <>);
         begin
            if Is_Open (T) and then Kind (T) /= Ty_Param then
               Error (N, "the type of a 'bound expression shall be a closed"
                      & " type or a type parameter");
               return Error_Type;
            end if;
            if Name = "type" then
               Code := 0;
            elsif Name = "" then
               declare
                  S : constant Symbol_Id := Protocol_Path (R.B);
               begin
                  if S = No_Symbol then
                     if not Path_Reported then
                        Error (R.B, "the path of a bound element shall"
                               & " denote a protocol");
                     end if;
                     return Error_Type;
                  end if;
                  Code := Integer (S);
                  if R.Op /= T_EOF
                    and then Protocols.Contains (Natural (S))
                    and then (for some A of Protocols (Natural (S)).Args =>
                                Is_Open (A))
                  then
                     Error (N, "a qualified 'bound expression shall not"
                            & " name a generic parameter in its bound");
                     return Error_Type;
                  end if;
                  Pass := Witnessed (T, Natural (S));
               end;
            else
               if Name = "integer" then
                  Code := -1;
                  Q.Bound_Integer := True;
               elsif Name = "numeric" then
                  Code := -2;
                  Q.Bound_Numeric := True;
               elsif Name = "primitive" then
                  Code := -3;
                  Q.Bound_Primitive := True;
               elsif Name = "copyable" then
                  Code := -4;
                  Q.Bound_Copyable := True;
               elsif Name = "atomic" then
                  Code := -5;
                  Q.Bound_Atomic := True;
               elsif Name = "transact" then
                  Code := -6;
                  Q.Bound_Transact := True;
               else
                  Code := -7;
                  Q.Bound_Variadic := True;
               end if;
               Pass := Satisfies_Rec (T, Q);
            end if;
            Bound_Queries.Include (N, (Code, Pass));
            return Verdict (Ref (Void, Unmanaged), Void);
         end;
      elsif Word /= "offset" then

         return Uaddr;
      end if;
      --  T'offset(V.f), T'offset(.f)
      declare
         Fields : Field_Vectors.Vector;
         Form   : Form_Kind := Unnamed_Form;
         V      : Natural := 0;
         Index  : Natural := 0;
         Text   : constant String := To_String (R.Text);
      begin
         if R.Name2 /= Idents.No_Ident then
            if not Is_Variant (T) then
               Error (N, Quote (T) & " is not a variant type");
               return Error_Type;
            end if;
            for I in 1 .. Natural (Info (T).Variants.Length) loop
               if Info (T).Variants (I).Name = R.Name2 then
                  V := I;
               end if;
            end loop;
            if V = 0 then
               Error (N, Quote (T) & " has no variant '"
                      & Idents.Image (R.Name2) & "'");
               return Error_Type;
            end if;
            Fields := Info (T).Variants (V).Fields;
            Form := Info (T).Variants (V).Form;
         elsif Kind (T) = Ty_Anon then
            for P of Get (T).Params loop
               Fields.Append (Field_Info'(Ty => P, others => <>));
            end loop;
         elsif Kind (T) = Ty_Composite and then Info (T).Kind = Struct_Type
         then
            Fields := Info (T).Fields;
            Form := Info (T).Form;
         else
            Error (N, "'offset shall name a field of a struct or of a variant"
                   & ", and " & Quote (T) & " places no fields");
            return Error_Type;
         end if;
         if R.Flags (F_Index) then
            if Form /= Unnamed_Form then
               Error (N, "a field position in 'offset needs a type or variant"
                      & " in unnamed-field form");
               return Error_Type;
            end if;
            declare
               Pos : constant Natural := Natural'Value (Text);
            begin
               if Pos < Natural (Fields.Length) then
                  Index := Pos + 1;
               end if;
            exception
               when Constraint_Error => null;
            end;
         else
            for I in 1 .. Natural (Fields.Length) loop
               if Idents.Image (Fields (I).Name) = Text
                 and then not Fields (I).Pad
               then
                  Index := I;
               end if;
            end loop;
         end if;
         if Index = 0 then
            Error (N, "no field '" & Text & "' in " & Quote (T));
            return Error_Type;
         end if;
         Nodes (Positive (N)).Index := Index;
         Nodes (Positive (N)).Sym := V;
         return Uaddr;
      end;
   end Check_Intrinsic;

   --  닫힌 타입의 레이아웃 질의 값 (§6.13.1)
   function Bound_Query (N : AST.Node_Id) return Bound_Result is
     (Bound_Queries (N));

   function Intrinsic_Value (N : Node_Id; T : Type_Id) return Natural is
      R    : constant Node := Get (N);
      Word : constant String := Idents.Image (R.Name);
   begin
      if Word = "size" then
         return KSA.Size (T);
      elsif Word = "align" then
         return KSA.Align (T);
      elsif R.Sym /= 0 then
         return KSA.Variant_Field_Offset (T, R.Sym, R.Index);
      else
         return KSA.Field_Offset (T, R.Index);
      end if;
   end Intrinsic_Value;

   function Check_Field (N : Node_Id) return Type_Id is
      R    : constant Node := Get (N);
      Base : Type_Id := Check_Expr (R.A, No_Type);
      Name : constant String := Idents.Image (R.Name);
   begin
      if Kind (Base) = Ty_Error then
         return Base;
      end if;
      --  참조 투명성: 참조를 한 번 거쳐 가리키는 객체에 적용 (§6.3.5)
      if Kind (Base) = Ty_Ref then
         if No_Access.Contains (N) then
            null;  --  참조를 만들 뿐 접근하지 않는다
         elsif Get (Base).Ref_Tribe = Unmanaged then
            Require_Airside (N, "an access through an unmanaged reference");
         elsif Get (Base).Ref_Tribe = Shared and then Get (Base).Mods.Mut
           and then not Get (Base).Mods.Atomic
         then
            Require_Airside (N, "an access through a shared mut reference");
         end if;
         if Get (Base).Mods.Atomic and then not No_Access.Contains (N) then
            Error (N, "an access through an atomic reference shall be a load,"
                   & " a store, or a compare-and-swap of its referent (§8.4)");
         end if;
         Base := Get (Base).Target;
      end if;
      if Is_Variant (Base) then
         Error (N, "a field expression shall not have a receiver of a variant"
                & " type");
         return Error_Type;
      elsif Kind (Base) = Ty_Anon
        or else (Kind (Base) = Ty_Composite
                 and then Info (Base).Kind = Struct_Type)
      then
         declare
            Count : constant Natural :=
              (if Kind (Base) = Ty_Anon then Natural (Get (Base).Params.Length)
               else Natural (Info (Base).Fields.Length));
            Index : Natural := 0;
         begin
            if R.Name /= Idents.No_Ident then
               if Kind (Base) = Ty_Composite then
                  for I in 1 .. Count loop
                     if Field (Base, I).Name = R.Name
                       and then not Field (Base, I).Pad
                     then
                        Index := I;
                     end if;
                  end loop;
               end if;
            elsif Kind (Base) = Ty_Anon
              or else Info (Base).Form = Unnamed_Form
            then
               declare
                  Pos : constant Integer :=
                    Integer'Value (To_String (R.Text));
               begin
                  if Pos < Count then
                     Index := Pos + 1;
                  end if;
               end;
            end if;
            if Index = 0 then
               Error (N, "'" & Image (Base) & "' has no field '"
                      & (if R.Name /= Idents.No_Ident then Name
                         else To_String (R.Text)) & "'");
               return Error_Type;
            end if;
            if Field_Of (Base, Index).Airside then
               Require_Airside (N, "an access to an airside field");
            end if;
            Nodes (Positive (N)).Sym := Index;
            return Field_Of (Base, Index).Ty;
         end;
      elsif Kind (Base) = Ty_Slice and then Name = "ptr" then
         --  slice 참조의 .ptr은 volatile, atomic, mut을 물려받는다 (§8.2.5)
         return Ref (Get (Base).Target, Unmanaged, Get (Base).Mods);
      elsif Kind (Base) = Ty_Array and then Name = "ptr" then
         --  투영 (§8.2.5): 수신자를 거친 접근이 지니는 수식자, 그리고
         --  수신자를 거쳐 배열에 저장할 수 있으면 mut
         declare
            RT : constant Type_Id := Type_Of (R.A);
            M  : Modifiers;
         begin
            if Kind (RT) = Ty_Ref then
               M := Get (RT).Mods;
            elsif Is_Object_Expr (R.A) then
               M.Mut := Storable (R.A);
            end if;
            return Ref (Get (Base).Target, Unmanaged, M);
         end;
      elsif Kind (Base) in Ty_Array | Ty_Slice and then Name = "len" then
         return Uaddr;
      end if;
      if Kind (Base) in Ty_Array | Ty_Slice then
         --  배열과 slice 참조에는 .ptr과 .len뿐이다 (§8.2.5)
         Error (N, Quote (Base) & " has no field '"
                & (if R.Name /= Idents.No_Ident then Name
                   else To_String (R.Text)) & "'");
         return Error_Type;
      end if;
      Unimplemented (N, "field expressions on " & Quote (Base) & " (§6.3.2)");
      return Error_Type;
   end Check_Field;

   --  구성식이 만드는 타입의 필드와 형태
   procedure Construction_Shape
     (T       : Type_Id;
      Variant : Natural;
      Fields  : out Field_Vectors.Vector;
      Form    : out Form_Kind)
   is
   begin
      Fields.Clear;
      Form := Unit_Form;
      if Kind (T) = Ty_Verdict then
         declare
            F : Field_Info;
         begin
            F.Ty := (if Variant = 1 then Get (T).Pass else Get (T).Fail);
            F.Pub := True;
            Fields.Append (F);
            Form := Unnamed_Form;
         end;
      elsif Kind (T) = Ty_Composite then
         if Variant = 0 then
            Fields := Info (T).Fields;
            Form := Info (T).Form;
         else
            Fields := Types.Variant (T, Variant).Fields;
            Form := Types.Variant (T, Variant).Form;
         end if;
      end if;
   end Construction_Shape;

   --  composite construction (§6.2.3)
   function Check_Construct (N : Node_Id; Expected : Type_Id) return Type_Id
   is
      R       : constant Node := Get (N);
      V       : constant Value_Target := Resolve_Value (N);
      T       : Type_Id := V.Ty;
      Fields  : Field_Vectors.Vector;
      Form    : Form_Kind;
      Filled  : Nat_Sets.Set;
   begin
      case V.Kind is
         when V_None =>
            return Error_Type;
         when V_Symbol =>
            Error (N, "expected a type or a variant");
            return Error_Type;
         when V_Type =>
            if T = No_Type or else Is_Variant (T) then
               Error (N, "a value of a variant type is constructed through"
                      & " one of its variants");
               return Error_Type;
            elsif T /= Void and then Kind (T) /= Ty_Composite then
               Error (N, "'" & Image (T) & "' has no composite construction");
               return Error_Type;
            end if;
         when V_Variant =>
            if T = No_Type then
               if Kind (Expected) = Ty_Verdict then
                  T := Expected;
               else
                  Error (N, "cannot infer the generic arguments of"
                         & " 'verdict'");
                  return Error_Type;
               end if;
            end if;
      end case;

      if T /= No_Type and then Is_Template (T) then
         --  제네릭 틀: 적은 인자, 기대 타입, 아니면 필드 값으로 (§5.12)
         declare
            Path : constant Node := Get (R.A);
            Segs : constant Natural := Path.List.Count;
            Args : Type_Vectors.Vector;
            Ps   : constant Type_Vectors.Vector := Info (T).Generics;
            First_Seg : constant Node := Get (Item (Path.List, 1));
         begin
            if First_Seg.List.Count > 0 then
               for I in 1 .. First_Seg.List.Count loop
                  Args.Append (Resolve_Arg (Item (First_Seg.List, I), Ps, I));
               end loop;
               T := Make_Instance (N, T, Args);
            elsif Instance_Of (Expected, T) then
               T := Expected;
            else
               pragma Unreferenced (Segs);
               Construction_Shape (T, V.Variant, Fields, Form);
               Args.Append (No_Type, Ps.Length);
               for I in 1 .. R.List.Count loop
                  declare
                     It    : constant Node_Id := Item (R.List, I);
                     X     : constant Node_Id :=
                       (if Kind (It) = N_Field_Init then Get (It).A else It);
                     Index : Natural := I;
                  begin
                     if Kind (It) = N_Field_Init then
                        Index := 0;
                        for J in 1 .. Natural (Fields.Length) loop
                           if Fields (J).Name = Get (It).Name then
                              Index := J;
                           end if;
                        end loop;
                     end if;
                     if Index in 1 .. Natural (Fields.Length)
                       and then Is_Open (Fields (Index).Ty)
                       and then not Undetermined (X)
                     then
                        Unify (Fields (Index).Ty, Check_Expr (X, No_Type),
                               Ps, Args);
                     end if;
                  end;
               end loop;
               for I in 1 .. Natural (Ps.Length) loop
                  if Args (I) = No_Type then
                     Error (N, "the generic argument for '"
                            & Idents.Image (Get (Ps (I)).Param_Name)
                            & "' cannot be inferred here");
                     return Error_Type;
                  end if;
               end loop;
               T := Make_Instance (N, T, Args);
            end if;
            if Kind (T) = Ty_Error then
               return T;
            end if;
         end;
      end if;

      Construction_Shape (T, V.Variant, Fields, Form);

      if R.Flags (F_Braces) and then Form = Unit_Form then
         Error (N, "a type or variant in unit form takes no curly brackets");
         return Error_Type;
      end if;

      for I in 1 .. R.List.Count loop
         declare
            It : constant Node_Id := Item (R.List, I);
         begin
            if Kind (It) = N_Field_Init then
               if Form /= Named_Form then
                  Error (It, "field initializers need a type in named-field"
                         & " form");
                  return Error_Type;
               end if;
               declare
                  Index : Natural := 0;
               begin
                  for F in 1 .. Natural (Fields.Length) loop
                     if Fields (F).Name = Get (It).Name
                       and then not Fields (F).Pad
                     then
                        Index := F;
                     end if;
                  end loop;
                  if Index = 0 then
                     Error (It, "no field '" & Idents.Image (Get (It).Name)
                            & "'");
                  elsif Filled.Contains (Index) then
                     Error (It, "field '" & Idents.Image (Get (It).Name)
                            & "' is initialized twice");
                  else
                     Filled.Include (Index);
                     Nodes (Positive (It)).Sym := Index;
                     Check_Against (Get (It).A, Fields (Index).Ty);
                     Set_Type (It, Fields (Index).Ty);
                  end if;
               end;
            else
               if Form /= Unnamed_Form then
                  Error (It, "an expression list needs a type in"
                         & " unnamed-field form");
                  return Error_Type;
               elsif I > Natural (Fields.Length) then
                  Error (It, "too many fields");
                  return Error_Type;
               end if;
               Filled.Include (I);
               Check_Against (It, Fields (I).Ty);
            end if;
         end;
      end loop;

      --  빠진 필드는 기본값이 있어야 한다
      for F in 1 .. Natural (Fields.Length) loop
         if not Filled.Contains (F) and then not Fields (F).Pad
           and then Fields (F).Default = 0
         then
            Error (N, "field "
                   & (if Fields (F).Name /= Idents.No_Ident
                      then "'" & Idents.Image (Fields (F).Name) & "'"
                      else Img (F - 1))
                   & " is not initialized");
         end if;
         if Fields (F).Airside then
            Require_Airside (N, "constructing a type with an airside field");
         end if;
      end loop;

      Nodes (Positive (N)).Sym := V.Variant;
      return T;
   end Check_Construct;

   --  wild construction (§6.2.4). 고른 판별자 값은 Text에 둔다.
   function Check_Wild (N : Node_Id) return Type_Id is
      V : constant Value_Target := Resolve_Value (N);
   begin
      if V.Kind /= V_Type or else V.Ty = No_Type
        or else Kind (V.Ty) /= Ty_Composite or else not Is_Variant (V.Ty)
      then
         if V.Kind /= V_None then
            Error (N, "a wild construction needs a declared variant type");
         end if;
         return Error_Type;
      end if;
      declare
         C     : constant Composite_Info := Info (V.Ty);
         Value : Long_Long_Integer := 0;
         Limit : constant Long_Long_Integer :=
           (if C.Disc = Void then 1
            else 2 ** Natural'Min (62, 8 * Get (C.Disc).Cells
                                       - (if Get (C.Disc).Signed then 1
                                          else 0)));
      begin
         if (for some W of C.Variants => W.Wild) then
            Error (N, "a declared wild variant covers every value, so the"
                   & " wild construction yields none");
            return Error_Type;
         end if;
         --  구현 정의 값: 어느 변형도 갖지 않은 가장 작은 비음수
         while (for some W of C.Variants => W.Value = Value) loop
            Value := Value + 1;
         end loop;
         if Value >= Limit then
            Error (N, "every discriminant value is covered, so the wild"
                   & " construction yields none");
            return Error_Type;
         end if;
         declare
            Chosen : Node := Get (N);
         begin
            Chosen.Text := To_Unbounded_String (Value'Image);
            Nodes.Replace_Element (Positive (N), Chosen);
         end;
         return V.Ty;
      end;
   end Check_Wild;

   ---------------------------------------------------------------------
   --  패턴 (§4.11)

   --  생성자(구조체, 변형)의 필드
   function Ctor_Fields (T : Type_Id; V : Natural)
                         return Field_Vectors.Vector
   is
      R : Field_Vectors.Vector;
   begin
      case Kind (T) is
         when Ty_Verdict =>
            declare
               F : Field_Info;
            begin
               F.Ty := (if V = 1 then Get (T).Pass else Get (T).Fail);
               F.Pub := True;
               R.Append (F);
            end;
         when Ty_Anon =>
            for P of Get (T).Params loop
               declare
                  F : Field_Info;
               begin
                  F.Ty := P;
                  F.Pub := True;
                  R.Append (F);
               end;
            end loop;
         when Ty_Composite =>
            R := (if V = 0 then Info (T).Fields else Variant (T, V).Fields);
         when others =>
            null;
      end case;
      return R;
   end Ctor_Fields;

   function Ctor_Form (T : Type_Id; V : Natural) return Form_Kind is
     (case Kind (T) is
        when Ty_Verdict | Ty_Anon => Unnamed_Form,
        when Ty_Composite =>
          (if V = 0 then Info (T).Form else Variant (T, V).Form),
        when others => Unit_Form);

   --  패턴이 묶는 이름들 (or-pattern의 두 쪽을 맞춰 보려고)
   procedure Bound_Names (P : Node_Id; Into : in out Id_Vectors.Vector) is
      R : constant Node := (if P = No_Node then (others => <>) else Get (P));
   begin
      case R.Kind is
         when N_Pat_Ident =>
            Into.Append (Node_Id (R.Name));
         when N_Pat_Bind =>
            Into.Append (Node_Id (R.Name));
            Bound_Names (R.P, Into);
         when N_Pat_Field =>
            if R.Flags (F_Bind) then
               Into.Append (Node_Id (if R.Name2 /= Idents.No_Ident then R.Name2
                                     else R.Name));
            end if;
            Bound_Names (R.P, Into);
         when N_Pat_Wild =>
            if R.Name /= Idents.No_Ident then
               Into.Append (Node_Id (R.Name));
            end if;
         when N_Pat_Or =>
            Bound_Names (R.A, Into);
         when N_Pat_Composite | N_Pat_Anon =>
            for I in 1 .. R.List.Count loop
               Bound_Names (Item (R.List, I), Into);
            end loop;
         when others =>
            null;
      end case;
   end Bound_Names;

   --  패턴이 묶은 바인딩의 심볼 (검사한 뒤)
   procedure Bound_Syms (P : Node_Id; Into : in out Id_Vectors.Vector) is
      R : constant Node := (if P = No_Node then (others => <>) else Get (P));
   begin
      case R.Kind is
         when N_Pat_Ident =>
            Into.Append (Node_Id (R.Sym));
         when N_Pat_Bind | N_Pat_Field =>
            if R.Kind = N_Pat_Bind or else R.Flags (F_Bind) then
               Into.Append (Node_Id (R.Sym));
            end if;
            Bound_Syms (R.P, Into);
         when N_Pat_Or =>
            Bound_Syms (R.A, Into);
         when N_Pat_Composite | N_Pat_Anon =>
            for I in 1 .. R.List.Count loop
               Bound_Syms (Item (R.List, I), Into);
            end loop;
         when others =>
            null;
      end case;
   end Bound_Syms;

   --  패턴이 이름을 묶는다. Follow면 or-pattern의 뒤쪽으로서 앞쪽이 묶은
   --  같은 이름의 바인딩을 가리킨다 (§4.11.3).
   procedure Bind_Name (P : Node_Id; Name : Idents.Ident; T : Type_Id;
                        Mut : Boolean; Follow : Boolean) is
   begin
      if Follow then
         declare
            S : constant Symbol_Id := Names.Lookup (Name);
         begin
            if S = No_Symbol or else Symbols.Get (S).Kind /= Sym_Local then
               Error (P, "'" & Idents.Image (Name) & "' is not bound by the"
                      & " leading pattern");
               return;
            elsif Type_Id (Symbols.Get (S).Ty) /= T
              and then Kind (T) /= Ty_Error
            then
               Error (P, "'" & Idents.Image (Name) & "' has type "
                      & Quote (Type_Id (Symbols.Get (S).Ty))
                      & " in the leading pattern and " & Quote (T)
                      & " here");
            elsif Symbols.Get (S).Mutable /= Mut then
               Error (P, "'" & Idents.Image (Name) & "' is a "
                      & (if Mut then "multi" else "single")
                      & "-assignment binding here but not in the leading"
                      & " pattern");
            end if;
            Nodes (Positive (P)).Sym := Natural (S);
         end;
         return;
      end if;
      if Names.Clash (Name) /= No_Symbol then
         Names.Report_Clash (Get (P).Pos, Name);
      end if;
      declare
         Sym : Symbol;
      begin
         Sym.Kind := Sym_Local;
         Sym.Name := Name;
         Sym.Pos := Get (P).Pos;
         Sym.Ty := Natural (T);
         Sym.Decl := Natural (P);
         Sym.Mutable := Mut;
         Nodes (Positive (P)).Sym := Natural (Add (Sym));
         Names.Declare_Local (Name, Symbol_Id (Get (P).Sym));
      end;
   end Bind_Name;

   procedure Check_Pattern (P : Node_Id; T0 : Type_Id; Follow : Boolean) is
      R : constant Node := Get (P);
      T : Type_Id := T0;

      --  참조 투명성 (§4.11.1)
      procedure Transparent is
      begin
         if Kind (T) = Ty_Ref then
            if Get (T).Ref_Tribe = Unmanaged then
               Require_Airside (P, "matching through an unmanaged"
                                & " reference");
            end if;
            T := Get (T).Target;
            Nodes (Positive (P)).Flags (F_Transparent) := True;
         end if;
      end Transparent;

      procedure Literal (L : Node_Id) is
      begin
         if Kind (T) = Ty_Error then
            return;
         elsif Is_Float (T) then
            declare
               LT : constant Type_Id :=
                 (if Kind (Get (L).A) = N_Float_Lit
                  then Check_Float_Literal (Get (L).A, T)
                  else Check_Int_Literal (Get (L).A, T));
            begin
               Set_Type (Get (L).A, LT);
               if LT /= T and then Kind (LT) /= Ty_Error then
                  Error (L, "expected " & Quote (T) & ", found " & Quote (LT));
               end if;
            end;
            return;
         elsif Kind (Get (L).A) = N_Float_Lit then
            Error (L, "a floating radix point literal pattern needs a"
                   & " floating radix point matched type, found " & Quote (T));
            return;
         elsif not Is_Int (T) then
            Error (L, "a literal pattern needs an integer or floating radix"
                   & " point matched type, found " & Quote (T));
            return;
         end if;
         declare
            LT : constant Type_Id := Check_Int_Literal (Get (L).A, T);
         begin
            Set_Type (Get (L).A, LT);
            if LT /= T and then Kind (LT) /= Ty_Error then
               Error (L, "expected " & Quote (T) & ", found " & Quote (LT));
            end if;
         end;
      end Literal;
   begin
      case R.Kind is
         when N_Pat_Ignore =>
            null;

         when N_Pat_Ident =>
            Bind_Name (P, R.Name, T, R.Flags (F_Mut), Follow);

         when N_Pat_Bind =>
            Bind_Name (P, R.Name, T, R.Flags (F_Mut), Follow);
            Check_Pattern (R.P, T, Follow);

         when N_Pat_Or =>
            Check_Pattern (R.A, T, Follow);
            Check_Pattern (R.B, T, Follow => True);
            declare
               A, B : Id_Vectors.Vector;
            begin
               Bound_Names (R.A, A);
               Bound_Names (R.B, B);
               for X of A loop
                  if not B.Contains (X) then
                     Error (R.B, "the following pattern does not bind '"
                            & Idents.Image (Idents.Ident (X)) & "'");
                  end if;
               end loop;
            end;

         when N_Pat_Lit =>
            Transparent;
            Literal (P);

         when N_Pat_Range =>
            Transparent;
            Literal (R.A);
            Literal (R.B);
            if Is_Float (T)
              and then (Float_Key (Get (R.A).A) > Float_Key (Get (R.B).A)
                        or else (not R.Flags (F_Closed)
                                 and then Float_Key (Get (R.A).A)
                                          = Float_Key (Get (R.B).A)))
            then
               Error (P, "this range pattern matches no value");
            elsif Is_Int (T)
              and then (Int_Value (Get (R.A).A) > Int_Value (Get (R.B).A)
                        or else (not R.Flags (F_Closed)
                                 and then Int_Value (Get (R.A).A)
                                          = Int_Value (Get (R.B).A)))
            then
               Error (P, "this range pattern matches no value");
            end if;

         when N_Pat_Wild =>
            --  선언한 어느 변형도 덮지 않는 값 (§4.11.1)
            Transparent;
            if R.Name /= Idents.No_Ident then
               Unimplemented (P, "wild patterns that bind the cells of the"
                              & " matched object (§4.11.1)");
            elsif Kind (T) /= Ty_Error
              and then not (Kind (T) = Ty_Composite and then Is_Variant (T))
            then
               Error (P, "the matched type of a wild pattern shall be a"
                      & " variant type, not " & Quote (T));
            elsif Kind (T) = Ty_Composite
              and then ((for some V of Info (T).Variants => V.Wild)
                        or else KSA.Disc_Type (T) = Void
                        or else To_Big_Integer
                                  (Natural (Info (T).Variants.Length))
                                >= To_Big_Integer (2)
                                     ** (8 * Get (KSA.Disc_Type (T)).Cells))
            then
               Error (P, "this wild pattern matches no value: every"
                      & " discriminant value of " & Quote (T)
                      & " is covered by a declared variant");
            end if;

         when N_Pat_Slice | N_Pat_String =>
            --  slice 패턴과 문자열 리터럴 패턴 (§7.4.2): 배열, 또는 slice
            --  참조의 referent (모든 길이의 배열)
            if Kind (T) /= Ty_Slice then
               Transparent;
            elsif Get (T).Ref_Tribe = Unmanaged then
               Require_Airside (P, "matching through an unmanaged"
                                & " reference");
            end if;
            declare
               ET    : Type_Id := Error_Type;
               Fixed : Integer := -1;
               Count : Natural := 0;
               Rests : Natural := 0;
            begin
               if Kind (T) = Ty_Array then
                  ET := Get (T).Target;
                  Fixed := Get (T).Length;
               elsif Kind (T) = Ty_Slice then
                  ET := Get (T).Target;
               elsif Kind (T) /= Ty_Error then
                  Error (P, "a slice pattern needs an array matched type,"
                         & " found " & Quote (T));
               end if;
               if R.Kind = N_Pat_String then
                  Count := Length (R.Text);
                  if Kind (ET) /= Ty_Error and then ET /= Builtin ("ui1") then
                     Error (P, "a string literal pattern needs 'ui1' elements,"
                            & " found " & Quote (ET));
                  end if;
               else
                  for I in 1 .. R.List.Count loop
                     if Kind (Item (R.List, I)) = N_Pat_Rest then
                        Rests := Rests + 1;
                        if Rests > 1 then
                           Error (Item (R.List, I), "a slice pattern has at"
                                  & " most one '...'");
                        end if;
                     else
                        Count := Count + 1;
                        Check_Pattern (Item (R.List, I), ET, Follow);
                     end if;
                  end loop;
               end if;
               if Fixed >= 0
                 and then ((Rests = 0 and then Count /= Fixed)
                           or else Count > Fixed)
               then
                  Error (P, "this slice pattern matches no value of "
                         & Quote (T));
               end if;
            end;

         when N_Pat_Anon =>
            Transparent;
            if Kind (T) = Ty_Error then
               null;
            elsif Kind (T) /= Ty_Anon then
               Error (P, "an anonymous struct pattern needs an anonymous"
                      & " struct type, found " & Quote (T));
            elsif R.List.Count /= Natural (Get (T).Params.Length) then
               Error (P, "the pattern lists" & R.List.Count'Image
                      & " fields, the type has"
                      & Get (T).Params.Length'Image);
            else
               for I in 1 .. R.List.Count loop
                  Check_Pattern (Item (R.List, I), Get (T).Params (I),
                                 Follow);
               end loop;
            end if;

         when N_Pat_Composite =>
            Transparent;
            declare
               V       : Value_Target := Resolve_Value (P);
               Variant : Natural := 0;
            begin
               if Kind (T) = Ty_Error then
                  return;
               end if;
               if Kind (T) = Ty_Composite and then Info (T).Destruct /= 0
                 and then (R.List.Count > 0 or else R.Flags (F_Braces))
               then
                  Error (P, "a destructuring pattern shall not be applied to"
                         & " a value of " & Quote (T) & ", which declares"
                         & " with destruct");
               end if;
               case V.Kind is
                  when V_None =>
                     Set_Type (P, Error_Type);
                     return;
                  when V_Type =>
                     if V.Ty /= No_Type and then Instance_Of (T, V.Ty) then
                        V.Ty := T;
                     end if;
                     if V.Ty /= T then
                        Error (P, "the path of a composite pattern shall"
                               & " denote the matched type " & Quote (T)
                               & " or a variant of it");
                        return;
                     end if;
                  when V_Variant =>
                     if V.Ty = No_Type and then Kind (T) = Ty_Verdict then
                        V.Ty := T;
                     end if;
                     if V.Ty /= No_Type and then Instance_Of (T, V.Ty) then
                        V.Ty := T;
                     end if;
                     if V.Ty /= T then
                        Error (P, "the path of a composite pattern shall"
                               & " denote the matched type " & Quote (T)
                               & " or a variant of it");
                        return;
                     end if;
                     Variant := V.Variant;
                  when others =>
                     Error (P, "expected a type or a variant");
                     return;
               end case;
               Nodes (Positive (P)).Sym := Variant;
               if not R.Flags (F_Braces) then
                  null;  --  경로만: 그 타입이나 변형의 모든 값
               elsif Is_Variant (T) and then Variant = 0 then
                  Error (P, "a variant type has no fields to destructure");
               else
                  declare
                     Fields : constant Field_Vectors.Vector :=
                       Ctor_Fields (T, Variant);
                     Form   : constant Form_Kind := Ctor_Form (T, Variant);
                     Seen   : array (1 .. Natural (Fields.Length) + 1)
                       of Boolean := [others => False];
                  begin
                     if R.Flags (F_Named) then
                        if Form /= Named_Form then
                           Error (P, "named-field destructuring of a type"
                                  & " or variant not in named-field form");
                           return;
                        end if;
                        for I in 1 .. R.List.Count loop
                           declare
                              F     : constant Node_Id := Item (R.List, I);
                              FR    : constant Node := Get (F);
                              Index : Natural := 0;
                           begin
                              for J in 1 .. Natural (Fields.Length) loop
                                 if Fields (J).Name = FR.Name then
                                    Index := J;
                                 end if;
                              end loop;
                              if Index = 0 then
                                 Error (F, "no field '"
                                        & Idents.Image (FR.Name) & "'");
                              elsif Seen (Index) then
                                 Error (F, "field '" & Idents.Image (FR.Name)
                                        & "' is named twice");
                              else
                                 Seen (Index) := True;
                                 Nodes (Positive (F)).Index := Index;
                                 Set_Type (F, Fields (Index).Ty);
                                 if FR.Flags (F_Bind) then
                                    Bind_Name
                                      (F, (if FR.Name2 /= Idents.No_Ident
                                           then FR.Name2 else FR.Name),
                                       Fields (Index).Ty,
                                       FR.Flags (F_Mut), Follow);
                                 elsif FR.Flags (F_Mut)
                                   or else FR.Name2 /= Idents.No_Ident
                                 then
                                    Error (F, "this field pattern binds no"
                                           & " name");
                                 end if;
                                 if FR.P /= No_Node then
                                    Check_Pattern (FR.P, Fields (Index).Ty,
                                                   Follow);
                                 end if;
                              end if;
                           end;
                        end loop;
                        if not R.Flags (F_Ellipsis) then
                           for J in 1 .. Natural (Fields.Length) loop
                              if not Seen (J) and then not Fields (J).Pad then
                                 Error (P, "field '"
                                        & Idents.Image (Fields (J).Name)
                                        & "' is not named and the pattern"
                                        & " does not end with '...'");
                              end if;
                           end loop;
                        end if;
                     else
                        if Form = Named_Form and then R.List.Count > 0 then
                           Error (P, "a type or variant in named-field form"
                                  & " is destructured by field names");
                           return;
                        elsif R.List.Count /= Natural (Fields.Length) then
                           Error (P, "the pattern lists" & R.List.Count'Image
                                  & " fields, the type or variant has"
                                  & Fields.Length'Image);
                           return;
                        end if;
                        for I in 1 .. R.List.Count loop
                           Check_Pattern (Item (R.List, I), Fields (I).Ty,
                                          Follow);
                        end loop;
                     end if;
                  end;
               end if;
            end;

         when others =>
            Error (P, "expected a pattern");
      end case;
      Set_Type (P, T);
   end Check_Pattern;

   ---------------------------------------------------------------------
   --  망라성과 쓸모 (§4.11.4, §7.4.1): 행렬 위의 쓸모 판정

   --  Pk_Slice: slice 참조의 referent에 맞추는 slice 패턴. Args는 앞쪽 A개와
   --  뒤쪽 B개, Ctor = 1이면 '...'가 있다.
   type Pat_Kind is (Pk_Any, Pk_Ctor, Pk_Ints, Pk_Alt, Pk_Slice);
   type Pat_Rec is record
      Kind   : Pat_Kind := Pk_Any;
      Ctor   : Natural := 0;
      Args   : Id_Vectors.Vector;
      Lo, Hi : Big_Integer := 0;
      A, B   : Natural := 0;
   end record;
   package Pat_Vectors is new Ada.Containers.Vectors (Positive, Pat_Rec);
   Pats : Pat_Vectors.Vector;

   function New_Pat (R : Pat_Rec) return Node_Id is
   begin
      Pats.Append (R);
      return Node_Id (Pats.Last_Index);
   end New_Pat;

   Any_Pat : Node_Id := No_Node;

   function Base_Type (T : Type_Id) return Type_Id is
     (if T /= No_Type and then Kind (T) = Ty_Ref then Get (T).Target else T);

   --  부동소수점 열은 전순서 키의 구간으로 나눈다 (§5.4.3)
   function Int_Min (T : Type_Id) return Big_Integer is
     (if Is_Float (T) then To_Big_Integer (0)
      elsif Get (T).Signed
      then -(To_Big_Integer (2) ** (8 * Get (T).Cells - 1))
      else To_Big_Integer (0));
   function Int_Max (T : Type_Id) return Big_Integer is
     (if Is_Float (T) then To_Big_Integer (2) ** (8 * Get (T).Cells) - 1
      elsif Get (T).Signed
      then To_Big_Integer (2) ** (8 * Get (T).Cells - 1) - 1
      else To_Big_Integer (2) ** (8 * Get (T).Cells) - 1);

   --  타입의 생성자 수 (0이면 생성자로 나누지 않는다). 변형 타입에
   --  암묵의 wild 변형이 있으면 그것이 마지막 생성자다.
   function Ctor_Count (T : Type_Id) return Natural is
   begin
      case Kind (T) is
         when Ty_Verdict =>
            return 2;
         when Ty_Anon | Ty_Array =>
            return 1;
         when Ty_Composite =>
            if not Is_Variant (T) then
               return 1;
            end if;
            declare
               C : constant Composite_Info := Info (T);
               D : constant Type_Id := KSA.Disc_Type (T);
            begin
               if (for some V of C.Variants => V.Wild) or else D = Void then
                  return Natural (C.Variants.Length);
               elsif To_Big_Integer (Natural (C.Variants.Length))
                       >= To_Big_Integer (2) ** (8 * Get (D).Cells)
               then
                  return Natural (C.Variants.Length);
               end if;
               return Natural (C.Variants.Length) + 1;
            end;
         when others =>
            return 0;
      end case;
   end Ctor_Count;

   function Arg_Types (T : Type_Id; C : Natural) return Type_Vectors.Vector is
      R : Type_Vectors.Vector;
   begin
      if Kind (T) = Ty_Composite and then Is_Variant (T)
        and then C > Natural (Info (T).Variants.Length)
      then
         return R;  --  암묵의 wild 변형: 필드가 없다
      elsif Kind (T) = Ty_Array then
         R.Append (Get (T).Target, Ada.Containers.Count_Type (Get (T).Length));
         return R;
      end if;
      for F of Ctor_Fields (T, (if Is_Variant (T) or else Kind (T) = Ty_Verdict
                                then C else 0))
      loop
         R.Append (F.Ty);
      end loop;
      return R;
   end Arg_Types;

   --  AST 패턴을 쓸모 판정의 패턴으로
   function To_Pat (P : Node_Id) return Node_Id is
      R : constant Node := Get (P);
      T : constant Type_Id := Type_Id (R.Ty);
   begin
      case R.Kind is
         when N_Pat_Wild =>
            --  implicit wild 변형: 선언한 변형 다음의 생성자. 선언한 wild
            --  변형이 있으면 어느 생성자에도 없는 값이라 쓸모가 없다.
            declare
               BT : constant Type_Id :=
                 (if Kind (T) = Ty_Ref then Get (T).Target else T);
            begin
               if Kind (BT) = Ty_Composite and then Is_Variant (BT) then
                  return New_Pat ((Kind => Pk_Ctor,
                                   Ctor => Natural (Info (BT).Variants.Length)
                                           + 1,
                                   others => <>));
               end if;
               return Any_Pat;
            end;
         when N_Pat_Ident | N_Pat_Ignore =>
            return Any_Pat;
         when N_Pat_Bind =>
            return To_Pat (R.P);
         when N_Pat_Or =>
            return New_Pat ((Kind => Pk_Alt, A => Natural (To_Pat (R.A)),
                             B => Natural (To_Pat (R.B)), others => <>));
         when N_Pat_Lit =>
            declare
               V : constant Big_Integer :=
                 (if Is_Float (Type_Of (R.A)) then Float_Key (R.A)
                  else Int_Value (R.A));
            begin
               return New_Pat ((Kind => Pk_Ints, Lo => V, Hi => V,
                                others => <>));
            end;
         when N_Pat_Range =>
            declare
               Lo : constant Big_Integer :=
                 (if Is_Float (Type_Of (Get (R.A).A))
                  then Float_Key (Get (R.A).A) else Int_Value (Get (R.A).A));
               Hi : constant Big_Integer :=
                 (if Is_Float (Type_Of (Get (R.B).A))
                  then Float_Key (Get (R.B).A) else Int_Value (Get (R.B).A));
            begin
               return New_Pat ((Kind => Pk_Ints, Lo => Lo,
                                Hi => (if R.Flags (F_Closed) then Hi
                                       else Hi - 1),
                                others => <>));
            end;
         when N_Pat_Slice | N_Pat_String =>
            declare
               Pre, Suf : Id_Vectors.Vector;
               Has_Rest : Boolean := False;
               Rec      : Pat_Rec;
            begin
               if R.Kind = N_Pat_String then
                  for C of To_String (R.Text) loop
                     Pre.Append (New_Pat ((Kind => Pk_Ints,
                                           Lo => To_Big_Integer
                                                   (Character'Pos (C)),
                                           Hi => To_Big_Integer
                                                   (Character'Pos (C)),
                                           others => <>)));
                  end loop;
               else
                  for I in 1 .. R.List.Count loop
                     if Kind (Item (R.List, I)) = N_Pat_Rest then
                        Has_Rest := True;
                     elsif Has_Rest then
                        Suf.Append (To_Pat (Item (R.List, I)));
                     else
                        Pre.Append (To_Pat (Item (R.List, I)));
                     end if;
                  end loop;
               end if;
               if Kind (T) = Ty_Array then
                  --  길이가 정해졌다: 생성자 하나
                  Rec := (Kind => Pk_Ctor, Ctor => 1, others => <>);
                  Rec.Args := Pre;
                  for I in 1 .. Get (T).Length - Natural (Pre.Length)
                                - Natural (Suf.Length)
                  loop
                     Rec.Args.Append (Any_Pat);
                  end loop;
                  Rec.Args.Append_Vector (Suf);
                  return New_Pat (Rec);
               end if;
               Rec := (Kind => Pk_Slice, Ctor => (if Has_Rest then 1 else 0),
                       A => Natural (Pre.Length), B => Natural (Suf.Length),
                       others => <>);
               Rec.Args := Pre;
               Rec.Args.Append_Vector (Suf);
               return New_Pat (Rec);
            end;
         when N_Pat_Anon | N_Pat_Composite =>
            declare
               C    : constant Natural :=
                 (if R.Kind = N_Pat_Composite and then R.Sym /= 0 then R.Sym
                  else 1);
               Rec  : Pat_Rec := (Kind => Pk_Ctor, Ctor => C, others => <>);
               N    : constant Natural := Natural (Arg_Types (T, C).Length);
            begin
               if R.Kind = N_Pat_Composite and then Is_Variant (T)
                 and then R.Sym = 0
               then
                  return Any_Pat;  --  경로가 타입 자체
               end if;
               for I in 1 .. N loop
                  Rec.Args.Append (Any_Pat);
               end loop;
               if R.Flags (F_Named) then
                  for I in 1 .. R.List.Count loop
                     declare
                        F : constant Node := Get (Item (R.List, I));
                     begin
                        if F.Index in 1 .. N and then F.P /= No_Node
                        then
                           Rec.Args.Replace_Element
                             (F.Index, To_Pat (F.P));
                        end if;
                     end;
                  end loop;
               elsif R.Flags (F_Braces) or else R.Kind = N_Pat_Anon then
                  for I in 1 .. Natural'Min (N, R.List.Count) loop
                     Rec.Args.Replace_Element (I, To_Pat (Item (R.List, I)));
                  end loop;
               end if;
               return New_Pat (Rec);
            end;
         when others =>
            return Any_Pat;
      end case;
   end To_Pat;

   package Row_Vectors is new Ada.Containers.Vectors
     (Positive, Id_Vectors.Vector, Id_Vectors."=");

   function P (X : Node_Id) return Pat_Rec is (Pats (Positive (X)));

   function Tail (V : Id_Vectors.Vector) return Id_Vectors.Vector is
      R : Id_Vectors.Vector;
   begin
      for I in 2 .. Natural (V.Length) loop
         R.Append (V (I));
      end loop;
      return R;
   end Tail;

   function Tail (V : Type_Vectors.Vector) return Type_Vectors.Vector is
      R : Type_Vectors.Vector;
   begin
      for I in 2 .. Natural (V.Length) loop
         R.Append (V (I));
      end loop;
      return R;
   end Tail;

   --  행의 머리 or-pattern을 펼친다
   function Expand (M : Row_Vectors.Vector) return Row_Vectors.Vector is
      R : Row_Vectors.Vector;
      Work : Row_Vectors.Vector := M;
   begin
      while not Work.Is_Empty loop
         declare
            Row : constant Id_Vectors.Vector := Work.First_Element;
         begin
            Work.Delete_First;
            if not Row.Is_Empty and then P (Row (1)).Kind = Pk_Alt then
               declare
                  A : Id_Vectors.Vector := Row;
                  B : Id_Vectors.Vector := Row;
               begin
                  A.Replace_Element (1, Node_Id (P (Row (1)).A));
                  B.Replace_Element (1, Node_Id (P (Row (1)).B));
                  Work.Prepend (B);
                  Work.Prepend (A);
               end;
            else
               R.Append (Row);
            end if;
         end;
      end loop;
      return R;
   end Expand;

   --  생성자 C로 특수화
   function Specialize (M : Row_Vectors.Vector; C : Natural; Arity : Natural)
                        return Row_Vectors.Vector
   is
      R : Row_Vectors.Vector;
   begin
      for Row of Expand (M) loop
         declare
            H : constant Pat_Rec := P (Row (1));
            New_Row : Id_Vectors.Vector;
         begin
            if H.Kind = Pk_Any then
               for I in 1 .. Arity loop
                  New_Row.Append (Any_Pat);
               end loop;
               New_Row.Append_Vector (Tail (Row));
               R.Append (New_Row);
            elsif H.Kind = Pk_Ctor and then H.Ctor = C then
               New_Row := H.Args;
               New_Row.Append_Vector (Tail (Row));
               R.Append (New_Row);
            end if;
         end;
      end loop;
      return R;
   end Specialize;

   --  정수 구간 [Lo, Hi]로 특수화 (머리가 그 구간을 덮는 행만)
   function Specialize_Ints (M : Row_Vectors.Vector; Lo, Hi : Big_Integer)
                             return Row_Vectors.Vector
   is
      R : Row_Vectors.Vector;
   begin
      for Row of Expand (M) loop
         declare
            H : constant Pat_Rec := P (Row (1));
         begin
            if H.Kind = Pk_Any
              or else (H.Kind = Pk_Ints and then H.Lo <= Lo
                       and then Hi <= H.Hi)
            then
               R.Append (Tail (Row));
            end if;
         end;
      end loop;
      return R;
   end Specialize_Ints;

   function Default (M : Row_Vectors.Vector) return Row_Vectors.Vector is
      R : Row_Vectors.Vector;
   begin
      for Row of Expand (M) loop
         if P (Row (1)).Kind = Pk_Any then
            R.Append (Tail (Row));
         end if;
      end loop;
      return R;
   end Default;

   package Big_Sets is new Ada.Containers.Ordered_Sets (Big_Integer);

   --  slice 패턴 X가 길이 L을 덮는가, 그리고 길이 L로 펼친 원소 패턴들
   function Slice_Covers (X : Pat_Rec; L : Natural) return Boolean is
     (case X.Kind is
        when Pk_Any   => True,
        when Pk_Slice =>
          (if X.Ctor = 1 then L >= X.A + X.B else L = X.A),
        when others   => False);

   function Slice_Expand (X : Pat_Rec; L : Natural) return Id_Vectors.Vector
   is
      R : Id_Vectors.Vector;
   begin
      if X.Kind = Pk_Any then
         R.Append (Any_Pat, Ada.Containers.Count_Type (L));
         return R;
      end if;
      for I in 1 .. X.A loop
         R.Append (X.Args (I));
      end loop;
      for I in 1 .. L - X.A - X.B loop
         R.Append (Any_Pat);
      end loop;
      for I in 1 .. X.B loop
         R.Append (X.Args (X.A + I));
      end loop;
      return R;
   end Slice_Expand;

   --  Q가 M의 어느 행도 덮지 않는 값을 덮는가 (Maranget의 U)
   function Useful (M : Row_Vectors.Vector; Q : Id_Vectors.Vector;
                    Ts : Type_Vectors.Vector) return Boolean
   is
   begin
      if Q.Is_Empty then
         return M.Is_Empty;
      end if;
      declare
         H   : constant Pat_Rec := P (Q (1));
         T   : constant Type_Id := Base_Type (Ts (1));
         Rest_Q : constant Id_Vectors.Vector := Tail (Q);
         Rest_T : constant Type_Vectors.Vector := Tail (Ts);
         Rows : constant Row_Vectors.Vector := Expand (M);
      begin
         if Kind (T) = Ty_Slice and then H.Kind in Pk_Any | Pk_Slice then
            --  길이마다 생성자 하나. 어느 패턴의 길이보다 긴 길이 하나가
            --  그보다 긴 모든 길이를 대표한다.
            declare
               Lmax : Natural := (if H.Kind = Pk_Slice then H.A + H.B else 0);
               ET   : constant Type_Id := Get (T).Target;
            begin
               for Row of Rows loop
                  if P (Row (1)).Kind = Pk_Slice then
                     Lmax := Natural'Max (Lmax, P (Row (1)).A + P (Row (1)).B);
                  end if;
               end loop;
               for L in 0 .. Lmax + 1 loop
                  if Slice_Covers (H, L) then
                     declare
                        Spec : Row_Vectors.Vector;
                        Q2   : Id_Vectors.Vector := Slice_Expand (H, L);
                        Ts2  : Type_Vectors.Vector;
                     begin
                        for Row of Rows loop
                           if Slice_Covers (P (Row (1)), L) then
                              declare
                                 New_Row : Id_Vectors.Vector :=
                                   Slice_Expand (P (Row (1)), L);
                              begin
                                 New_Row.Append_Vector (Tail (Row));
                                 Spec.Append (New_Row);
                              end;
                           end if;
                        end loop;
                        Q2.Append_Vector (Rest_Q);
                        Ts2.Append (ET, Ada.Containers.Count_Type (L));
                        Ts2.Append_Vector (Rest_T);
                        if Useful (Spec, Q2, Ts2) then
                           return True;
                        end if;
                     end;
                  end if;
               end loop;
               return False;
            end;
         end if;
         case H.Kind is
            when Pk_Slice =>
               return False;   --  위에서 다룬다
            when Pk_Alt =>
               declare
                  A : Id_Vectors.Vector := Q;
                  B : Id_Vectors.Vector := Q;
               begin
                  A.Replace_Element (1, Node_Id (H.A));
                  B.Replace_Element (1, Node_Id (H.B));
                  return Useful (M, A, Ts) or else Useful (M, B, Ts);
               end;
            when Pk_Ctor =>
               declare
                  Args : Type_Vectors.Vector := Arg_Types (T, H.Ctor);
                  Q2   : Id_Vectors.Vector := H.Args;
               begin
                  Args.Append_Vector (Rest_T);
                  Q2.Append_Vector (Rest_Q);
                  return Useful (Specialize (Rows, H.Ctor,
                                             Natural (H.Args.Length)),
                                 Q2, Args);
               end;
            when Pk_Ints | Pk_Any =>
               if Is_Int (T) or else Is_Float (T) then
                  --  구간의 경계로 나눈 기본 구간마다
                  declare
                     Lo : constant Big_Integer :=
                       (if H.Kind = Pk_Ints then H.Lo else Int_Min (T));
                     Hi : constant Big_Integer :=
                       (if H.Kind = Pk_Ints then H.Hi else Int_Max (T));
                     Cuts : Big_Sets.Set;
                  begin
                     Cuts.Include (Lo);
                     for Row of Rows loop
                        declare
                           X : constant Pat_Rec := P (Row (1));
                        begin
                           if X.Kind = Pk_Ints then
                              if X.Lo > Lo and then X.Lo <= Hi then
                                 Cuts.Include (X.Lo);
                              end if;
                              if X.Hi + 1 > Lo and then X.Hi + 1 <= Hi then
                                 Cuts.Include (X.Hi + 1);
                              end if;
                           end if;
                        end;
                     end loop;
                     declare
                        Points : Big_Sets.Set := Cuts;
                        Prev   : Big_Integer := Points.First_Element;
                     begin
                        Points.Delete_First;
                        Points.Include (Hi + 1);
                        for Next of Points loop
                           if Useful (Specialize_Ints (Rows, Prev, Next - 1),
                                      Rest_Q, Rest_T)
                           then
                              return True;
                           end if;
                           Prev := Next;
                        end loop;
                     end;
                     return False;
                  end;
               elsif Ctor_Count (T) = 0 then
                  return Useful (Default (Rows), Rest_Q, Rest_T);
               else
                  --  머리 열의 생성자가 모두 나오면 생성자마다, 아니면
                  --  기본 행렬로
                  declare
                     Present : array (1 .. Ctor_Count (T)) of Boolean :=
                       [others => False];
                  begin
                     for Row of Rows loop
                        if P (Row (1)).Kind = Pk_Ctor
                          and then P (Row (1)).Ctor in Present'Range
                        then
                           Present (P (Row (1)).Ctor) := True;
                        end if;
                     end loop;
                     if (for all X of Present => X) then
                        for C in Present'Range loop
                           declare
                              Args : Type_Vectors.Vector :=
                                Arg_Types (T, C);
                              Q2   : Id_Vectors.Vector;
                              N    : constant Natural :=
                                Natural (Args.Length);
                           begin
                              for I in 1 .. N loop
                                 Q2.Append (Any_Pat);
                              end loop;
                              Q2.Append_Vector (Rest_Q);
                              Args.Append_Vector (Rest_T);
                              if Useful (Specialize (Rows, C, N), Q2, Args)
                              then
                                 return True;
                              end if;
                           end;
                        end loop;
                        return False;
                     end if;
                     return Useful (Default (Rows), Rest_Q, Rest_T);
                  end;
               end if;
         end case;
      end;
   end Useful;

   --  Ps(패턴 노드들)를 앞에서부터 쌓아 각 패턴이 쓸모 있는지와 모두가
   --  망라하는지 본다
   procedure Check_Coverage
     (Ps : Id_Vectors.Vector; Covers : Id_Vectors.Vector; T : Type_Id;
      Useless : out Id_Vectors.Vector; Exhaustive : out Boolean)
   is
      M  : Row_Vectors.Vector;
      Ts : constant Type_Vectors.Vector := Type_Vectors.To_Vector (T, 1);
   begin
      Pats.Clear;
      Any_Pat := New_Pat ((Kind => Pk_Any, others => <>));
      Useless.Clear;
      for I in 1 .. Natural (Ps.Length) loop
         declare
            Q : constant Id_Vectors.Vector :=
              Id_Vectors.To_Vector (To_Pat (Ps (I)), 1);
         begin
            if not Useful (M, Q, Ts) then
               Useless.Append (Ps (I));
            end if;
            if Covers.Contains (Ps (I)) then
               M.Append (Q);
            end if;
         end;
      end loop;
      Exhaustive := not Useful (M, Id_Vectors.To_Vector (Any_Pat, 1), Ts);
   end Check_Coverage;

   function Irrefutable (P : Node_Id; T : Type_Id) return Boolean is
      Useless    : Id_Vectors.Vector;
      Exhaustive : Boolean;
   begin
      Check_Coverage (Id_Vectors.To_Vector (P, 1),
                      Id_Vectors.To_Vector (P, 1), T, Useless, Exhaustive);
      return Exhaustive;
   end Irrefutable;

   --  주석 T 아래 초기식 E를 검사한다. 부분 타입이면 E가 채운 타입.
   function Check_Annotated (E : Node_Id; T : Type_Id) return Type_Id is
   begin
      if not Is_Partial (T) then
         Check_Against (E, T);
         return T;
      end if;
      declare
         V : constant Type_Id := Check_Expr (E, T);
      begin
         if Kind (V) = Ty_Error then
            return V;
         elsif not Fills (T, V) then
            Error (E, "expected " & Quote (T) & ", found " & Quote (V));
            return Error_Type;
         end if;
         return V;
      end;
   end Check_Annotated;

   --  패턴이 식별자 하나가 아닌 let (§4.3)
   --  패턴의 바인딩이 아직 비어 있다: 첫 저장이 초기화다 (§4.3)
   procedure Mark_Deferred (P : Node_Id) is
   begin
      if P = No_Node then
         return;
      end if;
      declare
         R : constant Node := Get (P);
      begin
         if R.Kind in N_Pat_Ident | N_Pat_Bind | N_Pat_Field
           and then R.Sym /= 0
           and then Symbols.Get (Symbol_Id (R.Sym)).Kind = Sym_Local
         then
            Symbols.Table (R.Sym).Deferred := True;
         end if;
         Mark_Deferred (R.P);
         for I in 1 .. R.List.Count loop
            Mark_Deferred (Item (R.List, I));
         end loop;
      end;
   end Mark_Deferred;

   --  초기식 없는 let의 정합 타입 (§5.12)
   function Matched_Type (P : Node_Id) return Type_Id is
      R : constant Node := Get (P);
   begin
      case R.Kind is
         when N_Pat_Composite =>
            declare
               V : constant Value_Target := Resolve_Value (P);
            begin
               case V.Kind is
                  when V_Type | V_Variant =>
                     if V.Ty = No_Type then
                        Error (P, "the generic arguments of this path are"
                               & " needed here (§5.12)");
                        return Error_Type;
                     end if;
                     return V.Ty;
                  when others =>
                     Error (P, "this path names no type or variant");
                     return Error_Type;
               end case;
            end;
         when N_Pat_Anon =>
            declare
               Fields : Type_Vectors.Vector;
            begin
               for I in 1 .. R.List.Count loop
                  Fields.Append (Matched_Type (Item (R.List, I)));
                  if Kind (Fields.Last_Element) = Ty_Error then
                     return Error_Type;
                  end if;
               end loop;
               return Anon (Fields);
            end;
         when others =>
            Error (P, "a let without an initializer whose pattern is not a"
                   & " composite or anonymous struct pattern needs a type"
                   & " annotation (§5.12)");
            return Error_Type;
      end case;
   end Matched_Type;

   procedure Check_Let_Pattern (N : Node_Id) is
      R  : constant Node := Get (N);
      F0 : constant Natural := Diagnostics.Failures;
      T  : Type_Id;
   begin
      if R.B = No_Node then
         --  미룬 초기화 (§4.3, §5.12): 정합 타입은 주석, 아니면 패턴의
         --  꼴이 정한다. 바인딩은 그 부분의 타입을 얻고 비어 있다.
         T := (if R.A /= No_Node and then Annotation (R.A) /= No_Type
               then Annotation (R.A) else Matched_Type (R.P));
         if Kind (T) = Ty_Error then
            return;
         end if;
         Check_Pattern (R.P, T, Follow => False);
         Set_Type (N, T);
         Mark_Deferred (R.P);
         if Diagnostics.Failures = F0 and then not Irrefutable (R.P, T) then
            Error (N, "a let without an initializer needs an irrefutable"
                   & " pattern");
         end if;
         return;
      elsif R.A /= No_Node and then Annotation (R.A) /= No_Type then
         T := Check_Annotated (R.B, Annotation (R.A));
      else
         T := Check_Expr (R.B, No_Type);
      end if;
      --  else 갈래는 패턴의 바인딩을 보지 못한다
      if R.C /= No_Node then
         Names.Push_Scope;
         if R.D /= No_Node then
            Check_Pattern (R.D, T, Follow => False);
         end if;
         declare
            Ignored : constant Type_Id := Check_Expr (R.C, No_Type);
         begin
            if not Diverges (R.C) then
               Error (R.C, "the else branch of a let shall be a jump or a"
                      & " diverging expression");
            end if;
         end;
         Names.Pop_Scope;
      end if;
      Check_Pattern (R.P, T, Follow => False);
      Set_Type (N, T);
      if Kind (T) /= Ty_Error and then Diagnostics.Failures = F0 then
         if Irrefutable (R.P, T) then
            if R.C /= No_Node then
               Error (R.C, "an irrefutable let shall have no else clause");
            end if;
         elsif R.C = No_Node then
            Error (N, "a let with a refutable pattern needs an else"
                   & " clause");
         end if;
      end if;
   end Check_Let_Pattern;

   procedure Check_Let (N : Node_Id) is
      R    : constant Node := Get (N);
      T    : Type_Id;
      Sym  : Symbol;
   begin
      if R.P /= No_Node then
         Check_Let_Pattern (N);
         return;
      elsif R.C /= No_Node then
         Error (R.C, "an irrefutable let shall have no else clause");
      end if;
      if R.B = No_Node then
         --  지연 초기화 (§4.3)
         if R.A = No_Node or else Annotation (R.A) = No_Type
           or else Is_Partial (Annotation (R.A))
         then
            --  타입은 뒤따르는 대입에서 정해진다 (§5.12)
            declare
               Rep : constant Node_Id := Group_Of (N);
               Literals, Synthesized : Natural := 0;
            begin
               for A of Assigns loop
                  if Group_Of (A.Target) = Rep and then not A.Excluded then
                     if Undetermined (Get (A.Assign).B) then
                        Literals := Literals + 1;
                     elsif Kind (Get (A.Assign).B)
                           not in N_Return | N_Break | N_Continue
                     then
                        --  발산식은 공통 타입에서 빠진다
                        Synthesized := Synthesized + 1;
                     end if;
                  end if;
               end loop;
               if Group_Types.Contains (Rep) then
                  T := Group_Types (Rep);  --  group이 이미 타입을 얻었다
               elsif Synthesized > 0 then
                  T := No_Type;
               elsif Literals > 0 then
                  T := Saddr;
               else
                  T := Void;
               end if;
               if T /= No_Type then
                  Group_Types.Include (Rep, T);
               end if;
            end;
         else
            T := Resolve_Type (R.A);
         end if;
      elsif R.A /= No_Node and then Annotation (R.A) /= No_Type then
         T := Check_Annotated (R.B, Annotation (R.A));
      elsif Undetermined (R.B) then
         --  이용 지점이 타입을 정한다 (§5.12)
         T := No_Type;
      else
         T := Check_Expr (R.B, No_Type);
         if Kind (T) in Ty_Void | Ty_Never then
            Error (N, "a binding cannot hold " & Quote (T));
         end if;
      end if;
      if Names.Clash (R.Name) /= No_Symbol then
         Names.Report_Clash (R.Pos, R.Name);
      end if;
      Sym.Kind := Sym_Local;
      Sym.Name := R.Name;
      Sym.Pos := R.Pos;
      Sym.Ty := Natural (T);
      Sym.Decl := Natural (N);
      Sym.Mutable := R.Flags (F_Mut);
      Sym.Deferred := R.B = No_Node;
      if R.B = No_Node and then R.A /= No_Node
        and then Annotation (R.A) /= No_Type
        and then Is_Partial (Annotation (R.A))
      then
         --  부분 주석: 대입이 정하는 타입이 그 꼴을 채워야 한다 (§5.12)
         Partial_Lets.Include (N, Annotation (R.A));
      end if;
      Nodes (Positive (N)).Sym := Natural (Add (Sym));
      Nodes (Positive (N)).Ty := Natural (T);
      Names.Declare_Local (R.Name, Symbol_Id (Get (N).Sym));
      if T = No_Type and then R.B /= No_Node then
         Literal_Bindings.Include (Get (N).Sym, (R.B, others => <>));
      end if;
   end Check_Let;

   function Find_Loop (N : Node_Id) return Node_Id is
      Label : constant Idents.Ident := Get (N).Name;
   begin
      for I in reverse Loops.First_Index .. Loops.Last_Index loop
         if Label = Idents.No_Ident or else Loops (I).Label = Label then
            return Loops (I).Node;
         end if;
      end loop;
      if Label = Idents.No_Ident then
         Error (N, "'" & Spelling (if Get (N).Kind = N_Break then K_Break
                                   else K_Continue)
                & "' outside a loop");
      elsif (for some H of Heads => H = Label) then
         Error (N, "a '" & Spelling (if Get (N).Kind = N_Break then K_Break
                                     else K_Continue)
                & "' shall appear within the body of the loop it targets");
      else
         Error (N, "unknown label '" & Idents.Image (Label) & "'");
      end if;
      return No_Node;
   end Find_Loop;

   procedure Check_Condition (N : Node_Id) is
      T : constant Type_Id := Check_Expr (N, No_Type);
   begin
      if Kind (T) not in Ty_Error | Ty_Never and then not Is_Contract (T)
      then
         Error (N, "a condition shall be of a contract type, found "
                & Quote (T));
      end if;
   end Check_Condition;

   --  공급한 값을 공통 타입에 더한다 (§7.7, §7.8)
   procedure Supply (Target : Node_Id; T : Type_Id; At_N : Node_Id) is
   begin
      Nodes (Positive (Target)).Flags (F_Target) := True;
      if Kind (T) in Ty_Never | Ty_Error then
         return;
      elsif not Supplies.Contains (Target) then
         Supplies.Insert (Target, T);
      elsif Supplies (Target) /= T
        and then Kind (Supplies (Target)) /= Ty_Error
      then
         Error (At_N, "expected " & Quote (Supplies (Target)) & ", found "
                & Quote (T));
         Supplies.Replace (Target, Error_Type);
      end if;
   end Supply;

   --  가지 값의 공통 타입: 발산하는 쪽은 빼고 본다
   function Common (A, B : Type_Id; At_N : Node_Id) return Type_Id is
   begin
      if Kind (A) in Ty_Never | Ty_Error then
         return (if Kind (A) = Ty_Error then A else B);
      elsif Kind (B) in Ty_Never | Ty_Error then
         return (if Kind (B) = Ty_Error then B else A);
      elsif A /= B then
         Error (At_N, "expected " & Quote (A) & ", found " & Quote (B));
         return Error_Type;
      end if;
      return A;
   end Common;

   function Supplied (Target : Node_Id) return Type_Id is
     (if Supplies.Contains (Target) then Supplies (Target) else Never);

   function Check_Expr_1 (N : Node_Id; Expected : Type_Id) return Type_Id;

   --  부분 타입은 배열 구성에만 기대 타입으로 준다 (§5.12)
   function Check_Expr (N : Node_Id; Expected : Type_Id) return Type_Id is
     (Check_Expr_1
        (N, (if Expected = No_Type or else not Is_Partial (Expected)
             then Expected
             elsif Kind (N) in N_Array_Con | N_Repeat
               and then Kind (Expected) = Ty_Array
               and then not Is_Partial (Get (Expected).Target)
             then Expected else No_Type)));

   --  배열 길이: 번역 시점 상수인 정수 리터럴 (§5.7, §6.2.5)
   function Array_Length (E : Node_Id) return Integer is
   begin
      Check_Against (E, Uaddr);
      if Kind (Type_Of (E)) = Ty_Error then
         return -1;
      elsif Int_Value (E) > To_Big_Integer (Integer'Last - 1) then
         Error (E, "array length out of range");
         return -1;
      end if;
      return To_Integer (Int_Value (E));
   end Array_Length;

   --  inline instruct 블록 (§6.12): 제약의 꼴과 피연산자를 검사한다
   function Instruct_Operand_Type (T : Type_Id) return Boolean is
     (Kind (T) = Ty_Error
      or else (Kind (T) = Ty_Int and then Get (T).Cells <= 8)
      or else (Kind (T) = Ty_Ref and then Kind (Get (T).Target) /= Ty_Dyn)
      or else Kind (T) = Ty_Fn);

   procedure Check_Instruct (N : Node_Id) is
      R     : constant Node := Get (N);
      Text  : constant String := To_String (R.Text);
      Mode  : Character := ' ';   --  N 이름, P 차례, M mill
      Names_Seen : Unbounded_String;
      Positional : Natural := 0;
      Taken_Index : array (0 .. 63) of Boolean := [others => False];
      Next_Seq : Natural := 0;
      Inline_I : Natural := 0;
      Values   : Unbounded_String;   --  '(expr)의 값들, 쉼표로
   begin
      if Idents.Image (R.Name) /= "global" then
         Require_Airside (N, "an inline instruct block");
      end if;
      for I in 1 .. R.List.Count loop
         declare
            It   : constant Node_Id := Item (R.List, I);
            IR   : constant Node := Get (It);
            Word : constant String := Idents.Image (IR.Name);
            Tg   : constant String := To_String (IR.Text);
            M    : constant Character :=
              (if Word = "clobber" then ' '
               elsif Tg'Length > 1 and then Tg (Tg'First) = '''
               then (if Tg (Tg'First + 1) in '0' .. '9' | '?' then 'P'
                     else 'N')
               else 'M');
         begin
            if M /= ' ' then
               if Mode = ' ' then
                  Mode := M;
               elsif Mode /= M then
                  Error (It, "the entries of a constraint clause shall use"
                         & " the same operand-targeting mode");
               end if;
               if M = 'P' then
                  if Tg (Tg'First + 1) = '?' then
                     --  '?: 'N이 쓰지 않은 가장 낮은 색인 (아래에서 다시 센다)
                     null;
                  else
                     declare
                        K : constant Natural :=
                          Natural'Value (Tg (Tg'First + 1 .. Tg'Last));
                     begin
                        if K > 63 or else Taken_Index (K) then
                           Error (It, "this positional target is repeated");
                        else
                           Taken_Index (K) := True;
                        end if;
                     end;
                  end if;
                  Positional := Positional + 1;
               elsif M = 'N' then
                  if Index (Names_Seen, " " & Tg & " ") > 0 then
                     Error (It, "the operand target " & Tg
                            & " is repeated");
                  end if;
                  Append (Names_Seen, " " & Tg & " ");
               else
                  if Index (Names_Seen, " " & Tg & " ") > 0 then
                     Error (It, "the mill identifier " & Tg
                            & " is repeated");
                  end if;
                  Append (Names_Seen, " " & Tg & " ");
               end if;
            end if;
            if IR.A /= No_Node then
               declare
                  T : constant Type_Id := Check_Expr (IR.A, No_Type);
               begin
                  if not Instruct_Operand_Type (T) then
                     Unimplemented (IR.A, "instruct operands of type "
                                    & Quote (T) & " (§6.12)");
                  end if;
               end;
            end if;
            if IR.B /= No_Node then
               declare
                  S : constant Symbol_Id :=
                    Names.Lookup (Get (Item (Get (Get (IR.B).A).List, 1))
                                    .Name);
               begin
                  if S = No_Symbol
                    or else Symbols.Get (S).Kind not in Sym_Local
                    or else not Symbols.Get (S).Mutable
                  then
                     Error (IR.B, "the binding after '->' shall be a"
                            & " multi-assignment binding");
                  else
                     Nodes (Positive (IR.B)).Sym := Natural (S);
                     Set_Type (IR.B, Type_Id (Symbols.Get (S).Ty));
                     if Kind (Type_Id (Symbols.Get (S).Ty)) in Ty_Ref | Ty_Fn
                     then
                        --  chain rules가 따라갈 수 없는 참조
                        Unimplemented (IR.B, "instruct outputs of reference"
                                       & " or subroutine pointer types");
                     end if;
                     if not Instruct_Operand_Type
                              (Type_Id (Symbols.Get (S).Ty))
                     then
                        Unimplemented (IR.B, "instruct operands of type "
                                       & Quote (Type_Id (Symbols.Get (S).Ty))
                                       & " (§6.12)");
                     end if;
                  end if;
               end;
            end if;
         end;
      end loop;
      --  명령 텍스트의 Kurt operand (§6.12)
      declare
         J : Natural := Text'First;
      begin
         while J <= Text'Last loop
            if Text (J) = '\' then
               if J = Text'Last
                 or else Text (J + 1) not in '\' | ''' | '{' | '}'
               then
                  Error (N, "an instruction text escape shall be \\, \',"
                         & " \{, or \}");
               end if;
               J := J + 2;
            elsif Text (J) = '''
              and then (J = Text'First
                        or else not (Text (J - 1) in 'a' .. 'z' | 'A' .. 'Z'
                                     | '0' .. '9' | '_'))
            then
               declare
                  K : Natural := J + 1;
               begin
                  if K <= Text'Last and then Text (K) = '(' then
                     --  '(expr): 번역 시점의 정수 값을 텍스트에 (§6.12)
                     declare
                        Depth : Natural := 0;
                     begin
                        loop
                           exit when K > Text'Last;
                           if Text (K) = '(' then
                              Depth := Depth + 1;
                           elsif Text (K) = ')' then
                              Depth := Depth - 1;
                              exit when Depth = 0;
                           end if;
                           K := K + 1;
                        end loop;
                        K := K + 1;
                        Inline_I := Inline_I + 1;
                        if R.C /= No_Node
                          and then Inline_I <= Get (R.C).List.Count
                        then
                           declare
                              E  : constant Node_Id :=
                                Item (Get (R.C).List, Inline_I);
                              ET : constant Type_Id := Check_Expr (E, No_Type);
                              V  : Big_Integer;
                           begin
                              if Kind (ET) /= Ty_Error and then not Is_Int (ET)
                              then
                                 Error (E, "an inline expression operand"
                                        & " needs an integer value (§6.12)");
                              elsif Kind (ET) /= Ty_Error and then Fold (E, V)
                              then
                                 Append (Values, To_String (V) & ",");
                              end if;
                           end;
                        end if;
                     end;
                  elsif K <= Text'Last and then Text (K) = '?' then
                     if Mode /= 'P' then
                        Error (N, "'? takes a positional constraint, and"
                               & " this constraint clause has none");
                     end if;
                     Next_Seq := Next_Seq + 1;
                     K := K + 1;
                  else
                     while K <= Text'Last
                       and then Text (K) in 'a' .. 'z' | 'A' .. 'Z'
                                          | '0' .. '9' | '_'
                     loop
                        K := K + 1;
                     end loop;
                     declare
                        Op : constant String := Text (J .. K - 1);
                     begin
                        if Op'Length = 1 then
                           Error (N, "a Kurt operand shall be 'name, 'N,"
                                  & " '?, or '(expr)");
                        elsif Op (Op'First + 1) in '0' .. '9' then
                           if Mode /= 'P'
                             or else Natural'Value
                                       (Op (Op'First + 1 .. Op'Last))
                                     >= Positional
                           then
                              Error (N, Op & " names no positional"
                                     & " constraint");
                           end if;
                        elsif Mode /= 'N'
                          or else Index (Names_Seen, " " & Op & " ") = 0
                        then
                           Error (N, Op & " names no named constraint");
                        end if;
                     end;
                  end if;
                  J := K;
               end;
            else
               J := J + 1;
            end if;
         end loop;
         if Mode = 'P' and then Next_Seq > Positional then
            Error (N, "a '? takes no positional constraint");
         end if;
         if R.C /= No_Node then
            Nodes (Positive (R.C)).Text := Values;
         end if;
      end;
   end Check_Instruct;

   function Check_Expr_1 (N : Node_Id; Expected : Type_Id) return Type_Id is
      R : constant Node := Get (N);
      T : Type_Id := Void;
   begin
      case R.Kind is
         when N_Trap =>
            T := Trap_Type;   --  §7.10

         when N_Extract | N_Propagate =>
            --  contract e else[.f] X  ≡  if e -> v then v else[.f] X
            --  (§7.2.3). e?는 X가 return (실패 변형).{ f }인 것 (§6.3.4).
            declare
               V : constant Idents.Ident := Idents.Intern ("contract payload");
               F : constant Idents.Ident := Idents.Intern ("contract failure");
               E : constant Node_Id := R.A;
               ST : Type_Id;
               X  : Node := Get (N);
            begin
               if R.Kind = N_Propagate then
                  if not Is_Contract (Fn_Ret) then
                     Error (N, "'?' shall appear only where the enclosing"
                            & " subroutine returns a contract type");
                     ST := Check_Expr (E, No_Type);
                     T := Error_Type;
                     goto Done;
                  end if;
                  declare
                     Ret  : Node;
                     Con  : Node;
                     Fail : constant Positive :=
                       (if Kind (Fn_Ret) = Ty_Verdict then 2
                        else 3 - Success_Variant (Fn_Ret));
                  begin
                     Con.Kind := N_Construct;
                     Con.Pos := R.Pos;
                     Con.Sym := Fail;
                     Con.Ty := Natural (Fn_Ret);
                     Con.List := Make_List
                       (Id_Vectors.To_Vector (Fresh_Name (F, N), 1));
                     Ret.Kind := N_Return;
                     Ret.Pos := R.Pos;
                     Ret.A := Add (Con);
                     X.C := Add (Ret);
                     X.D := Fresh_Pat (F, N);
                  end;
               end if;
               X.Kind := N_If;
               X.P := Fresh_Pat (V, N);
               X.B := Fresh_Name (V, N);
               Nodes (Positive (N)) := X;
               T := Check_Expr (N, Expected);
               ST := Type_Of (E);
               if R.Kind = N_Propagate and then Is_Contract (ST)
                 and then Payload (ST, False) /= Payload (Fn_Ret, False)
               then
                  Error (N, "the failure payload "
                         & Quote (Payload (ST, False)) & " of the operand"
                         & " shall be that of the return type, "
                         & Quote (Payload (Fn_Ret, False)));
               end if;
            end;
            <<Done>>

         when N_Fence =>
            T := Void;   --  §8.4.2

         when N_Cas =>
            --  target >.< expected then new (§8.6)
            declare
               TT : constant Type_Id := Check_Expr (R.A, No_Type);
               RT : Type_Id := Error_Type;
            begin
               if Kind (TT) = Ty_Ref and then Get (TT).Mods.Atomic
                 and then Get (TT).Mods.Mut
               then
                  RT := Get (TT).Target;
                  if Get (TT).Ref_Tribe = Unmanaged then
                     Require_Airside (N, "a compare-and-swap through an"
                                      & " unmanaged reference");
                  end if;
               elsif Kind (TT) /= Ty_Error then
                  Error (R.A, "the target of a compare-and-swap shall be an"
                         & " atomic reference carrying 'mut', not "
                         & Quote (TT));
               end if;
               Check_Against (R.B, RT);
               Check_Against (R.C, RT);
               if Kind (RT) = Ty_Error then
                  T := Error_Type;
               elsif not (if Kind (RT) = Ty_Param
                          then Get (RT).Bound_Transact
                          else Atomic_Layout (RT))
               then
                  Error (N, "the referent type of a compare-and-swap shall"
                         & " satisfy 'transact'");
                  T := Error_Type;
               elsif Has_Refs (RT) or else Is_Aggregate_Value (RT) then
                  Unimplemented (N, "compare-and-swap of " & Quote (RT)
                                 & " (§8.6)");
                  T := Error_Type;
               else
                  T := Verdict (RT, RT);
               end if;
            end;

         when N_Instruct =>
            Check_Instruct (N);
            T := Void;

         when N_Const_Block =>
            --  번역 시점에 평가하는 블록: 그 값은 express로 (§6.11, §7.8)
            T := Check_Expr (R.A, Expected);
            if Kind (T) not in Ty_Error | Ty_Never then
               Add_Root (N, T);
            end if;

         when N_Eval_Cond =>
            --  두 갈래의 공통 타입 (§6.11)
            declare
               TB : Type_Id := Check_Expr (R.B, Expected);
               TC : Type_Id := (if R.C = No_Node then Void
                                else Check_Expr (R.C, Expected));
            begin
               if Kind (R.B) = N_Block and then Diverges (R.B) then
                  TB := Never;
               end if;
               if R.C /= No_Node and then Kind (R.C) = N_Block
                 and then Diverges (R.C)
               then
                  TC := Never;
               end if;
               T := Common (TB, TC, (if R.C = No_Node then N else R.C));
            end;

         when N_Array_Con | N_Repeat =>
            declare
               Elem_E : constant Type_Id :=
                 (if Expected /= No_Type and then Kind (Expected) = Ty_Array
                  then Get (Expected).Target else No_Type);
               Elem   : Type_Id := No_Type;
               Len    : Integer;
               Len_P  : Type_Id := No_Type;   --  의존 매개변수 길이
            begin
               if R.Kind = N_Repeat
                 and then (Kind (R.B) /= N_Int_Lit
                           or else Get (R.B).A /= No_Node)
               then
                  --  번역 시점에 접히는 식, 또는 의존 매개변수 (§6.2.5, §6.11)
                  declare
                     L : constant Type_Id := Dep_Value (R.B, Uaddr);
                  begin
                     if Kind (L) = Ty_Error then
                        Len := -1;
                     elsif Kind (L) = Ty_Param then
                        Len_P := L;
                        Len := 0;
                     elsif Get (L).Value < 0
                       or else Get (L).Value > Long_Long_Integer (Integer'Last)
                     then
                        Error (R.B, "array length out of range");
                        Len := -1;
                     else
                        Len := Natural (Get (L).Value);
                     end if;
                  end;
                  Elem := Check_Expr (R.A, Elem_E);
                  if Kind (Elem) /= Ty_Error and then not Is_Copyable (Elem)
                  then
                     Error (N, "a repeat construction shall have a copyable"
                            & " element type, not " & Quote (Elem));
                     Elem := Error_Type;
                  end if;
               elsif R.Kind = N_Repeat then
                  Len := Array_Length (R.B);
                  Elem := Check_Expr (R.A, Elem_E);
                  if Kind (Elem) /= Ty_Error and then not Is_Copyable (Elem)
                  then
                     Error (N, "a repeat construction shall have a copyable"
                            & " element type, not " & Quote (Elem));
                     Elem := Error_Type;
                  end if;
               else
                  Len := R.List.Count;
                  --  공통 타입: 정해진 원소가 먼저 정한다 (§5.12)
                  for I in 1 .. R.List.Count loop
                     if not Undetermined (Item (R.List, I)) then
                        Elem := Check_Expr (Item (R.List, I), Elem_E);
                        exit;
                     end if;
                  end loop;
                  if Elem = No_Type and then R.List.Count > 0 then
                     Elem := Check_Expr (Item (R.List, 1), Elem_E);
                  end if;
                  for I in 1 .. R.List.Count loop
                     if Get (Item (R.List, I)).Ty = 0 then
                        Check_Against (Item (R.List, I), Elem);
                     end if;
                  end loop;
                  if R.List.Count = 0 then
                     if Elem_E = No_Type then
                        Error (N, "the element type of this empty array"
                               & " construction cannot be determined");
                        Elem := Error_Type;
                     else
                        Elem := Elem_E;
                     end if;
                  end if;
               end if;
               T := (if Len < 0 or else Kind (Elem) = Ty_Error
                     then Error_Type
                     elsif Len_P /= No_Type then Array_Of_Param (Elem, Len_P)
                     else Array_Of (Elem, Len));
            end;
         when N_Int_Lit =>
            T := Check_Int_Literal (N, Expected);
         when N_Char_Lit =>
            if Length (R.Text) /= 1 then
               Error (N, "a character literal shall denote one cell");
            end if;
            T := Int (False, 1);
         when N_Float_Lit =>
            T := Check_Float_Literal (N, Expected);
         when N_String_Lit =>
            T := Ref (Array_Of (Int (False, 1), Length (R.Text)), Shared);
         when N_Name =>
            declare
               V : constant Value_Target := Resolve_Value (N);
            begin
               case V.Kind is
                  when V_None =>
                     T := Error_Type;
                  when V_Type | V_Variant =>
                     --  타입이나 변형을 가리키는 경로는 구성식이다 (§6.2.3)
                     Nodes (Positive (N)).Kind := N_Construct;
                     T := Check_Construct (N, Expected);
                  when V_Symbol =>
                     case Symbols.Get (V.Sym).Kind is
                        when Sym_Static =>
                           if Symbols.Get (V.Sym).Imported then
                              --  §10.5: #extern의 permanent object
                              Require_Airside
                                (N, "naming a permanent object declared in"
                                 & " an #extern block");
                           end if;
                           if Symbols.Get (V.Sym).Ty = 0 then
                              --  아직 검사하지 않은 static·const
                              Check_Static
                                (Node_Id (Symbols.Get (V.Sym).Decl));
                           end if;
                           T := Type_Id (Symbols.Get (V.Sym).Ty);
                           if Qual_Selves.Contains (N)
                             and then Method_Owner.Contains (Natural (V.Sym))
                           then
                              T := Substitute
                                (T, Type_Vectors.To_Vector
                                      (Protocols (Method_Owner
                                                    (Natural (V.Sym))).Self,
                                       1),
                                 Type_Vectors.To_Vector (Qual_Selves (N), 1));
                           end if;
                           if Symbols.Get (V.Sym).Mutable then
                              Require_Airside
                                (N, "an access to a multi-assignment static"
                                 & " binding");
                           end if;
                        when Sym_Dep =>
                           --  의존 매개변수: 그 값 (§4.10)
                           Nodes (Positive (N)).Sym := Natural (V.Sym);
                           T := Type_Id (Symbols.Get (V.Sym).Ty);
                        when Sym_Local | Sym_Param =>
                           T := Type_Id (Symbols.Get (V.Sym).Ty);
                           if Literal_Bindings.Contains (Natural (V.Sym)) then
                              if Expected /= No_Type
                                and then Numeric (Expected)
                              then
                                 Resolve_Literal (Natural (V.Sym), Expected,
                                                  By_Default => False);
                              else
                                 declare
                                    Init : constant Node_Id :=
                                      Literal_Bindings (Natural (V.Sym)).Init;
                                    D    : constant Type_Id :=
                                      Literal_Default (Init);
                                 begin
                                    Resolve_Literal (Natural (V.Sym), D,
                                                     By_Default => True);
                                 end;
                              end if;
                           elsif Defaulted.Contains (Node_Id (V.Sym))
                             and then Expected /= No_Type
                             and then Is_Int (Expected)
                             and then Expected
                                      /= Type_Id (Symbols.Get (V.Sym).Ty)
                           then
                              Unimplemented
                                (N, "a use site that determines the type of"
                                 & " a binding already used without an"
                                 & " expected type (§5.12)");
                              T := Error_Type;
                           end if;
                           if T /= Error_Type then
                              --  정해졌다면 그 타입
                              T := Type_Id (Symbols.Get (V.Sym).Ty);
                           end if;
                           if Is_Pending (V.Sym) then
                              Unimplemented
                                (N, "a use of a binding before an"
                                 & " assignment determines its type"
                                 & " (§5.12)");
                              T := Error_Type;
                           end if;
                        when Sym_Fn =>
                           --  서브루틴을 가리키는 값 (§5.10)
                           T := Type_Id (Symbols.Get (V.Sym).Ty);
                           Nodes (Positive (N)).Sym := Natural (V.Sym);
                           if not Get (T).Generics.Is_Empty then
                              if Is_Protocol_Method (V.Sym)
                                or else Impl_Targets.Contains
                                          (Natural (V.Sym))
                                or else Blanket_Item_Syms.Contains
                                          (Natural (V.Sym))
                              then
                                 Error (N, "a subroutine whose lowered"
                                        & " signature carries selftype or"
                                        & " the parameters of an enclosing"
                                        & " declaration appears only as the"
                                        & " leading expression of an"
                                        & " invocation (§5.10)");
                                 T := Error_Type;
                              elsif Get (N).A /= No_Node
                                and then Get (Item (Get (Get (N).A).List,
                                                    Get (Get (N).A).List
                                                      .Count)).List.Count > 0
                              then
                                 Error (N, "a generic subroutine with generic"
                                        & " arguments appears only as the"
                                        & " leading expression of an"
                                        & " invocation (§5.10)");
                                 T := Error_Type;
                              else
                                 --  제네릭 서브루틴의 값: lowered 진입점
                                 T := Canonical_Fn (T);
                                 Lowered_Values.Include (Natural (V.Sym));
                              end if;
                           end if;
                        when Sym_Namespace | Sym_Type | Sym_Protocol =>
                           Error (N, "a namespace is not a value");
                           T := Error_Type;
                     end case;
               end case;
            end;
         when N_Construct =>
            if R.A = No_Node and then R.Ty /= 0 then
               --  '?'가 만든 실패 변형 (§6.3.4): 타입과 변형이 정해졌다
               T := Type_Id (R.Ty);
               for I in 1 .. R.List.Count loop
                  --  실패 갈래의 바인딩: 맞지 않으면 '?'가 따로 알린다
                  declare
                     Ignored : constant Type_Id :=
                       Check_Expr (Item (R.List, I), No_Type);
                  begin
                     null;
                  end;
               end loop;
            else
               T := Check_Construct (N, Expected);
            end if;
         when N_Wild_Construct =>
            T := Check_Wild (N);
         when N_Unwritten =>
            --  타입은 검사로만 정해진다 (§6.2.7)
            Require_Airside (N, "unwritten");
            if Expected = No_Type then
               Error (N, "unwritten takes its type from its context alone");
               T := Error_Type;
            else
               T := Expected;
            end if;
         when N_Anon =>
            declare
               Fields : Type_Vectors.Vector;
               Hint   : constant Type_Vectors.Vector :=
                 (if Kind (Expected) = Ty_Anon
                  and then Natural (Get (Expected).Params.Length)
                           = R.List.Count
                  then Get (Expected).Params else Type_Vectors.Empty_Vector);
            begin
               for I in 1 .. R.List.Count loop
                  Fields.Append
                    (Check_Expr (Item (R.List, I),
                                 (if Hint.Is_Empty then No_Type
                                  else Hint (I))));
               end loop;
               T := Anon (Fields);
            end;
         when N_Call =>
            T := Check_Call (N);
         when N_Unary =>
            T := Check_Unary (N, Expected);
         when N_Binary =>
            T := Check_Binary (N, Expected);
         when N_Assign =>
            T := Check_Assign (N);
         when N_Cast =>
            T := Check_Cast (N, Expected);
         when N_Intrinsic =>
            T := Check_Intrinsic (N);
         when N_Field =>
            T := Check_Field (N);

         when N_Block =>
            Targets.Append (Loop_Entry'(N, R.Name, Expected, True));
            Names.Push_Scope;
            Declare_Block_Locals (N);
            Alias_Blocks.Append (N);
            for I in 1 .. R.List.Count loop
               declare
                  Item_N : constant Node_Id := Item (R.List, I);
               begin
                  if Kind (Item_N) = N_Let then
                     Check_Let (Item_N);
                  else
                     declare
                        Ignored : constant Type_Id :=
                          Check_Expr (Item_N, No_Type);
                     begin
                        null;
                     end;
                  end if;
               end;
            end loop;
            for I in 1 .. R.List.Count loop
               if Kind (Item (R.List, I)) = N_Let
                 and then Get (Item (R.List, I)).Sym /= 0
               then
                  Settle_Pending (Symbol_Id (Get (Item (R.List, I)).Sym));
                  if Literal_Bindings.Contains (Get (Item (R.List, I)).Sym)
                  then
                     --  기대 타입을 주는 이용 지점이 없었다: 기본 타입
                     declare
                        S    : constant Natural := Get (Item (R.List, I)).Sym;
                        Init : constant Node_Id := Literal_Bindings (S).Init;
                        D    : constant Type_Id := Literal_Default (Init);
                     begin
                        Resolve_Literal (S, D, By_Default => True);
                     end;
                  end if;
               end if;
            end loop;
            Alias_Blocks.Delete_Last;
            Names.Pop_Scope;
            Targets.Delete_Last;
            if Supplies.Contains (N) then
               --  express가 겨눈 블록: 공급한 값과 끝에서 내는 void의 공통
               --  타입 (§7.8)
               T := Supplies (N);
               if not (for some I in 1 .. R.List.Count =>
                         Diverges (Item (R.List, I)))
                 and then T /= Void and then Kind (T) /= Ty_Error
               then
                  Error (N, "the end of this block is reachable and yields"
                         & " 'void', but an express supplies " & Quote (T));
                  T := Error_Type;
               end if;
            end if;

         when N_Airside =>
            Airside_Depth := Airside_Depth + 1;
            T := Check_Expr (R.A, No_Type);
            Airside_Depth := Airside_Depth - 1;

         when N_If =>
            declare
               Scrut : Type_Id;

               --  갈래 하나를 그 패턴의 바인딩과 함께 검사한다
               function Arm (E : Node_Id; Pat : Node_Id; Success : Boolean;
                             Want : Type_Id) return Type_Id
               is
                  Result : Type_Id := Void;
               begin
                  Names.Push_Scope;
                  if Pat /= No_Node then
                     Check_Pattern
                       (Pat,
                        (if Kind (Scrut) = Ty_Error then Error_Type
                         elsif R.Flags (F_Let) then Scrut
                         else Payload (Scrut, Success)),
                        Follow => False);
                  end if;
                  if E /= No_Node then
                     Result := Check_Expr (E, Want);
                     if Kind (E) = N_Block and then Diverges (E) then
                        --  끝에 닿지 않는 갈래는 값을 내지 않는다 (§7.8)
                        Result := Never;
                     end if;
                  end if;
                  Names.Pop_Scope;
                  return Result;
               end Arm;
            begin
               if R.Flags (F_Let) then
                  Scrut := Check_Expr (R.A, No_Type);
               else
                  Check_Condition (R.A);
                  Scrut := Type_Of (R.A);
                  if Kind (Scrut) /= Ty_Error and then not Is_Contract (Scrut)
                  then
                     Scrut := Error_Type;
                  end if;
               end if;
               if R.Name /= Idents.No_Ident then
                  Targets.Append (Loop_Entry'(N, R.Name, Expected, False));
               end if;
               if Kind (R.B) = N_Block then
                  declare
                     TB : constant Type_Id := Arm (R.B, R.P, True, Expected);
                     TC : constant Type_Id :=
                       (if R.C = No_Node then Void
                        else Arm (R.C, R.D, False,
                                  (if Kind (TB) = Ty_Never then Expected
                                   else TB)));
                  begin
                     T := Common (TB, TC, (if R.C = No_Node then N else R.C));
                  end;
               else
                  declare
                     TB : constant Type_Id := Arm (R.B, R.P, True, Expected);
                     TC : constant Type_Id :=
                       Arm (R.C, R.D, False,
                            (if Kind (TB) = Ty_Never then Expected else TB));
                  begin
                     T := (if Kind (TB) = Ty_Never then TC else TB);
                     if TB /= TC and then Kind (TB) not in Ty_Never | Ty_Error
                       and then Kind (TC) not in Ty_Never | Ty_Error
                     then
                        Error (R.C, "expected " & Quote (TB) & ", found "
                               & Quote (TC));
                     end if;
                  end;
               end if;
               if R.Name /= Idents.No_Ident then
                  Targets.Delete_Last;
                  T := Common (T, Supplied (N), N);
               end if;
            end;

         when N_While | N_Loop =>
            Names.Push_Scope;
            if R.Kind = N_While then
               --  조건식은 이 루프의 본문이 아니다 (§7.7)
               Heads.Append (R.Name);
               if R.Flags (F_Let) then
                  T := Check_Expr (R.A, No_Type);
                  Heads.Delete_Last;
                  Check_Pattern (R.P, T, Follow => False);
               else
                  Check_Condition (R.A);
                  Heads.Delete_Last;
                  if R.P /= No_Node then
                     T := Type_Of (R.A);
                     Check_Pattern
                       (R.P, (if Is_Contract (T) then Payload (T, True)
                              else Error_Type), Follow => False);
                  end if;
               end if;
            end if;
            Loops.Append (Loop_Entry'(N, R.Name, Expected, False));
            T := Check_Expr ((if R.Kind = N_While then R.B else R.A),
                             No_Type);
            if R.Kind = N_While and then R.List.Count > 0 then
               --  continuation (§7.5.1)
               T := Check_Expr (Item (R.List, 1), No_Type);
            end if;
            Loops.Delete_Last;
            Names.Pop_Scope;
            if R.Kind = N_Loop then
               --  break가 공급한 값의 공통 타입 (§7.7)
               T := (if Get (N).Sym = 0 then Never
                     elsif Supplies.Contains (N) then Supplies (N)
                     else Void);
            else
               declare
                  ST : constant Type_Id := Type_Of (R.A);
                  TE : Type_Id := Void;
               begin
                  if R.C /= No_Node then
                     --  else 갈래: 실패 쪽 페이로드나 맞지 않은 값을 묶는다
                     Names.Push_Scope;
                     if R.D /= No_Node then
                        Check_Pattern
                          (R.D,
                           (if Kind (ST) = Ty_Error then Error_Type
                            elsif R.Flags (F_Let) then ST
                            elsif Is_Contract (ST) then Payload (ST, False)
                            else Error_Type), Follow => False);
                     end if;
                     TE := Check_Expr
                       (R.C, (if Supplies.Contains (N) then Supplies (N)
                              else Expected));
                     Names.Pop_Scope;
                  elsif Supplies.Contains (N) and then Supplies (N) /= Void
                  then
                     Error (N, "a while that a break with a value targets"
                            & " shall have an else branch");
                     TE := Error_Type;
                  end if;
                  T := Common (Supplied (N), TE, N);
                  if Kind (T) = Ty_Never then
                     T := Void;
                  end if;
               end;
            end if;

         when N_Match =>
            if R.Name /= Idents.No_Ident then
               Targets.Append (Loop_Entry'(N, R.Name, Expected, False));
            end if;
            declare
               F0      : constant Natural := Diagnostics.Failures;
               ST      : constant Type_Id := Check_Expr (R.A, No_Type);
               Ps      : Id_Vectors.Vector;
               Covers  : Id_Vectors.Vector;
               Result  : Type_Id := No_Type;
               Useless : Id_Vectors.Vector;
               Exhaustive : Boolean;
            begin
               for I in 1 .. R.List.Count loop
                  declare
                     Alt : constant Node_Id := Item (R.List, I);
                     AR  : constant Node := Get (Alt);
                     BT  : Type_Id;
                  begin
                     Names.Push_Scope;
                     Check_Pattern (AR.P, ST, Follow => False);
                     if AR.A /= No_Node then
                        declare
                           Syms : AST.Id_Vectors.Vector;
                        begin
                           Bound_Syms (AR.P, Syms);
                           Filter_Syms.Append_Vector (Syms);
                           Check_Condition (AR.A);
                           Filter_Syms.Set_Length
                             (Filter_Syms.Length - Syms.Length);
                        end;
                     else
                        Covers.Append (AR.P);
                     end if;
                     BT := Check_Expr
                       (AR.B, (if Result /= No_Type then Result
                               else Expected));
                     if Kind (AR.B) = N_Block and then Diverges (AR.B) then
                        BT := Never;
                     end if;
                     Names.Pop_Scope;
                     Set_Type (Alt, BT);
                     if Kind (BT) in Ty_Never | Ty_Error then
                        null;
                     elsif Result = No_Type then
                        Result := BT;
                     elsif BT /= Result then
                        Error (AR.B, "expected " & Quote (Result)
                               & ", found " & Quote (BT));
                     end if;
                     Ps.Append (AR.P);
                  end;
               end loop;
               if Kind (ST) /= Ty_Error and then Diagnostics.Failures = F0
               then
                  Check_Coverage (Ps, Covers, ST, Useless, Exhaustive);
                  for U of Useless loop
                     Error (U, "this alternative matches no value that the"
                            & " preceding alternatives do not cover");
                  end loop;
                  if not Exhaustive then
                     Error (N, "this match is not exhaustive");
                  end if;
               end if;
               T := (if Result /= No_Type then Result
                     elsif R.List.Count > 0 then Never else Void);
            end;
            if R.Name /= Idents.No_Ident then
               Targets.Delete_Last;
               T := Common (T, Supplied (N), N);
            end if;

         when N_Break | N_Continue =>
            declare
               Target : constant Node_Id := Find_Loop (N);
               Want   : Type_Id := No_Type;
            begin
               Nodes (Positive (N)).Sym := Natural (Target);
               if R.Kind = N_Break and then Target /= No_Node then
                  --  loop가 끝날 수 있음을 표시 (Sym = 1)
                  Nodes (Positive (Target)).Sym := 1;
                  for L of Loops loop
                     if L.Node = Target then
                        Want := L.Expected;
                     end if;
                  end loop;
                  if Supplies.Contains (Target) then
                     Want := Supplies (Target);
                  end if;
                  Supply (Target,
                          (if R.A = No_Node then Void
                           else Check_Expr (R.A, Want)), N);
               elsif R.A /= No_Node then
                  T := Check_Expr (R.A, No_Type);
               end if;
            end;
            T := Never;

         when N_Express =>
            declare
               Found : Natural := 0;
            begin
               for I in reverse 1 .. Natural (Targets.Length) loop
                  if (if R.Name = Idents.No_Ident then Targets (I).Is_Block
                      else Targets (I).Label = R.Name)
                  then
                     Found := I;
                     exit;
                  end if;
               end loop;
               if Found = 0 then
                  Error (N, (if R.Name = Idents.No_Ident
                             then "'express' outside a block"
                             else "no labelled block, if, or match named '"
                                  & Idents.Image (R.Name)
                                  & "' encloses this express"));
                  T := Check_Expr (R.A, No_Type);
               elsif R.Name = Idents.No_Ident
                 and then Targets (Found).Node = Body_Block
               then
                  Error (N, "an express without a label name shall not"
                         & " target a subroutine body");
                  T := Check_Expr (R.A, No_Type);
               else
                  declare
                     Target : constant Node_Id := Targets (Found).Node;
                  begin
                     Nodes (Positive (N)).Sym := Natural (Target);
                     Supply (Target,
                             Check_Expr (R.A, (if Supplies.Contains (Target)
                                               then Supplies (Target)
                                               else Targets (Found).Expected)),
                             N);
                  end;
               end if;
            end;
            T := Never;

         when N_Return =>
            if Kind (Fn_Ret) = Ty_Never then
               Error (N, "a subroutine that returns '!' shall not return");
            elsif R.A /= No_Node then
               Check_Against (R.A, Fn_Ret);
            elsif Fn_Ret /= Void then
               Error (N, "expected a return value of type " & Quote (Fn_Ret));
            end if;
            T := Never;

         when others =>
            Error (N, "expected expression");
            T := Error_Type;
      end case;
      Set_Type (N, T);
      return T;
   end Check_Expr_1;

   ---------------------------------------------------------------------
   --  도달성 (§2.4)

   function Diverges (N : Node_Id) return Boolean is
   begin
      if N = No_Node then
         return False;
      end if;
      declare
         R : constant Node := Get (N);
      begin
         case R.Kind is
            when N_Return | N_Break | N_Continue | N_Express =>
               return True;
            when N_Loop =>
               return R.Sym = 0;
            when N_Block =>
               --  express가 겨누면 블록 뒤로 이어질 수 있다
               return not R.Flags (F_Target)
                 and then (for some I in 1 .. R.List.Count =>
                             Diverges (Item (R.List, I)));
            when N_Airside =>
               return Diverges (R.A);
            when N_Let =>
               return Diverges (R.B);
            when N_If =>
               return Diverges (R.A)
                 or else (not R.Flags (F_Target)
                          and then R.C /= No_Node and then Diverges (R.B)
                          and then Diverges (R.C));
            when N_While =>
               return Diverges (R.A);
            when N_Match =>
               --  맞출 식이 발산하거나, 모든 갈래가 발산한다 (망라성은
               --  따로 검사한다)
               return Diverges (R.A)
                 or else (not R.Flags (F_Target) and then R.List.Count > 0
                          and then (for all I in 1 .. R.List.Count =>
                                      Diverges (Get (Item (R.List, I)).B)));
            when N_Call =>
               return Kind (Type_Id (R.Ty)) = Ty_Never
                 or else (for some I in 1 .. R.List.Count =>
                            Diverges (Item (R.List, I)));
            when N_Binary =>
               return Diverges (R.A)
                 or else (R.Op not in K_And | K_Or and then Diverges (R.B));
            when N_Assign =>
               return Diverges (R.A) or else Diverges (R.B);
            when N_Unary | N_Cast | N_Field =>
               return Diverges (R.A);
            when others =>
               return False;
         end case;
      end;
   end Diverges;

   ---------------------------------------------------------------------
   --  본문 분석 (§10.2 4단계)

   --  static 선언 (§4.5): 초기식은 번역 시점에 평가한다 (§6.11)
   --  static·const 선언의 이름만 먼저 들인다: 초기식은 모든 선언 뒤에
   --  (§4.4, §4.5)
   procedure Declare_Static (N : Node_Id) is
      R     : constant Node := Get (N);
      Sym   : Symbol;
   begin
      if R.B = No_Node then
         Error (N, "a static declaration shall have an initializer; a"
                & " foreign object is declared in an #extern block (§4.5,"
                & " §10.5)");
         return;
      elsif R.Name = Idents.No_Ident then
         return;   --  static ?, const ?: 이름을 들이지 않는다 (§4.4, §4.5)
      end if;
      Sym.Kind := Sym_Static;
      Sym.Name := R.Name;
      Sym.Pos := R.Pos;
      Sym.Ty := 0;
      Sym.Decl := Natural (N);
      Sym.Mutable := R.Flags (F_Mut);
      Sym.Pub := R.Flags (F_Pub);
      --  외부 이름 (§4.2.2, §4.16)
      if R.Flags (F_Symbol) then
         Sym.Link_Name := R.Symbol_Text;
      elsif R.Flags (F_Extern) then
         Sym.Link_Name := To_Unbounded_String (Idents.Image (R.Name));
      end if;
      Nodes (Positive (N)).Sym := Natural (Add (Sym));
      Declare_Item_Name (N, R.Name, Symbol_Id (Get (N).Sym));
   end Declare_Static;

   --  초기식을 검사하고 번역 시점에 평가한다 (§6.11). 다른 static·const가
   --  이것을 읽으면 그 자리에서 먼저 검사한다.
   procedure Check_Static (N : Node_Id) is
      R     : constant Node := Get (N);
      T     : Type_Id;
      Cells : Evaluator.Byte_Vectors.Vector;
      Ok    : Boolean;
      Why   : Unbounded_String;
      What  : constant String :=
        (if R.Flags (F_Const) then "a translation-time constant"
         else "a static binding");
      Saved_Ret     : constant Type_Id := Fn_Ret;
      Saved_Airside : constant Natural := Airside_Depth;
      Saved_Body    : constant Node_Id := Body_Block;
   begin
      if R.Ty /= 0 then
         return;
      elsif In_Check.Contains (N) then
         Error (N, "the initializer of this declaration reads its own value");
         Nodes (Positive (N)).Ty := Natural (Error_Type);
         return;
      end if;
      In_Check.Include (N);
      Fn_Ret := Void;
      Airside_Depth := 0;
      Body_Block := No_Node;
      if R.A /= No_Node and then Annotation (R.A) /= No_Type then
         T := Check_Annotated (R.B, Annotation (R.A));
      elsif Const_Expected.Contains (N) then
         --  protocol이 정한 타입 (§9.3)
         T := Const_Expected (N);
         Check_Against (R.B, T);
      else
         T := Check_Expr (R.B, No_Type);
      end if;
      Fn_Ret := Saved_Ret;
      Airside_Depth := Saved_Airside;
      Body_Block := Saved_Body;
      In_Check.Exclude (N);
      if Kind (T) = Ty_Error then
         null;
      elsif Kind (T) = Ty_Never
        or else (Kind (T) = Ty_Void and then not R.Flags (F_Const))
      then
         Error (N, What & " cannot hold " & Quote (T));
      elsif Kind (T) = Ty_Void then
         --  const ?: void = const { … }: 평가만 한다 (§6.11의 예)
         Add_Root (N, T);
      elsif Has_Exclusive (T) then
         Error (N, "the type of " & What & " shall not be or have an"
                & " exclusive reference type");
      else
         Evaluator.Evaluate (R.B, T, Cells, Ok, Why);
         if not Ok and then To_String (Why) = "trap" then
            Error (N, "translation failure: this translation-time evaluation"
                   & " invokes trap (§7.10.2)");
         elsif not Ok then
            Add_Root (N, T);
         end if;
      end if;
      Nodes (Positive (N)).Ty := Natural (T);
      if R.Sym /= 0 then
         declare
            Sym : Symbol := Symbols.Get (Symbol_Id (R.Sym));
         begin
            Sym.Ty := Natural (T);
            Symbols.Table.Replace_Element (R.Sym, Sym);
         end;
      end if;
   end Check_Static;

   procedure Analyse_Fn (N : Node_Id) is
      Failures_Before : constant Natural := Diagnostics.Failures;
      R  : constant Node := Get (N);
      FT : constant Type_Rec := Get (Type_Id (Symbols.Get
                                  (Symbol_Id (R.Sym)).Ty));
   begin
      Fn_Ret := FT.Ret;
      Body_Block := R.B;
      Airside_Depth := (if R.Flags (F_Airside) then 1 else 0);
      Pending.Clear;
      Literal_Bindings.Clear;
      Defaulted.Clear;
      Collect_Untyped (R.B);
      Push_Generics (FT.Generics);
      Current_Subjects :=
        (if Fn_Subjects.Contains (N) then Fn_Subjects (N)
         else Subject_Vectors.Empty_Vector);
      Names.Push_Scope;
      --  의존 매개변수는 본문 안에서 그 값을 가리키는 이름이다 (§4.10)
      for G of FT.Generics loop
         if Is_Dep (G) then
            declare
               D : Symbol;
            begin
               D.Kind := Sym_Dep;
               D.Name := Get (G).Param_Name;
               D.Ty := Natural (Get (G).Target);
               D.Index := Natural (G);
               Names.Declare_Local (D.Name, Add (D));
            end;
         end if;
      end loop;
      for I in 1 .. R.List.Count loop
         declare
            P   : constant Node_Id := Item (R.List, I);
            PR  : constant Node := Get (P);
            Sym : Symbol;
         begin
            if Names.Clash (PR.Name) /= No_Symbol then
               Names.Report_Clash (PR.Pos, PR.Name);
            end if;
            Sym.Kind := Sym_Param;
            Sym.Name := PR.Name;
            Sym.Pos := PR.Pos;
            Sym.Ty := Natural (FT.Params.Element (I));
            Sym.Decl := Natural (P);
            Sym.Mutable := PR.Flags (F_Mut);
            Sym.Index := I;
            Nodes (Positive (P)).Sym := Natural (Add (Sym));
            Nodes (Positive (P)).Ty := Natural (FT.Params.Element (I));
            Names.Declare_Local (PR.Name, Symbol_Id (Get (P).Sym));
         end;
      end loop;
      if R.D /= No_Node then
         --  가변 바인딩 (§4.2.3): 다중 대입, 타입은 variadic을 만족한다
         declare
            P   : constant Node_Id := R.D;
            PR  : constant Node := Get (P);
            T   : constant Type_Id := Resolve_Type (PR.A);
            Sym : Symbol;
         begin
            if Kind (T) /= Ty_Error
              and then (Kind (T) /= Ty_Composite
                        or else not Info (T).Variadic_State)
            then
               Error (PR.A, "the type of a variadic binding shall satisfy"
                      & " 'variadic', and " & Quote (T) & " does not");
            elsif Kind (T) /= Ty_Error and then KSA.Size (T) /= 8 then
               --  §5.11.5: 이 기계의 가변 상태 객체는 다음 인자를 가리키는
               --  주소 하나다
               Error (PR.A, Quote (T) & " shall have the size of the"
                      & " variadic state object of this machine, 8 cells");
            end if;
            Sym.Kind := Sym_Param;
            Sym.Name := PR.Name;
            Sym.Pos := PR.Pos;
            Sym.Ty := Natural (T);
            Sym.Decl := Natural (P);
            Sym.Mutable := True;
            Nodes (Positive (P)).Sym := Natural (Add (Sym));
            Nodes (Positive (P)).Ty := Natural (T);
            Names.Declare_Local (PR.Name, Symbol_Id (Get (P).Sym));
         end;
      end if;

      declare
         Ignored : constant Type_Id := Check_Expr (R.B, No_Type);
      begin
         null;
      end;
      Flow.Check_Transfers (N);
      if Diagnostics.Failures = Failures_Before then
         Derivation.Check_Body (N);
      end if;
      if Fn_Ret /= Void and then not Diverges (R.B) then
         Diagnostics.Error
           (R.Pos, "the end of the body of '" & Idents.Image (R.Name)
            & "' is reachable, but it returns " & Quote (Fn_Ret));
      end if;
      Names.Pop_Scope;
      Pop_Generics (FT.Generics);
      Current_Subjects.Clear;
   end Analyse_Fn;

   procedure Analyse (Unit : Node_Id) is
      U : constant Node := Get (Unit);
   begin
      for I in 1 .. U.List.Count loop
         Set_Context (Item (U.List, I));
         if Kind (Item (U.List, I)) = N_Instruct then
            --  전역 instruct 블록 (§4.14)
            Check_Instruct (Item (U.List, I));
         end if;
         if Kind (Item (U.List, I)) = N_Impl then
            declare
               Imp : constant Node := Get (Item (U.List, I));
            begin
               Current_Selftype := Type_Id (Imp.Ty);
               for J in 1 .. Imp.List.Count loop
                  if Get (Item (Imp.List, J)).Sym /= 0
                    and then Kind (Item (Imp.List, J)) = N_Fn
                  then
                     Analyse_Fn (Item (Imp.List, J));
                  end if;
               end loop;
               Current_Selftype := No_Type;
            end;
         end if;
         if Kind (Item (U.List, I)) = N_Protocol
           and then Protocols.Contains (Get (Item (U.List, I)).Sym)
         then
            --  기본 protocol 서브루틴 (§9.3.2)
            declare
               Pro : constant Node := Get (Item (U.List, I));
            begin
               Current_Selftype := Protocols (Pro.Sym).Self;
               Push_Generics (Protocols (Pro.Sym).Gens);
               for J in 1 .. Pro.List.Count loop
                  if Get (Item (Pro.List, J)).B /= No_Node
                    and then Get (Item (Pro.List, J)).Sym /= 0
                    and then Kind (Item (Pro.List, J)) = N_Fn
                  then
                     Analyse_Fn (Item (Pro.List, J));
                  end if;
               end loop;
               Pop_Generics (Protocols (Pro.Sym).Gens);
               Current_Selftype := No_Type;
            end;
         end if;
         if Kind (Item (U.List, I)) = N_Fn then
            Analyse_Fn (Item (U.List, I));
         end if;
         if Kind (Item (U.List, I)) in N_Struct | N_Enum | N_Contract
           and then Get (Item (U.List, I)).Sym /= 0
         then
            --  소멸자: $mut selftype을 받는 서브루틴 (§8.8)
            declare
               T : constant Type_Id := Type_Id (Symbols.Get
                     (Symbol_Id (Get (Item (U.List, I)).Sym)).Ty);
               F : constant Natural :=
                 (if Kind (T) = Ty_Composite then Info (T).Destruct else 0);
            begin
               if F /= 0 and then not Info (T).Generics.Is_Empty then
                  --  제네릭 타입: 소멸자는 그 매개변수의 제네릭 서브루틴이고
                  --  인스턴스마다 만든다 (§8.8)
                  declare
                     G : constant Type_Vectors.Vector := Info (T).Generics;
                     S : Symbol_Id;
                  begin
                     Current_Selftype := Instantiate (T, G);
                     Push_Generics (G);
                     S := New_Fn_Symbol (Node_Id (F), False);
                     Pop_Generics (G);
                     declare
                        Sym : Symbol := Symbols.Get (S);
                        FT  : Type_Rec := Get (Type_Id (Sym.Ty));
                     begin
                        FT.Generics.Prepend_Vector (G);
                        Sym.Ty := Natural (Make (FT));
                        Symbols.Table (Positive (S)) := Sym;
                     end;
                     Nodes (F).Sym := Natural (S);
                     Analyse_Fn (Node_Id (F));
                     Current_Selftype := No_Type;
                  end;
               elsif F /= 0 then
                  Current_Selftype := T;
                  Nodes (F).Sym := Natural (New_Fn_Symbol (Node_Id (F),
                                                           False));
                  Analyse_Fn (Node_Id (F));
                  Current_Selftype := No_Type;
               end if;
            end;
         end if;
      end loop;
      Set_Context (No_Node);
   end Analyse;

end Check;
