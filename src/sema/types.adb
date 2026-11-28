with Ada.Strings.Fixed;
with Ada.Strings.Unbounded;

package body Types is

   type Natural_Array is array (Positive range <>) of Natural;

   package Rec_Vectors is new Ada.Containers.Vectors (Positive, Type_Rec);
   Table : Rec_Vectors.Vector;

   function Same (L, R : Type_Rec) return Boolean is
      use type Type_Vectors.Vector;
      use type Route_Vectors.Vector;
      use type Idents.Ident;
   begin
      if L.Kind /= R.Kind then
         return False;
      end if;
      case L.Kind is
         when Ty_Error | Ty_Void | Ty_Never | Ty_Hole =>
            return True;
         when Ty_Float =>
            return L.Exp_Bits = R.Exp_Bits and then L.Sig_Bits = R.Sig_Bits;
         when Ty_Int =>
            return L.Signed = R.Signed and then L.Cells = R.Cells
              and then L.Addr = R.Addr;
         when Ty_Ref | Ty_Slice =>
            return L.Ref_Tribe = R.Ref_Tribe and then L.Mods = R.Mods
              and then L.Target = R.Target;
         when Ty_Array =>
            return L.Target = R.Target and then L.Length = R.Length
              and then L.Length_Param = R.Length_Param;
         when Ty_Value =>
            return L.Target = R.Target and then L.Value = R.Value;
         when Ty_Verdict =>
            return L.Pass = R.Pass and then L.Fail = R.Fail;
         when Ty_Composite =>
            return L.Composite = R.Composite;
         when Ty_Anon =>
            return L.Params = R.Params;
         when Ty_Param =>
            return L.Owner = R.Owner and then L.Index = R.Index;
         when Ty_Dyn =>
            return L.Index = R.Index;
         when Ty_Fn =>
            return L.Params = R.Params and then L.Ret = R.Ret
              and then L.Generics = R.Generics
              and then L.Variadic = R.Variadic
              and then L.Airside = R.Airside
              and then L.Invocation = R.Invocation
              and then L.Default_Routes = R.Default_Routes
              and then L.Routes = R.Routes
              and then L.Subjects = R.Subjects;
      end case;
   end Same;

   function Make (R : Type_Rec) return Type_Id is
   begin
      for I in Table.First_Index .. Table.Last_Index loop
         if Same (Table (I), R) then
            return Type_Id (I);
         end if;
      end loop;
      Table.Append (R);
      return Type_Id (Table.Last_Index);
   end Make;

   function Get (T : Type_Id) return Type_Rec is (Table (Positive (T)));

   procedure Set_Param (T : Type_Id; R : Type_Rec) is
   begin
      Table (Positive (T)) := R;
   end Set_Param;

   function Kind (T : Type_Id) return Type_Kind is
     (if T = No_Type then Ty_Error else Table (Positive (T)).Kind);

   function Simple (K : Type_Kind) return Type_Id is
      R : Type_Rec;
   begin
      R.Kind := K;
      return Make (R);
   end Simple;

   function Error_Type return Type_Id is (Simple (Ty_Error));
   function Void return Type_Id is (Simple (Ty_Void));
   function Never return Type_Id is (Simple (Ty_Never));

   function Int (Signed : Boolean; Cells : Positive) return Type_Id is
      R : Type_Rec;
   begin
      R.Kind := Ty_Int;
      R.Signed := Signed;
      R.Cells := Cells;
      return Make (R);
   end Int;

   --  주소 폭은 프로그램 기계의 것 (AArch64: 64비트 = 8셀)
   function Addr_Int (Signed : Boolean) return Type_Id is
      R : Type_Rec;
   begin
      R.Kind := Ty_Int;
      R.Signed := Signed;
      R.Cells := 8;
      R.Addr := True;
      return Make (R);
   end Addr_Int;

   function Uaddr return Type_Id is (Addr_Int (False));
   function Saddr return Type_Id is (Addr_Int (True));

   function Verdict (Pass, Fail : Type_Id) return Type_Id is
      R : Type_Rec;
   begin
      R.Kind := Ty_Verdict;
      R.Pass := Pass;
      R.Fail := Fail;
      return Make (R);
   end Verdict;

   function Bool return Type_Id is (Verdict (Void, Void));

   function Ref (Of_Type : Type_Id; T : Tribe; M : Modifiers := (others => <>))
                 return Type_Id
   is
      R : Type_Rec;
   begin
      R.Kind := Ty_Ref;
      R.Ref_Tribe := T;
      R.Mods := M;
      R.Target := Of_Type;
      return Make (R);
   end Ref;

   function Array_Of (Elem : Type_Id; Length : Natural) return Type_Id is
      R : Type_Rec;
   begin
      R.Kind := Ty_Array;
      R.Target := Elem;
      R.Length := Length;
      return Make (R);
   end Array_Of;

   function Array_Of_Param (Elem, Param : Type_Id) return Type_Id is
      R : Type_Rec;
   begin
      R.Kind := Ty_Array;
      R.Target := Elem;
      R.Length_Param := Param;
      return Make (R);
   end Array_Of_Param;

   function Dep_Param (Owner, Index : Natural; Name : Idents.Ident;
                       Of_Type : Type_Id) return Type_Id
   is
      R : Type_Rec;
   begin
      R.Kind := Ty_Param;
      R.Owner := Owner;
      R.Index := Index;
      R.Param_Name := Name;
      R.Dependence := True;
      R.Target := Of_Type;
      R.Bound_Copyable := True;
      return Make (R);
   end Dep_Param;

   function Value_Of (Of_Type : Type_Id; V : Long_Long_Integer)
                      return Type_Id
   is
      R : Type_Rec;
   begin
      R.Kind := Ty_Value;
      R.Target := Of_Type;
      R.Value := V;
      return Make (R);
   end Value_Of;

   function Is_Dep (T : Type_Id) return Boolean is
     (T /= No_Type and then Kind (T) = Ty_Param and then Get (T).Dependence);

   function New_Composite (Info : Composite_Info) return Type_Id is
      R : Type_Rec;
   begin
      Composites.Append (Info);
      R.Kind := Ty_Composite;
      R.Composite := Composites.Last_Index;
      return Make (R);
   end New_Composite;

   function Info (T : Type_Id) return Composite_Info is
     (Composites (Get (T).Composite));

   function Composite_Type (I : Positive) return Type_Id is
      R : Type_Rec;
   begin
      R.Kind := Ty_Composite;
      R.Composite := I;
      return Make (R);
   end Composite_Type;

   function Field (T : Type_Id; Index : Positive) return Field_Info is
      C : constant Composite_Info := Info (T);
   begin
      return C.Fields (Index);
   end Field;

   function Variant (T : Type_Id; Index : Positive) return Variant_Info is
      C : constant Composite_Info := Info (T);
   begin
      return C.Variants (Index);
   end Variant;

   procedure Set_Info (T : Type_Id; Info : Composite_Info) is
   begin
      Composites.Replace_Element (Get (T).Composite, Info);
   end Set_Info;

   function Anon (Fields : Type_Vectors.Vector) return Type_Id is
      R : Type_Rec;
   begin
      R.Kind := Ty_Anon;
      R.Params := Fields;
      return Make (R);
   end Anon;

   function Is_Contract (T : Type_Id) return Boolean is
     (Kind (T) = Ty_Verdict
      or else (Kind (T) = Ty_Composite
               and then Info (T).Kind = Contract_Type));

   function Is_Variant (T : Type_Id) return Boolean is
     (Kind (T) = Ty_Verdict
      or else (Kind (T) = Ty_Composite and then Info (T).Kind /= Struct_Type));

   --  끝점 E가 층·static·return 하나인 X를 가리키는가
   function Denotes (E, X : Route_End) return Boolean is
     (E.Kind = X.Kind
      and then (E.Kind /= End_Layer
                or else (E.Param = X.Param
                         and then (X.Layer = E.Layer
                                   or else (E.Deeper
                                            and then X.Layer > E.Layer)))));

   function Routes_To (Fn : Type_Id; From, To : Route_End) return Boolean is
      R : constant Type_Rec := Get (Fn);
   begin
      if R.Kind /= Ty_Fn then
         return False;
      elsif R.Default_Routes then
         return To.Kind = End_Return;
      end if;
      for Rt of R.Routes loop
         if Denotes (Rt.Target, To)
           and then (for some Src of Rt.Sources => Denotes (Src, From))
         then
            return True;
         end if;
      end loop;
      return False;
   end Routes_To;

   function Is_Copyable (T : Type_Id) return Boolean is
      R : constant Type_Rec := Get (T);
   begin
      case R.Kind is
         when Ty_Error | Ty_Void | Ty_Never | Ty_Int | Ty_Fn | Ty_Float
            | Ty_Value =>
            return True;
         when Ty_Dyn | Ty_Hole =>
            return False;  --  protocol 타입은 복사할 수 없다 (§9.6)
         when Ty_Param =>
            --  bound가 보장할 때만 (§9.7)
            return R.Bound_Copyable or else R.Bound_Integer
              or else R.Bound_Atomic or else R.Bound_Transact
              or else R.Bound_Numeric or else R.Bound_Primitive;
         when Ty_Ref | Ty_Slice =>
            --  §8.2: 배타 참조는 복사할 수 없다
            return R.Ref_Tribe /= Exclusive;
         when Ty_Array =>
            return Is_Copyable (R.Target);
         when Ty_Anon =>
            return (for all P of R.Params => Is_Copyable (P));
         when Ty_Verdict =>
            return Is_Copyable (R.Pass) and then Is_Copyable (R.Fail);
         when Ty_Composite =>
            declare
               C : constant Composite_Info := Info (T);
            begin
               if not C.Copyable or else C.State = Laying_Out then
                  return False;
               end if;
               for F of C.Fields loop
                  if not F.Pad and then not Is_Copyable (F.Ty) then
                     return False;
                  end if;
               end loop;
               for V of C.Variants loop
                  for F of V.Fields loop
                     if not F.Pad and then not Is_Copyable (F.Ty) then
                        return False;
                     end if;
                  end loop;
               end loop;
               return True;
            end;
      end case;
   end Is_Copyable;

   function Float_Type (Exp_Bits, Sig_Bits : Natural) return Type_Id is
      R : Type_Rec;
   begin
      R.Kind := Ty_Float;
      R.Exp_Bits := Exp_Bits;
      R.Sig_Bits := Sig_Bits;
      R.Cells := (1 + Exp_Bits + Sig_Bits) / 8;
      return Make (R);
   end Float_Type;

   function Builtin (Name : String) return Type_Id is
   begin
      --  §5.4의 표에 있는 형식만
      if Name = "fe5s10" then
         return Float_Type (5, 10);
      elsif Name = "fe8s7" then
         return Float_Type (8, 7);
      elsif Name = "fe8s23" then
         return Float_Type (8, 23);
      elsif Name = "fe11s52" then
         return Float_Type (11, 52);
      elsif Name = "fe15s112" then
         return Float_Type (15, 112);
      elsif Name = "fe19s236" then
         return Float_Type (19, 236);
      end if;
      if Name = "void" then
         return Void;
      elsif Name = "uaddr" then
         return Uaddr;
      elsif Name = "saddr" then
         return Saddr;
      elsif Name'Length in 3 .. 4 and then Name (Name'First + 1) = 'i'
        and then Name (Name'First) in 'u' | 's'
      then
         declare
            Digits_Part : constant String :=
              Name (Name'First + 2 .. Name'Last);
         begin
            for Cells of Natural_Array'(1, 2, 4, 8, 16, 32) loop
               if Digits_Part = Ada.Strings.Fixed.Trim
                 (Cells'Image, Ada.Strings.Left)
               then
                  return Int (Name (Name'First) = 's', Cells);
               end if;
            end loop;
         end;
      end if;
      return No_Type;
   end Builtin;

   function Tribe_Image (T : Tribe) return String is
     (case T is
        when Shared    => "&",
        when Exclusive => "$",
        when Unmanaged => "%");

   function Mods_Image (M : Modifiers) return String is
     ((if M.Volatile then "volatile " else "")
      & (if M.Atomic then "atomic " else "")
      & (if M.Mut then "mut " else ""));

   function Trim (N : Integer) return String is
     (Ada.Strings.Fixed.Trim (N'Image, Ada.Strings.Left));

   function Image (T : Type_Id) return String is
      use Ada.Strings.Unbounded;
      R : constant Type_Rec := Get (T);
   begin
      case R.Kind is
         when Ty_Error => return "<error>";
         when Ty_Void  => return "void";
         when Ty_Never => return "!";
         when Ty_Float =>
            return "fe" & Trim (R.Exp_Bits) & "s" & Trim (R.Sig_Bits);
         when Ty_Int =>
            if R.Addr then
               return (if R.Signed then "saddr" else "uaddr");
            end if;
            return (if R.Signed then "si" else "ui") & Trim (R.Cells);
         when Ty_Ref =>
            return Tribe_Image (R.Ref_Tribe) & Mods_Image (R.Mods)
              & Image (R.Target);
         when Ty_Slice =>
            return Tribe_Image (R.Ref_Tribe) & Mods_Image (R.Mods)
              & "[" & Image (R.Target) & "]";
         when Ty_Array =>
            return "[" & Image (R.Target) & "; "
              & (if R.Length_Param /= No_Type then Image (R.Length_Param)
                 elsif R.Length = Hole_Length then "?" else Trim (R.Length))
              & "]";
         when Ty_Value =>
            return Ada.Strings.Fixed.Trim (R.Value'Image, Ada.Strings.Left);
         when Ty_Hole =>
            return "?";
         when Ty_Verdict =>
            return "verdict[" & Image (R.Pass) & ", " & Image (R.Fail)
              & "]";
         when Ty_Param =>
            return Idents.Image (R.Param_Name);
         when Ty_Dyn =>
            return "dyn " & Idents.Image (R.Param_Name);
         when Ty_Composite =>
            declare
               C : constant Composite_Info := Info (T);
               A : Unbounded_String;
            begin
               for X of C.Args loop
                  Append (A, (if Length (A) = 0 then "[" else ", ")
                          & Image (X));
               end loop;
               return Idents.Image (C.Name)
                 & (if Length (A) > 0 then To_String (A) & "]" else "");
            end;
         when Ty_Anon =>
            declare
               Fields : Unbounded_String;
            begin
               for P of R.Params loop
                  if Length (Fields) > 0 then
                     Append (Fields, ", ");
                  end if;
                  Append (Fields, Image (P));
               end loop;
               return ".{" & To_String (Fields) & "}";
            end;
         when Ty_Fn =>
            declare
               Params : Unbounded_String;
            begin
               for P of R.Params loop
                  if Length (Params) > 0 then
                     Append (Params, ", ");
                  end if;
                  Append (Params, Image (P));
               end loop;
               declare
                  G : Unbounded_String;
               begin
                  for P of R.Generics loop
                     Append (G, (if Length (G) > 0 then ", " else "")
                             & (if Get (P).Dependence then "let " else "")
                             & Image (P));
                  end loop;
                  return (if R.Variadic then "variadic " else "")
                    & (if R.Airside then "airside " else "") & "fn"
                    & (if Length (G) > 0 then "[" & To_String (G) & "]"
                       else "")
                    & "(" & To_String (Params) & ") -> " & Image (R.Ret)
                    & (if R.Subjects.Is_Empty then ""
                       else " with" & Natural'Image
                              (Natural (R.Subjects.Length) / 2)
                            & " subject bound"
                            & (if Natural (R.Subjects.Length) > 2 then "s"
                               else ""));
               end;
            end;
      end case;
   end Image;

   function Type_Param (Owner, Index : Natural; Name : Idents.Ident;
                        Bound_Integer, Bound_Numeric, Bound_Primitive,
                        Bound_Copyable : Boolean;
                        Protocols : Type_Vectors.Vector :=
                          Type_Vectors.Empty_Vector;
                        Bound_Atomic, Bound_Transact, Bound_Variadic :
                          Boolean := False) return Type_Id
   is
      R : Type_Rec;
   begin
      R.Kind := Ty_Param;
      R.Owner := Owner;
      R.Index := Index;
      R.Param_Name := Name;
      R.Bound_Integer := Bound_Integer;
      R.Bound_Numeric := Bound_Numeric;
      R.Bound_Primitive := Bound_Primitive;
      R.Bound_Copyable := Bound_Copyable;
      R.Bound_Atomic := Bound_Atomic;
      R.Bound_Transact := Bound_Transact;
      R.Bound_Variadic := Bound_Variadic;
      R.Protocols := Protocols;
      return Make (R);
   end Type_Param;

   function Template_Of (T : Type_Id) return Type_Id is
     (if Kind (T) = Ty_Composite and then Info (T).Template /= 0
      then Composite_Type (Info (T).Template) else T);

   function Hole return Type_Id is
      R : Type_Rec;
   begin
      R.Kind := Ty_Hole;
      return Make (R);
   end Hole;

   function Is_Partial (T : Type_Id) return Boolean is
   begin
      if T = No_Type then
         return False;
      end if;
      declare
         R : constant Type_Rec := Get (T);
      begin
         case R.Kind is
            when Ty_Hole =>
               return True;
            when Ty_Array =>
               return R.Length = Hole_Length or else Is_Partial (R.Target);
            when Ty_Ref | Ty_Slice =>
               return Is_Partial (R.Target);
            when Ty_Anon =>
               return (for some P of R.Params => Is_Partial (P));
            when Ty_Verdict =>
               return Is_Partial (R.Pass) or else Is_Partial (R.Fail);
            when others =>
               return False;
         end case;
      end;
   end Is_Partial;

   function Fills (P, T : Type_Id) return Boolean is
   begin
      if P = T then
         return True;
      elsif Kind (P) = Ty_Hole then
         return Kind (T) not in Ty_Void | Ty_Never | Ty_Error;
      elsif Kind (P) /= Kind (T) then
         return False;
      end if;
      declare
         A : constant Type_Rec := Get (P);
         B : constant Type_Rec := Get (T);
      begin
         case A.Kind is
            when Ty_Array =>
               return Fills (A.Target, B.Target)
                 and then (A.Length = Hole_Length or else A.Length = B.Length);
            when Ty_Ref | Ty_Slice =>
               return A.Ref_Tribe = B.Ref_Tribe and then A.Mods = B.Mods
                 and then Fills (A.Target, B.Target);
            when Ty_Anon =>
               return Natural (A.Params.Length) = Natural (B.Params.Length)
                 and then (for all I in 1 .. Natural (B.Params.Length) =>
                             Fills (A.Params (I), B.Params (I)));
            when Ty_Verdict =>
               return Fills (A.Pass, B.Pass) and then Fills (A.Fail, B.Fail);
            when others =>
               return False;
         end case;
      end;
   end Fills;

   function Dyn_Type (Protocol : Natural; Name : Idents.Ident) return Type_Id
   is
      R : Type_Rec;
   begin
      R.Kind := Ty_Dyn;
      R.Index := Protocol;
      R.Param_Name := Name;
      return Make (R);
   end Dyn_Type;

   function Is_Dyn_Ref (T : Type_Id) return Boolean is
     (T /= No_Type and then Kind (T) = Ty_Ref
      and then Kind (Get (T).Target) = Ty_Dyn);

   function Is_Open (T : Type_Id) return Boolean is
     (Is_Open_Except (T, Type_Vectors.Empty_Vector));

   --  Own에 없는 타입 매개변수가 나오는가 (제네릭 서브루틴 포인터 타입은
   --  자신의 매개변수를 묶는다, §5.10)
   function Is_Open_Except (T : Type_Id; Own : Type_Vectors.Vector)
                            return Boolean
   is
      R : Type_Rec;
      function Is_Open (X : Type_Id) return Boolean is
        (Is_Open_Except (X, Own));
   begin
      if T = No_Type then
         return False;
      end if;
      R := Get (T);
      case R.Kind is
         when Ty_Param =>
            return not Own.Contains (T);
         when Ty_Array =>
            return R.Length_Param /= No_Type or else Is_Open (R.Target);
         when Ty_Ref | Ty_Slice =>
            return Is_Open (R.Target);
         when Ty_Verdict =>
            return Is_Open (R.Pass) or else Is_Open (R.Fail);
         when Ty_Anon =>
            return (for some P of R.Params => Is_Open (P));
         when Ty_Fn =>
            declare
               O : Type_Vectors.Vector := Own;
            begin
               O.Append_Vector (R.Generics);
               return (for some P of R.Params => Is_Open_Except (P, O))
                 or else Is_Open_Except (R.Ret, O);
            end;
         when Ty_Composite =>
            return (for some A of Info (T).Args => Is_Open (A));
         when others =>
            return False;
      end case;
   end Is_Open_Except;

   function Substitute (T : Type_Id; Params, Args : Type_Vectors.Vector)
                        return Type_Id
   is
      R : Type_Rec;
   begin
      if T = No_Type or else Params.Is_Empty then
         return T;
      end if;
      R := Get (T);
      case R.Kind is
         when Ty_Param =>
            for I in 1 .. Natural (Params.Length) loop
               if Params (I) = T then
                  return Args (I);
               end if;
            end loop;
            return T;
         when Ty_Ref | Ty_Slice | Ty_Array =>
            R.Target := Substitute (R.Target, Params, Args);
            if R.Kind = Ty_Array and then R.Length_Param /= No_Type then
               declare
                  X : constant Type_Id :=
                    Substitute (R.Length_Param, Params, Args);
               begin
                  if Kind (X) = Ty_Value then
                     R.Length := Natural (Get (X).Value);
                     R.Length_Param := No_Type;
                  else
                     R.Length_Param := X;
                  end if;
               end;
            end if;
         when Ty_Verdict =>
            R.Pass := Substitute (R.Pass, Params, Args);
            R.Fail := Substitute (R.Fail, Params, Args);
         when Ty_Anon | Ty_Fn =>
            for P of R.Params loop
               P := Substitute (P, Params, Args);
            end loop;
            if R.Kind = Ty_Fn then
               R.Ret := Substitute (R.Ret, Params, Args);
               for I in 1 .. Natural (R.Subjects.Length) loop
                  if I mod 2 = 1 then
                     R.Subjects.Replace_Element
                       (I, Substitute (R.Subjects (I), Params, Args));
                  end if;
               end loop;
            end if;
         when Ty_Composite =>
            declare
               C : constant Composite_Info := Info (T);
               A : Type_Vectors.Vector := C.Args;
            begin
               if C.Template = 0 then
                  return T;
               end if;
               for X of A loop
                  X := Substitute (X, Params, Args);
               end loop;
               return Instantiate (Composite_Type (C.Template), A);
            end;
         when others =>
            return T;
      end case;
      return Make (R);
   end Substitute;

   procedure Fill_From (I : Positive; TI : Natural);

   procedure Refresh_Instances (Template : Type_Id) is
      TI : constant Natural := Get (Template).Composite;
   begin
      for I in Composites.First_Index .. Composites.Last_Index loop
         if Composites (I).Template = TI then
            Fill_From (I, TI);
         end if;
      end loop;
   end Refresh_Instances;

   --  인스턴스 I의 내용을 틀 TI에서 대입해 만든다
   procedure Fill_From (I : Positive; TI : Natural) is
      C    : Composite_Info := Composites (TI);
      P    : constant Type_Vectors.Vector := C.Generics;
      Args : constant Type_Vectors.Vector := Composites (I).Args;
   begin
      C.Generics.Clear;
      C.Template := TI;
      C.Args := Args;
      C.State := Not_Laid_Out;
      Composites.Replace_Element (I, C);
      for F of C.Fields loop
         F.Ty := Substitute (F.Ty, P, Args);
      end loop;
      for V of C.Variants loop
         for F of V.Fields loop
            F.Ty := Substitute (F.Ty, P, Args);
         end loop;
      end loop;
      C.Disc := Substitute (C.Disc, P, Args);
      C.Inv := Substitute (C.Inv, P, Args);
      Composites.Replace_Element (I, C);
   end Fill_From;

   function Instantiate (Template : Type_Id; Args : Type_Vectors.Vector)
                         return Type_Id
   is
      use type Type_Vectors.Vector;
      TI : constant Natural := Get (Template).Composite;
   begin
      for I in Composites.First_Index .. Composites.Last_Index loop
         if Composites (I).Template = TI and then Composites (I).Args = Args
         then
            return Composite_Type (I);
         end if;
      end loop;
      declare
         C : Composite_Info := Composites (TI);
         P : constant Type_Vectors.Vector := C.Generics;
         T : Type_Id;
      begin
         C.Generics.Clear;
         C.Template := TI;
         C.Args := Args;
         C.State := Not_Laid_Out;
         --  재귀하는 타입을 위해 필드를 바꾸기 전에 등록한다
         T := New_Composite (C);
         for F of C.Fields loop
            F.Ty := Substitute (F.Ty, P, Args);
         end loop;
         for V of C.Variants loop
            for F of V.Fields loop
               F.Ty := Substitute (F.Ty, P, Args);
            end loop;
         end loop;
         C.Disc := Substitute (C.Disc, P, Args);
         C.Inv := Substitute (C.Inv, P, Args);
         Composites.Replace_Element (Get (T).Composite, C);
         return T;
      end;
   end Instantiate;

end Types;
