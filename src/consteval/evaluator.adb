with Ada.Numerics.Big_Numbers.Big_Integers;
with Check;
with Idents;
with Symbols; use type Symbols.Symbol_Kind;
with KSA;
with Tokens;

package body Evaluator is

   use Ada.Numerics.Big_Numbers.Big_Integers;
   use Ada.Strings.Unbounded;
   use AST;
   use Tokens;
   use Types;

   Unsupported : exception;
   Trapped     : Boolean := False;
   Reason      : Unbounded_String;
   Found       : Address_Vectors.Vector;

   function Get (N : Node_Id) return Node is (Nodes (Positive (N)));
   function Type_Of (N : Node_Id) return Type_Id is (Type_Id (Get (N).Ty));

   procedure Give_Up (What : String) with No_Return;
   procedure Give_Up (What : String) is
   begin
      Reason := To_Unbounded_String (What);
      raise Unsupported;
   end Give_Up;

   function Bits_Of (T : Type_Id) return Natural is (8 * Get (T).Cells);

   --  airside { express e; } 와 { express e; }는 e (§6.10, §7.8)
   function Unwrap (E : Node_Id) return Node_Id is
      R : constant Node := Get (E);
   begin
      if R.Kind = N_Airside then
         return Unwrap (R.A);
      elsif R.Kind = N_Block and then R.List.Count = 1
        and then Get (Item (R.List, 1)).Kind = N_Express
        and then Get (Item (R.List, 1)).A /= No_Node
      then
         return Unwrap (Get (Item (R.List, 1)).A);
      end if;
      return E;
   end Unwrap;

   function Fits (V : Big_Integer; T : Type_Id) return Boolean is
     (if Get (T).Signed
      then V >= -(To_Big_Integer (2) ** (Bits_Of (T) - 1))
           and then V < To_Big_Integer (2) ** (Bits_Of (T) - 1)
      else V >= 0 and then V < To_Big_Integer (2) ** Bits_Of (T));

   function Int_Expr (E0 : Node_Id) return Big_Integer is
      E : constant Node_Id := Unwrap (E0);
      R : constant Node := Get (E);
      T : constant Type_Id := Type_Of (E);
      V : Big_Integer;
   begin
      case R.Kind is
         when N_Int_Lit | N_Char_Lit =>
            V := Check.Int_Value (E);
         when N_Intrinsic =>
            --  레이아웃 질의 (§6.13.1)
            if Idents.Image (R.Name) = "bound"
              or else Types.Is_Open (Type_Id (Get (R.A).Ty))
            then
               Give_Up ("this type intrinsic");
            end if;
            V := To_Big_Integer
              (Check.Intrinsic_Value (E, Type_Id (Get (R.A).Ty)));
         when N_Unary =>
            V := Int_Expr (R.A);
            case R.Op is
               when P_Minus => V := -V;
               when P_Plus  => null;
               when others  => Give_Up ("this unary operation");
            end case;
         when N_Binary =>
            declare
               A : constant Big_Integer := Int_Expr (R.A);
               B : constant Big_Integer := Int_Expr (R.B);
            begin
               case R.Op is
                  when P_Plus  => V := A + B;
                  when P_Minus => V := A - B;
                  when P_Star  => V := A * B;
                  when P_Slash | P_Percent =>
                     if B = 0 then
                        Give_Up ("division by zero");
                     end if;
                     V := (if R.Op = P_Slash then A / B else A rem B);
                  when others =>
                     Give_Up ("this binary operation");
               end case;
            end;
         when N_Cast =>
            if Kind (Type_Of (R.A)) /= Ty_Int or else Kind (T) /= Ty_Int then
               Give_Up ("this cast");
            end if;
            --  정수 사이 캐스트는 감싼다 (§6.9.2)
            V := Int_Expr (R.A) mod To_Big_Integer (2) ** Bits_Of (T);
            if Get (T).Signed
              and then V >= To_Big_Integer (2) ** (Bits_Of (T) - 1)
            then
               V := V - To_Big_Integer (2) ** Bits_Of (T);
            end if;
         when others =>
            Give_Up ("this expression");
      end case;
      if Kind (T) = Ty_Int and then not Fits (V, T) then
         Give_Up ("a value that does not fit in its type");
      end if;
      return V;
   end Int_Expr;

   procedure Put_Int (Cells : in out Byte_Vectors.Vector; Offset : Natural;
                      Size : Natural; V : Big_Integer) is
      W : Big_Integer := V mod To_Big_Integer (2) ** (8 * Size);
   begin
      for I in 0 .. Size - 1 loop
         Cells.Replace_Element
           (Offset + I,
            Interfaces.Unsigned_8
              (To_Integer (W mod To_Big_Integer (256))));
         W := W / To_Big_Integer (256);
      end loop;
   end Put_Int;

   function Variant_Value (T : Type_Id; V : Positive) return Big_Integer is
     (if Kind (T) = Ty_Verdict then To_Big_Integer (if V = 1 then 1 else 0)
      else From_String (Long_Long_Integer'Image (Types.Variant (T, V).Value)));

   procedure Eval (E0 : Node_Id; T : Type_Id; Offset : Natural;
                   Cells : in out Byte_Vectors.Vector);

   procedure Eval_Construct (E : Node_Id; T : Type_Id; Offset : Natural;
                             Cells : in out Byte_Vectors.Vector) is
      R : constant Node := Get (E);
      V : constant Natural := R.Sym;
   begin
      if V /= 0 and then Is_Variant (T) then
         if KSA.Disc_Type (T) /= Void then
            Put_Int (Cells, Offset, KSA.Size (KSA.Disc_Type (T)),
                     Variant_Value (T, V));
         end if;
      end if;
      for I in 1 .. R.List.Count loop
         declare
            It    : constant Node_Id := Item (R.List, I);
            Index : constant Positive :=
              (if Kind (It) = N_Field_Init then Get (It).Sym else I);
            X     : constant Node_Id :=
              (if Kind (It) = N_Field_Init then Get (It).A else It);
            FT    : constant Type_Id :=
              (if Kind (T) = Ty_Verdict
               then (if V = 1 then Get (T).Pass else Get (T).Fail)
               elsif V /= 0 then Types.Variant (T, V).Fields (Index).Ty
               else Types.Field (T, Index).Ty);
         begin
            Eval (X, FT,
                  Offset + (if V = 0 then KSA.Field_Offset (T, Index)
                            else KSA.Variant_Field_Offset (T, V, Index)),
                  Cells);
         end;
      end loop;
      if V = 0 and then Kind (T) = Ty_Composite then
         --  적지 않은 필드는 기본값
         for I in 1 .. Natural (Info (T).Fields.Length) loop
            if not (for some J in 1 .. R.List.Count =>
                      (if Kind (Item (R.List, J)) = N_Field_Init
                       then Get (Item (R.List, J)).Sym = I else J = I))
              and then Types.Field (T, I).Default /= 0
            then
               Eval (Node_Id (Types.Field (T, I).Default),
                     Types.Field (T, I).Ty,
                     Offset + KSA.Field_Offset (T, I), Cells);
            end if;
         end loop;
      end if;
   end Eval_Construct;

   --  참조 값: 문자열 리터럴이나 static 바인딩을 가리키는 참조 식
   procedure Eval_Address (E0 : Node_Id; Offset : Natural) is
      E : constant Node_Id := Unwrap (E0);
      R : constant Node := Get (E);
   begin
      if Check.Decayed (E) /= 0 then
         Give_Up ("this conversion of a reference");
      end if;
      case R.Kind is
         when N_String_Lit =>
            Found.Append (Address'(Offset, To_String, E, 0));
         when N_If =>
            --  contract T'bound(X) else …  (검사가 if e -> v then v else …로
            --  바꿨다, §7.2.3): 만족 여부는 의미 분석이 정했다
            if R.P /= No_Node and then R.B /= No_Node
              and then Get (R.B).Kind = N_Name
              and then Get (R.A).Kind = N_Intrinsic
              and then Idents.Image (Get (R.A).Name) = "bound"
              and then not Types.Is_Open (Type_Id (Get (Get (R.A).A).Ty))
            then
               if Check.Bound_Query (R.A).Pass then
                  Found.Append (Address'(Offset, To_Descriptor, R.A, 0));
               elsif Get (R.C).Kind = N_Call
                 and then Get (Get (R.C).A).Kind = N_Trap
               then
                  --  번역 실패 (§7.10.2)
                  Trapped := True;
                  raise Unsupported;
               else
                  Eval_Address (R.C, Offset);
               end if;
            else
               Give_Up ("this contract expression");
            end if;
         when N_Unary =>
            if R.Op in P_Amp | P_Percent
              and then Get (R.A).Kind = N_Name and then Get (R.A).Sym /= 0
              and then Symbols.Get (Symbols.Symbol_Id (Get (R.A).Sym)).Kind
                       = Symbols.Sym_Static
            then
               Found.Append
                 (Address'(Offset, To_Static, No_Node, Get (R.A).Sym));
            else
               Give_Up ("this reference expression");
            end if;
         when others =>
            Give_Up ("this reference expression");
      end case;
   end Eval_Address;

   procedure Eval (E0 : Node_Id; T : Type_Id; Offset : Natural;
                   Cells : in out Byte_Vectors.Vector) is
      E : constant Node_Id := Unwrap (E0);
      R : constant Node := Get (E);
   begin
      if Kind (T) = Ty_Slice and then Check.Decayed (E) /= 0
        and then R.Kind = N_String_Lit
      then
         --  &[ui1; N] → &[ui1]: ptr, len (§8.2.5)
         Found.Append (Address'(Offset, To_String, E, 0));
         Put_Int (Cells, Offset + 8, 8,
                  To_Big_Integer (Get (Get (Type_Of (E)).Target).Length));
         return;
      end if;
      case R.Kind is
         when N_Unwritten =>
            null;
         when N_Intrinsic =>
            if Kind (T) /= Ty_Verdict then
               Put_Int (Cells, Offset, KSA.Size (T), Int_Expr (E));
            elsif Types.Is_Open (Type_Id (Get (R.A).Ty)) then
               Give_Up ("this type intrinsic");
            else
               --  verdict[%void, void] (§6.13.2)
               declare
                  Pass : constant Boolean := Check.Bound_Query (E).Pass;
                  V    : constant Positive := (if Pass then 1 else 2);
               begin
                  Put_Int (Cells, Offset, KSA.Size (KSA.Disc_Type (T)),
                           Variant_Value (T, V));
                  if Pass then
                     Found.Append
                       (Address'(Offset + KSA.Variant_Field_Offset (T, V, 1),
                                 To_Descriptor, E, 0));
                  end if;
               end;
            end if;
         when N_Construct =>
            Eval_Construct (E, T, Offset, Cells);
         when N_Array_Con =>
            for I in 1 .. R.List.Count loop
               Eval (Item (R.List, I), Get (T).Target,
                     Offset + (I - 1) * KSA.Size (Get (T).Target), Cells);
            end loop;
         when N_Repeat =>
            for I in 1 .. Get (T).Length loop
               Eval (R.A, Get (T).Target,
                     Offset + (I - 1) * KSA.Size (Get (T).Target), Cells);
            end loop;
         when N_Anon =>
            for I in 1 .. R.List.Count loop
               Eval (Item (R.List, I), Get (T).Params (I),
                     Offset + KSA.Field_Offset (T, I), Cells);
            end loop;
         when others =>
            case Kind (T) is
               when Ty_Int =>
                  Put_Int (Cells, Offset, KSA.Size (T), Int_Expr (E));
               when Ty_Void =>
                  null;
               when Ty_Ref =>
                  Eval_Address (E, Offset);
               when Ty_Fn =>
                  --  서브루틴을 가리키는 값 (§5.10)
                  if R.Kind = N_Name and then R.Sym /= 0
                    and then Symbols.Get (Symbols.Symbol_Id (R.Sym)).Kind
                             = Symbols.Sym_Fn
                    and then Check.Decayed (E) = 0
                  then
                     Found.Append
                       (Address'(Offset, To_Subroutine, No_Node, R.Sym));
                  else
                     Give_Up ("this subroutine value");
                  end if;
               when Ty_Composite | Ty_Verdict =>
                  if KSA.Size (T) = KSA.Size (KSA.Disc_Type (T)) then
                     --  판별자뿐인 variant의 리터럴은 없다
                     Give_Up ("this expression");
                  end if;
                  Give_Up ("this expression");
               when others =>
                  Give_Up ("values of type '" & Image (T) & "'");
            end case;
      end case;
   end Eval;

   procedure Evaluate
     (N     : AST.Node_Id;
      T     : Types.Type_Id;
      Cells : out Byte_Vectors.Vector;
      Ok    : out Boolean;
      Why   : out Ada.Strings.Unbounded.Unbounded_String)
   is
      Addrs : Address_Vectors.Vector;
   begin
      Evaluate (N, T, Cells, Addrs, Ok, Why);
   end Evaluate;

   procedure Evaluate
     (N     : AST.Node_Id;
      T     : Types.Type_Id;
      Cells : out Byte_Vectors.Vector;
      Addrs : out Address_Vectors.Vector;
      Ok    : out Boolean;
      Why   : out Ada.Strings.Unbounded.Unbounded_String) is
   begin
      Found.Clear;
      Trapped := False;
      Addrs.Clear;
      Cells.Clear;
      Cells.Append (0, Ada.Containers.Count_Type (KSA.Size (T)));
      Ok := True;
      Why := Null_Unbounded_String;
      Eval (N, T, 0, Cells);
      Addrs := Found;
   exception
      when Unsupported =>
         Ok := False;
         Why := (if Trapped then To_Unbounded_String ("trap")
                 else Reason);
   end Evaluate;

end Evaluator;
