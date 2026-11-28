with Ada.Strings.Unbounded;
with Expressions;
with Idents;
with Parser;
with Diagnostics;
with Scanner;
with Source_Map;
with Statements;
with Tokens;

package body Declarations is

   use AST;
   use Parser;
   use Tokens;

   function Starts_Item return Boolean is
     (case Peek is
        when K_Pub | K_Extern | K_Fn | K_Const | K_Static | K_Struct
           | K_Enum | K_Type | K_Use | K_Module | K_Impl | K_Protocol
           | D_Add | D_Extern | D_Path | D_Symbol | D_Inline | D_No_Inline
           | T_Annotation =>
           True,
        when K_Variadic | K_Airside =>
           Peek (1) in K_Fn | K_Airside | P_LParen,
        when K_Contract =>
           Peek (1) in T_Ident | P_Bang,
        when K_Trap =>
           Peek (1) = P_LBrace,
        when others =>
           False);

   --  generic_arg: 타입, 또는 의존 인자의 식 (§4.10). 식으로만 시작할 수
   --  있는 것은 식으로 읽고, 이름은 타입 경로로 읽어 검사가 가른다.
   function Parse_Generic_Arg return Node_Id is
   begin
      if Peek in T_Int | T_Char | P_Minus | P_LParen | P_Bang | K_Cellbits
      then
         declare
            N : Node := Fresh (N_Value_Arg);
         begin
            N.A := Expressions.Parse_Expression;
            return Add (N);
         end;
      elsif Peek = T_Ident then
         --  이름으로 시작하는 식 (four + 1): 타입 뒤가 ',', ']'가 아니면
         declare
            At_Start : constant Positive := Mark;
            T        : constant Node_Id := Parse_Type;
         begin
            if Peek in P_Comma | P_RBracket then
               return T;
            end if;
            Rewind (At_Start);
            declare
               N : Node := Fresh (N_Value_Arg);
            begin
               N.A := Expressions.Parse_Expression;
               return Add (N);
            end;
         end;
      end if;
      return Parse_Type;
   end Parse_Generic_Arg;

   function Parse_Path (In_Type : Boolean) return Node_Id is
      pragma Unreferenced (In_Type);
      Path : Node := Fresh (N_Path);
      Segs : Id_Vectors.Vector;
   begin
      loop
         declare
            Seg : Node := Fresh (N_Segment);
         begin
            case Peek is
               when T_Ident =>
                  Seg.Name := Take_Ident;
               when K_Selftype =>
                  --  selftype (§9.2): 둘레의 선언이 정하는 타입
                  Seg.Name := Idents.Intern ("selftype");
                  Advance;
               when K_Super | K_Srcroot =>
                  --  super, srcroot (§10.7): 검사가 이름공간으로 푼다
                  Seg.Name := Idents.Intern
                    ((if Peek = K_Super then "super" else "srcroot"));
                  Advance;
               when P_LParen =>
                  --  (T impl Protocol) (§10.7, §9.2.1)
                  Advance;
                  Seg.Kind := N_Qual_Segment;
                  Seg.A := Parse_Type;
                  Expect (K_Impl);
                  Seg.B := Parse_Path (In_Type => True);
                  Expect (P_RParen);
               when others =>
                  Fail ("expected path");
            end case;
            if Peek = P_LBracket then
               declare
                  Args : Id_Vectors.Vector;
               begin
                  Advance;
                  loop
                     Args.Append (Parse_Generic_Arg);
                     exit when not Skip (P_Comma) or else Peek = P_RBracket;
                  end loop;
                  Expect (P_RBracket);
                  Seg.List := Make_List (Args);
               end;
            end if;
            Segs.Append (Add (Seg));
         end;
         exit when Peek /= P_Colon_Colon or else Peek (1) = K_Wild;
         Advance;
      end loop;
      Path.List := Make_List (Segs);
      return Add (Path);
   end Parse_Path;

   function Parse_Routes return Node_Id;
   function Parse_Generic_Clause
     (Open  : Token_Kind := P_LBracket;
      Close : Token_Kind := P_RBracket) return Node_Id;

   function Parse_With return Node_Id;

   function Parse_Type return Node_Id is
   begin
      case Peek is
         when P_Amp | P_Dollar | P_Percent =>
            declare
               N : Node := Fresh (N_Ref_Type);
            begin
               N.Op := Peek;
               Advance;
               loop
                  case Peek is
                     when K_Volatile => N.Flags (F_Volatile) := True;
                     when K_Mut      => N.Flags (F_Mut) := True;
                     when K_Atomic   => N.Flags (F_Atomic) := True;
                     when others     => exit;
                  end case;
                  Advance;
               end loop;
               if Peek = P_LBracket then
                  --  &[T] 는 slice 참조, &[T; N] 은 배열 참조
                  declare
                     Inner : constant Node_Id := Parse_Type;
                  begin
                     if Kind (Inner) = N_Slice_Type then
                        N.Kind := N_Slice_Type;
                        N.A := Nodes (Positive (Inner)).A;
                     else
                        N.A := Inner;
                     end if;
                  end;
               else
                  N.A := Parse_Type;
               end if;
               return Add (N);
            end;

         when P_LBracket =>
            --  [T; N]. 참조 없이 나온 [T]는 Parse_Type의 호출자
            --  (참조 타입)만 slice로 받아 준다.
            declare
               N : Node := Fresh (N_Array_Type);
            begin
               Advance;
               N.A := Parse_Type;
               if Skip (P_RBracket) then
                  N.Kind := N_Slice_Type;
                  return Add (N);
               end if;
               Expect (P_Semi);
               if Peek = P_Question then
                  declare
                     H : constant Node := Fresh (N_Infer_Type);
                  begin
                     Advance;
                     N.B := Add (H);
                  end;
               else
                  N.B := Expressions.Parse_Expression;
               end if;
               Expect (P_RBracket);
               return Add (N);
            end;

         when P_Question =>
            declare
               N : constant Node := Fresh (N_Infer_Type);
            begin
               Advance;
               return Add (N);
            end;

         when P_Dot =>
            declare
               N     : Node := Fresh (N_Anon_Type);
               Types : Id_Vectors.Vector;
            begin
               Advance;
               Expect (P_LBrace);
               loop
                  Types.Append (Parse_Type);
                  exit when not Skip (P_Comma) or else Peek = P_RBrace;
               end loop;
               Expect (P_RBrace);
               N.List := Make_List (Types);
               return Add (N);
            end;
         when K_Fn | K_Extern | K_Variadic | K_Airside =>
            --  subroutine_pointer_type (§5.10): 이름 없는 원형
            declare
               N      : Node := Fresh (N_Fn);
               Params : Id_Vectors.Vector;
            begin
               if Skip (K_Extern) then
                  N.Flags (F_Extern) := True;
                  if Skip (P_LParen) then
                     N.Name2 := Take_Ident;
                     Expect (P_RParen);
                  end if;
               end if;
               N.Flags (F_Variadic) := Skip (K_Variadic);
               N.Flags (F_Airside) := Skip (K_Airside);
               Expect (K_Fn);
               if Peek = P_LBracket then
                  --  제네릭 서브루틴 포인터 타입 (§5.10)
                  N.P := Parse_Generic_Clause;
               end if;
               Expect (P_LParen);
               while Peek /= P_RParen loop
                  declare
                     P : Node := Fresh (N_Param);
                  begin
                     if Peek = T_Ident and then Peek (1) = P_Colon then
                        P.Name := Take_Ident;
                        Expect (P_Colon);
                     end if;
                     P.A := Parse_Type;
                     Params.Append (Add (P));
                  end;
                  exit when not Skip (P_Comma);
               end loop;
               Expect (P_RParen);
               N.List := Make_List (Params);
               if Skip (P_Arrow) then
                  if Peek = P_Bang then
                     declare
                        Never : constant Node := Fresh (N_Never_Type);
                     begin
                        Advance;
                        N.A := Add (Never);
                     end;
                  else
                     N.A := Parse_Type;
                  end if;
               end if;
               if Peek = K_Routes then
                  N.C := Parse_Routes;
               end if;
               if Peek = K_With
                 and then (Peek (1) = K_Impl
                           or else (Peek (1) = P_LBrace
                                    and then Peek (2) = K_Impl))
               then
                  --  포인터 타입의 subject bound (§9.4.2)
                  declare
                     W  : constant Node_Id := Parse_With;
                     Id : constant Node_Id := Add (N);
                  begin
                     Fn_Withs.Include (Id, W);
                     return Id;
                  end;
               end if;
               return Add (N);
            end;
         when K_Dyn =>
            declare
               N : Node := Fresh (N_Dyn_Type);
            begin
               Advance;
               N.A := Parse_Path (In_Type => True);
               return Add (N);
            end;
         when others =>
            return Parse_Path (In_Type => True);
      end case;
   end Parse_Type;

   --  route_path = { '*' }, [ '...' ], ( identifier | "self" | dec_literal )
   function Parse_Route_Path (Is_Target : Boolean) return Node_Id is
      P     : Node := Fresh (N_Route_Path);
      Stars : Natural := 0;
   begin
      if Peek = K_Static then
         Advance;
         P.Flags (F_Static) := True;
         return Add (P);
      elsif Is_Target and then Peek = K_Return then
         Advance;
         P.Flags (F_Return) := True;
         return Add (P);
      end if;
      while Skip (P_Star) loop
         Stars := Stars + 1;
      end loop;
      P.Flags (F_Ellipsis) := Skip (P_Ellipsis);
      case Peek is
         when T_Ident =>
            P.Name := Take_Ident;
         when K_Self =>
            Advance;
            P.Flags (F_Self) := True;
         when T_Int =>
            P.Text := Ada.Strings.Unbounded.To_Unbounded_String (Current_Text);
            Advance;
         when others =>
            Fail ("expected a parameter");
      end case;
      P.Sym := Stars;
      return Add (P);
   end Parse_Route_Path;

   --  routes_clause (§8.1.2)
   function Parse_Routes return Node_Id is
      N      : Node := Fresh (N_Routes);
      Routes : Id_Vectors.Vector;
   begin
      Expect (K_Routes);
      Expect (P_LParen);
      loop
         declare
            R       : Node := Fresh (N_Route);
            Sources : Id_Vectors.Vector;
         begin
            loop
               Sources.Append (Parse_Route_Path (Is_Target => False));
               exit when not Skip (P_Plus);
            end loop;
            Expect (P_Arrow);
            R.A := Parse_Route_Path (Is_Target => True);
            R.List := Make_List (Sources);
            Routes.Append (Add (R));
         end;
         exit when not Skip (P_Comma) or else Peek = P_RParen;
      end loop;
      Expect (P_RParen);
      N.List := Make_List (Routes);
      return Add (N);
   end Parse_Routes;

   --  subroutine_def / subroutine_proto (§4.2, §10.5)
   --  generic_clause (§4.10)
   function Parse_Generic_Clause
     (Open  : Token_Kind := P_LBracket;
      Close : Token_Kind := P_RBracket) return Node_Id
   is
      N      : Node := Fresh (N_Generic);
      Params : Id_Vectors.Vector;
   begin
      Expect (Open);
      loop
         if Skip (K_Let) then
            --  dependence_param = "let", identifier, ':', type (§4.10)
            declare
               G : Node := Fresh (N_Gen_Param);
            begin
               G.Flags (F_Let) := True;
               G.Name := Take_Ident;
               Expect (P_Colon);
               G.A := Parse_Type;
               Params.Append (Add (G));
            end;
            goto Next_Param;
         end if;
         declare
            G      : Node := Fresh (N_Gen_Param);
            Bounds : Id_Vectors.Vector;
         begin
            G.Name := Take_Ident;
            if Skip (P_Colon) then
               loop
                  declare
                     B : Node := Fresh (N_Bound);
                  begin
                     if Peek in K_Numeric | K_Integer | K_Primitive
                              | K_Copyable | K_Variadic | K_Atomic
                              | K_Transact
                     then
                        B.Name := Idents.Intern (Current_Text);
                        Advance;
                     else
                        B.A := Parse_Path (In_Type => True);
                     end if;
                     Bounds.Append (Add (B));
                  end;
                  exit when not Skip (P_Plus);
               end loop;
            end if;
            G.List := Make_List (Bounds);
            Params.Append (Add (G));
         end;
         <<Next_Param>>
         exit when not Skip (P_Comma) or else Peek = Close;
      end loop;
      Expect (Close);
      N.List := Make_List (Params);
      return Add (N);
   end Parse_Generic_Clause;

   --  self_param (§9.2)이 오는가
   function Starts_Self_Param return Boolean is
      K : Natural := 0;
   begin
      if Peek = K_Self or else (Peek = K_Mut and then Peek (1) = K_Self) then
         return True;
      elsif Peek not in P_Amp | P_Dollar | P_Percent then
         return False;
      end if;
      K := 1;
      while Peek (K) in K_Volatile | K_Atomic | K_Mut loop
         K := K + 1;
      end loop;
      return Peek (K) = K_Self or else Peek (K) = P_LBracket;
   end Starts_Self_Param;

   --  self_param: self, mut self, X self (X는 tribe와 수식자)
   function Parse_Self_Param return Node_Id is
      P    : Node := Fresh (N_Param);
      Path : Node := Fresh (N_Path);
      Seg  : Node := Fresh (N_Segment);
   begin
      P.Name := Idents.Intern ("self");
      P.Flags (F_Self) := True;
      Seg.Name := Idents.Intern ("selftype");
      Path.List := Make_List (Id_Vectors.To_Vector (Add (Seg), 1));
      if Peek in P_Amp | P_Dollar | P_Percent then
         declare
            R : Node := Fresh (N_Ref_Type);
         begin
            R.Op := Peek;
            Advance;
            loop
               case Peek is
                  when K_Volatile => R.Flags (F_Volatile) := True;
                  when K_Mut      => R.Flags (F_Mut) := True;
                  when K_Atomic   => R.Flags (F_Atomic) := True;
                  when others     => exit;
               end case;
               Advance;
            end loop;
            if Peek = P_LBracket then
               --  X[self]: self: X[selftype] (§9.2)
               Advance;
               Expect (K_Self);
               Expect (P_RBracket);
               P.Flags (F_Bracketed) := True;
               R.Kind := N_Slice_Type;
               R.A := Add (Path);
            else
               Expect (K_Self);
               R.A := Add (Path);
            end if;
            P.A := Add (R);
         end;
      else
         P.Flags (F_Mut) := Skip (K_Mut);
         Expect (K_Self);
         P.A := Add (Path);
      end if;
      return Add (P);
   end Parse_Self_Param;

   --  protocol 본문 안: 본문 없는 원형도 받는다 (§9.3)
   In_Protocol : Boolean := False;

   function Parse_Subroutine (Is_Proto : Boolean; Pub : Boolean)
                              return Node_Id
   is
      N      : Node := Fresh (N_Fn);
      Params : Id_Vectors.Vector;
   begin
      N.Flags (F_Pub) := Pub;
      if Skip (K_Extern) then
         N.Flags (F_Extern) := True;
         if Skip (P_LParen) then
            N.Name2 := Take_Ident;
            Expect (P_RParen);
         end if;
      end if;
      if Peek = K_Variadic then
         Advance;
         N.Flags (F_Variadic) := True;
         if Peek = P_LParen then
            --  variadic_clause (§4.2.3): 가변 바인딩
            declare
               P : Node := Fresh (N_Param);
            begin
               Advance;
               P.Name := Take_Ident;
               Expect (P_Colon);
               P.A := Parse_Type;
               Expect (P_RParen);
               N.D := Add (P);
            end;
         elsif not Is_Proto then
            Fail ("a variadic subroutine definition names its variadic"
                  & " binding: variadic(name: type)");
         end if;
      end if;
      if Skip (K_Airside) then
         N.Flags (F_Airside) := True;
      end if;
      Expect (K_Fn);
      N.Name := Take_Ident;
      if Peek = P_LBracket then
         N.P := Parse_Generic_Clause;
      end if;

      Expect (P_LParen);
      while Peek /= P_RParen loop
         declare
            P : Node := Fresh (N_Param);
         begin
            if Params.Is_Empty and then Starts_Self_Param then
               Params.Append (Parse_Self_Param);
               exit when not Skip (P_Comma);
               goto Next;
            end if;
            P.Flags (F_Mut) := Skip (K_Mut);
            if not Is_Proto or else
              (Peek = T_Ident and then Peek (1) = P_Colon)
            then
               P.Name := Take_Ident;
               Expect (P_Colon);
            end if;
            P.A := Parse_Type;
            Params.Append (Add (P));
         end;
         exit when not Skip (P_Comma);
         <<Next>>
      end loop;
      Expect (P_RParen);
      N.List := Make_List (Params);

      if Skip (P_Arrow) then
         if Peek = P_Bang then
            declare
               Never : constant Node := Fresh (N_Never_Type);
            begin
               Advance;
               N.A := Add (Never);
            end;
         else
            N.A := Parse_Type;
         end if;
      end if;
      if Peek = K_Routes then
         N.C := Parse_Routes;
      end if;
      declare
         W : constant Node_Id :=
           (if Peek = K_With then Parse_With else No_Node);
      begin
         if Is_Proto or else (In_Protocol and then Peek = P_Semi) then
            Expect (P_Semi);
         else
            N.B := Statements.Parse_Block;
         end if;
         declare
            Id : constant Node_Id := Add (N);
         begin
            if W /= No_Node then
               Fn_Withs.Include (Id, W);
            end if;
            return Id;
         end;
      end;
   end Parse_Subroutine;

   --  item_decoration (§4.15–§4.17): 장식을 모아 뒤따르는 항목에 붙인다.
   --  annotation은 뜻을 붙이지 않는다.
   type Decorations is record
      Inline, No_Inline, Has_Symbol : Boolean := False;
      Symbol : Ada.Strings.Unbounded.Unbounded_String;
      Pos    : Source_Map.Source_Pos;
      Any    : Boolean := False;
   end record;

   function Parse_Decorations return Decorations is
      D : Decorations;
   begin
      D.Pos := Fresh (N_None).Pos;
      loop
         case Peek is
            when T_Annotation =>
               Advance;
            when D_Inline =>
               if D.Inline then
                  Fail ("'#inline' stands at most once upon an item");
               end if;
               D.Inline := True;
               Advance;
            when D_No_Inline =>
               if D.No_Inline then
                  Fail ("'#no_inline' stands at most once upon an item");
               end if;
               D.No_Inline := True;
               Advance;
            when D_Symbol =>
               if D.Has_Symbol then
                  Fail ("'#symbol' stands at most once upon an item");
               end if;
               Advance;
               if Peek not in T_String | T_Raw_String then
                  Fail ("expected the external name");
               end if;
               D.Has_Symbol := True;
               D.Symbol := Ada.Strings.Unbounded.To_Unbounded_String
                 (Scanner.Literal_Content (Source, Current));
               Advance;
            when others =>
               exit;
         end case;
         D.Any := True;
      end loop;
      return D;
   end Parse_Decorations;

   --  장식을 항목에 붙이고 붙일 수 없는 곳이면 알린다 (§4.15, §4.16)
   procedure Decorate (It : Node_Id; D : Decorations) is
      N : Node := Nodes (Positive (It));
   begin
      if not D.Any then
         return;
      end if;
      if (D.Inline or else D.No_Inline)
        and then (N.Kind /= N_Fn or else N.B = No_Node)
      then
         Diagnostics.Error
           (D.Pos, "'#inline' and '#no_inline' stand only upon a subroutine"
            & " definition");
      elsif D.Inline and then D.No_Inline then
         Diagnostics.Error
           (D.Pos, "'#inline' and '#no_inline' shall not both stand upon"
            & " one subroutine");
      end if;
      if D.Has_Symbol and then N.Kind not in N_Fn | N_Static then
         Diagnostics.Error
           (D.Pos, "'#symbol' stands only upon a subroutine or a static"
            & " declaration");
      elsif D.Has_Symbol and then N.Kind = N_Static
        and then N.Flags (F_Const)
      then
         Diagnostics.Error
           (D.Pos, "'#symbol' shall not stand upon a constant");
      end if;
      N.Flags (F_Inline) := D.Inline;
      N.Flags (F_No_Inline) := D.No_Inline;
      N.Flags (F_Symbol) := D.Has_Symbol;
      N.Symbol_Text := D.Symbol;
      Nodes (Positive (It)) := N;
   end Decorate;

   --  dyn_decl (§10.5)
   function Parse_Extern return Node_Id is
      N     : Node := Fresh (N_Extern);
      Items : Id_Vectors.Vector;
   begin
      Advance;
      --  extern_decl: '#extern', [ '(', "xlat", ')' ] (§10.5)
      if Skip (P_LParen) then
         Expect (K_Xlat);
         Expect (P_RParen);
         N.Flags (F_Xlat) := True;
      end if;
      N.Flags (F_Pub) := Skip (K_Pub);
      N.Name := Take_Ident;
      Expect (P_LBrace);
      while Peek /= P_RBrace loop
         declare
            D   : constant Decorations := Parse_Decorations;
            Pub : constant Boolean := Skip (K_Pub);
         begin
            if Peek = K_Static then
               --  extern_static (§10.5): 초기식 없는 static, 밖의 저장
               declare
                  N : Node := Fresh (N_Static);
               begin
                  Advance;
                  N.Flags (F_Pub) := Pub;
                  N.Flags (F_Extern) := True;
                  N.Flags (F_Mut) := Skip (K_Mut);
                  N.Name := Take_Ident;
                  Expect (P_Colon);
                  N.A := Parse_Type;
                  Expect (P_Semi);
                  Items.Append (Add (N));
               end;
            else
               Items.Append (Parse_Subroutine (Is_Proto => True, Pub => Pub));
            end if;
            if D.Inline or else D.No_Inline then
               Diagnostics.Error
                 (D.Pos, "'#inline' and '#no_inline' stand only upon a"
                  & " subroutine definition");
            end if;
            Decorate (Items.Last_Element,
                      (D with delta Inline => False, No_Inline => False));
         end;
      end loop;
      Expect (P_RBrace);
      N.List := Make_List (Items);
      return Add (N);
   end Parse_Extern;

   function Is_Context_Word (Word : String) return Boolean is
     (Peek = T_Ident and then Current_Text = Word);

   --  with_single / with_curly (§4.12)
   function Parse_With return Node_Id is
      N     : Node := Fresh (N_With);
      Items : Id_Vectors.Vector;

      function Parse_With_Item return Node_Id is
         I : Node := Fresh (N_With_Item);
      begin
         if Peek = K_Copyable or else Peek = K_Variadic then
            I.Name := Idents.Intern (Current_Text);
            Advance;
         elsif Peek = K_Impl then
            --  subject_bound (§9.4.2)
            I.Name := Idents.Intern ("impl");
            Advance;
            I.A := Parse_Type;
            Expect (K_As);
            I.B := Parse_Path (In_Type => True);
         elsif Is_Context_Word ("inv") then
            I.Name := Take_Ident;
            Expect (P_Arrow);
            I.A := Parse_Type;
         elsif Is_Context_Word ("discrim") then
            I.Name := Take_Ident;
            Expect (P_LParen);
            I.A := Parse_Type;
            Expect (P_RParen);
         elsif Is_Context_Word ("align") then
            I.Name := Take_Ident;
            Expect (P_LParen);
            I.A := Expressions.Parse_Expression;
            Expect (P_RParen);
         elsif Is_Context_Word ("repr") then
            I.Name := Take_Ident;
            Expect (P_LParen);
            if Is_Context_Word ("pack") then
               I.Name2 := Take_Ident;
               Expect (P_LParen);
               I.A := Expressions.Parse_Expression;
               Expect (P_RParen);
            else
               I.Name2 := Take_Ident;
            end if;
            Expect (P_RParen);
         elsif Is_Context_Word ("destruct") then
            --  블록은 fn destruct($mut self) 본문이다 (§8.8)
            I.Name := Take_Ident;
            declare
               F    : Node := Fresh (N_Fn);
               P    : Node := Fresh (N_Param);
               R    : Node := Fresh (N_Ref_Type);
               Path : Node := Fresh (N_Path);
               Seg  : Node := Fresh (N_Segment);
            begin
               F.Name := Idents.Intern ("destruct");
               P.Name := Idents.Intern ("self");
               P.Flags (F_Self) := True;
               Seg.Name := Idents.Intern ("selftype");
               Path.List := Make_List (Id_Vectors.To_Vector (Add (Seg), 1));
               R.Op := P_Dollar;
               R.Flags (F_Mut) := True;
               R.A := Add (Path);
               P.A := Add (R);
               F.List := Make_List (Id_Vectors.To_Vector (Add (P), 1));
               F.B := Statements.Parse_Block;
               I.A := Add (F);
            end;
         else
            Fail ("expected with item");
         end if;
         return Add (I);
      end Parse_With_Item;

   begin
      Expect (K_With);
      if Skip (P_LBrace) then
         loop
            Items.Append (Parse_With_Item);
            exit when not Skip (P_Comma) or else Peek = P_RBrace;
         end loop;
         Expect (P_RBrace);
         N.Flags (F_Braces) := True;
      else
         Items.Append (Parse_With_Item);
      end if;
      N.List := Make_List (Items);
      return Add (N);
   end Parse_With;

   --  composite_form (§4.6). Named는 이름 있는 필드 형태인지.
   procedure Parse_Composite_Form (Fields : out List_Id; Named : out Boolean)
   is
      Items : Id_Vectors.Vector;
      Ahead : Natural := 0;
   begin
      Expect (P_LBrace);
      while Peek (Ahead) in K_Pub | K_Airside | K_Mut loop
         Ahead := Ahead + 1;
      end loop;
      Named := (Peek (Ahead) = T_Ident and then Peek (Ahead + 1) = P_Colon)
        or else Peek (Ahead) = P_Question;
      loop
         declare
            F : Node := Fresh (N_Field_Decl);
         begin
            loop
               case Peek is
                  when K_Pub     => F.Flags (F_Pub) := True;
                  when K_Airside => F.Flags (F_Airside) := True;
                  when K_Mut     => F.Flags (F_Mut) := True;
                  when others    => exit;
               end case;
               Advance;
            end loop;
            if Named then
               if Skip (P_Question) then
                  F.Flags (F_Pad) := True;
               else
                  F.Name := Take_Ident;
               end if;
               Expect (P_Colon);
            end if;
            F.A := Parse_Type;
            if Skip (P_Eq) then
               F.B := Expressions.Parse_Expression;
            end if;
            Items.Append (Add (F));
         end;
         exit when not Skip (P_Comma) or else Peek = P_RBrace;
      end loop;
      Expect (P_RBrace);
      Fields := Make_List (Items);
   end Parse_Composite_Form;

   --  [ with_single, ';' | with_curly ]
   procedure Parse_Trailing_With (N : in out Node; Required_Semi : Boolean)
   is
   begin
      if Peek = K_With then
         N.C := Parse_With;
         if not Nodes (Positive (N.C)).Flags (F_Braces) then
            Expect (P_Semi);
         end if;
      elsif Required_Semi then
         Expect (P_Semi);
      end if;
   end Parse_Trailing_With;

   --  struct_decl (§4.7)
   function Parse_Struct (Pub : Boolean) return Node_Id is
      N : Node := Fresh (N_Struct);
   begin
      N.Flags (F_Pub) := Pub;
      Expect (K_Struct);
      N.Name := Take_Ident;
      if Peek = P_LBracket then
         N.P := Parse_Generic_Clause;
      end if;
      if Peek = P_LBrace then
         declare
            Named : Boolean;
         begin
            Parse_Composite_Form (N.List, Named);
            N.Flags (F_Named) := Named;
         end;
         Parse_Trailing_With (N, Required_Semi => False);
      else
         N.Flags (F_Unit) := True;
         Parse_Trailing_With (N, Required_Semi => True);
      end if;
      return Add (N);
   end Parse_Struct;

   --  discrim_value = [ sign, ws ], integer_literal ;  부호는 철자에 붙인다
   function Parse_Discrim_Value return Node_Id is
      N    : Node := Fresh (N_Int_Lit);
      Sign : String := " ";
   begin
      if Peek in P_Minus | P_Plus then
         Sign := (if Peek = P_Minus then "-" else " ");
         Advance;
      end if;
      if Peek /= T_Int then
         Fail ("expected integer literal");
      end if;
      N.Text := Ada.Strings.Unbounded.To_Unbounded_String
        ((if Sign = "-" then "-" else "") & Current_Text);
      Advance;
      if Skip (P_Tilde) then
         N.A := Parse_Path (In_Type => True);
      end if;
      return Add (N);
   end Parse_Discrim_Value;

   --  variant (§4.8)
   function Parse_Variant return Node_Id is
      V : Node := Fresh (N_Variant);
   begin
      V.Name := Take_Ident;
      if Peek = P_LBrace then
         declare
            Named : Boolean;
         begin
            Parse_Composite_Form (V.List, Named);
            V.Flags (F_Named) := Named;
         end;
      else
         V.Flags (F_Unit) := True;
      end if;
      if Skip (P_Eq) then
         if Skip (K_Wild) then
            V.Flags (F_Wild) := True;
            if Skip (P_LParen) then
               V.A := Parse_Discrim_Value;
               Expect (P_RParen);
            end if;
         else
            V.A := Parse_Discrim_Value;
         end if;
      end if;
      return Add (V);
   end Parse_Variant;

   --  enum_decl (§4.8), contract_decl (§7.2)
   function Parse_Variant_Type (Pub : Boolean) return Node_Id is
      Is_Contract : constant Boolean := Peek = K_Contract;
      N : Node := Fresh (if Is_Contract then N_Contract else N_Enum);
      Variants : Id_Vectors.Vector;
   begin
      N.Flags (F_Pub) := Pub;
      Advance;
      if Is_Contract then
         N.Flags (F_Inverted) := Skip (P_Bang);
      end if;
      N.Name := Take_Ident;
      if Peek = P_LBracket then
         N.P := Parse_Generic_Clause;
      end if;
      Expect (P_LBrace);
      while Peek /= P_RBrace loop
         Variants.Append (Parse_Variant);
         exit when not Skip (P_Comma);
      end loop;
      Expect (P_RBrace);
      N.List := Make_List (Variants);
      Parse_Trailing_With (N, Required_Semi => False);
      return Add (N);
   end Parse_Variant_Type;

   function Parse_Undecorated return Node_Id;

   function Parse_Item return Node_Id is
      D : constant Decorations := Parse_Decorations;
      N : constant Node_Id := Parse_Undecorated;
   begin
      Decorate (N, D);
      return N;
   end Parse_Item;

   function Parse_Undecorated return Node_Id is
   begin
      case Peek is
         when D_Extern =>
            return Parse_Extern;
         when D_Add =>
            --  add_decl (§10.4)
            declare
               N       : Node := Fresh (N_Add);
               Entries : Id_Vectors.Vector;
               Prefix  : Idents.Ident := Idents.No_Ident;

               procedure Entry_At is
                  E : Node := Fresh (N_Add_Entry);
               begin
                  if Peek not in T_String | T_Raw_String then
                     Fail ("expected a source path");
                  end if;
                  E.Text := Ada.Strings.Unbounded.To_Unbounded_String
                    (Scanner.Literal_Content (Source, Current));
                  Advance;
                  Expect (K_As);
                  E.Name := Take_Ident;
                  E.Name2 := Prefix;
                  Entries.Append (Add (E));
               end Entry_At;
            begin
               Advance;
               N.Flags (F_Pub) := Skip (K_Pub);
               if Peek = T_Ident then
                  Prefix := Take_Ident;
                  Expect (P_Colon_Colon);
               end if;
               if Skip (P_LBrace) then
                  loop
                     Entry_At;
                     exit when not Skip (P_Comma) or else Peek = P_RBrace;
                  end loop;
                  Expect (P_RBrace);
               else
                  Entry_At;
               end if;
               Expect (P_Semi);
               N.List := Make_List (Entries);
               return Add (N);
            end;
         when D_Path =>
            --  path_decl (§10.6)
            declare
               N : Node := Fresh (N_Path_Decl);
            begin
               Advance;
               N.Flags (F_Pub) := Skip (K_Pub);
               if Peek not in T_String | T_Raw_String then
                  Fail ("expected a source path");
               end if;
               N.Text := Ada.Strings.Unbounded.To_Unbounded_String
                 (Scanner.Literal_Content (Source, Current));
               Advance;
               Expect (K_As);
               N.Name := Take_Ident;
               Expect (P_Semi);
               return Add (N);
            end;
         when others =>
            null;
      end case;

      declare
         Pub : constant Boolean := Skip (K_Pub);
      begin
         if Peek = K_Static
           or else (Peek = K_Extern and then Peek (1) = K_Static)
         then
            --  static_decl (§4.5)
            declare
               N : Node := Fresh (N_Static);
            begin
               N.Flags (F_Pub) := Pub;
               N.Flags (F_Extern) := Skip (K_Extern);
               Expect (K_Static);
               N.Flags (F_Mut) := Skip (K_Mut);
               if not Skip (P_Question) then
                  N.Name := Take_Ident;
               end if;
               if Skip (P_Colon) then
                  N.A := Parse_Type;
               end if;
               Expect (P_Eq);
               N.B := Expressions.Parse_Expression;
               Expect (P_Semi);
               return Add (N);
            end;
         end if;
         case Peek is
            when K_Fn | K_Extern | K_Variadic | K_Airside =>
               return Parse_Subroutine (Is_Proto => False, Pub => Pub);
            when K_Const =>
               --  const_decl (§4.4): 초기식은 번역 시점에 평가한다
               declare
                  N : Node := Fresh (N_Static);
               begin
                  Advance;
                  N.Flags (F_Pub) := Pub;
                  N.Flags (F_Const) := True;
                  if not Skip (P_Question) then
                     N.Name := Take_Ident;
                  end if;
                  if Skip (P_Colon) then
                     N.A := Parse_Type;
                  end if;
                  Expect (P_Eq);
                  N.B := Expressions.Parse_Expression;
                  Expect (P_Semi);
                  return Add (N);
               end;
            when K_Struct =>
               return Parse_Struct (Pub);
            when K_Enum | K_Contract =>
               return Parse_Variant_Type (Pub);
            when K_Type =>
               --  type_alias_decl (§4.9)
               declare
                  N : Node := Fresh (N_Type_Alias);
               begin
                  Advance;
                  N.Flags (F_Pub) := Pub;
                  N.Name := Take_Ident;
                  if Peek = P_LBracket then
                     N.P := Parse_Generic_Clause;
                  end if;
                  Expect (P_Eq);
                  N.A := Parse_Type;
                  Expect (P_Semi);
                  return Add (N);
               end;
            when K_Use =>
               --  use_decl (§4.13.2): 트리를 펼쳐 항목마다 온전한 경로로
               declare
                  N       : Node := Fresh (N_Use);
                  Entries : Id_Vectors.Vector;

                  procedure Tree (Prefix : Id_Vectors.Vector) is
                     Segs : Id_Vectors.Vector := Prefix;
                  begin
                     loop
                        if Peek = P_Star then
                           Advance;
                           declare
                              E : Node := Fresh (N_Use_Entry);
                              P : Node := Fresh (N_Path);
                           begin
                              P.List := Make_List (Segs);
                              E.A := Add (P);
                              E.Flags (F_Ellipsis) := True;
                              Entries.Append (Add (E));
                           end;
                           return;
                        elsif Peek = P_LBrace then
                           Advance;
                           while Peek /= P_RBrace loop
                              Tree (Segs);
                              exit when not Skip (P_Comma);
                           end loop;
                           Expect (P_RBrace);
                           return;
                        end if;
                        declare
                           Seg : Node := Fresh (N_Segment);
                        begin
                           case Peek is
                              when T_Ident =>
                                 Seg.Name := Take_Ident;
                              when K_Super =>
                                 Seg.Name := Idents.Intern ("super");
                                 Advance;
                              when K_Srcroot =>
                                 Seg.Name := Idents.Intern ("srcroot");
                                 Advance;
                              when K_Selftype =>
                                 Seg.Name := Idents.Intern ("selftype");
                                 Advance;
                              when others =>
                                 Fail ("expected path");
                           end case;
                           Segs.Append (Add (Seg));
                        end;
                        exit when not Skip (P_Colon_Colon);
                     end loop;
                     declare
                        E : Node := Fresh (N_Use_Entry);
                        P : Node := Fresh (N_Path);
                     begin
                        P.List := Make_List (Segs);
                        E.A := Add (P);
                        E.Name :=
                          (if Skip (K_As) then Take_Ident
                           else Nodes (Positive (Segs.Last_Element)).Name);
                        Entries.Append (Add (E));
                     end;
                  end Tree;
               begin
                  Advance;
                  N.Flags (F_Pub) := Pub;
                  Tree (Id_Vectors.Empty_Vector);
                  Expect (P_Semi);
                  N.List := Make_List (Entries);
                  return Add (N);
               end;
            when K_Module =>
               --  module_decl (§10.7): 안의 항목은 단위로 끌어올린다
               declare
                  N    : Node := Fresh (N_Module);
                  Self : Node_Id;
               begin
                  Advance;
                  N.Flags (F_Pub) := Pub;
                  N.Name := Take_Ident;
                  Self := Add (N);
                  Expect (P_LBrace);
                  Open_Namespaces.Append (Self);
                  while Peek /= P_RBrace and then Peek /= T_EOF loop
                     declare
                        It : constant Node_Id := Parse_Item;
                     begin
                        Local_Items.Append (It);
                        Owners.Append (Owner_Entry'(It, Self));
                     end;
                  end loop;
                  Open_Namespaces.Delete_Last;
                  Expect (P_RBrace);
                  return Self;
               end;
            when K_Impl =>
               declare
                  N     : Node := Fresh (N_Impl);
                  Items : Id_Vectors.Vector;
               begin
                  Advance;
                  if Peek = P_LParen then
                     --  impl_generic_params: generic_clause를 괄호로
                     N.P := Parse_Generic_Clause (P_LParen, P_RParen);
                  end if;
                  N.A := Parse_Type;
                  if Skip (K_As) then
                     N.B := Parse_Path (In_Type => True);
                  end if;
                  Expect (P_LBrace);
                  while Peek /= P_RBrace loop
                     declare
                        D        : constant Decorations := Parse_Decorations;
                        Item_Pub : constant Boolean := Skip (K_Pub);
                     begin
                        if Peek = K_Const then
                           --  implanted_const_def (§9.1)
                           declare
                              C : Node := Fresh (N_Static);
                           begin
                              Advance;
                              C.Flags (F_Pub) := Item_Pub;
                              C.Flags (F_Const) := True;
                              C.Name := Take_Ident;
                              if Skip (P_Colon) then
                                 C.A := Parse_Type;
                              end if;
                              Expect (P_Eq);
                              C.B := Expressions.Parse_Expression;
                              Expect (P_Semi);
                              Items.Append (Add (C));
                           end;
                        else
                           Items.Append (Parse_Subroutine (Is_Proto => False,
                                                           Pub => Item_Pub));
                        end if;
                        Decorate (Items.Last_Element, D);
                     end;
                  end loop;
                  Expect (P_RBrace);
                  N.List := Make_List (Items);
                  return Add (N);
               end;
            when K_Protocol =>
               declare
                  N     : Node := Fresh (N_Protocol);
                  Items : Id_Vectors.Vector;
               begin
                  Advance;
                  N.Flags (F_Pub) := Pub;
                  N.Name := Take_Ident;
                  if Peek = P_LBracket then
                     N.P := Parse_Generic_Clause;
                  end if;
                  if Skip (P_Colon) then
                     declare
                        G      : Node := Fresh (N_Gen_Param);
                        Bounds : Id_Vectors.Vector;
                     begin
                        loop
                           declare
                              B : Node := Fresh (N_Bound);
                           begin
                              if Peek in K_Numeric | K_Integer | K_Primitive
                                       | K_Copyable | K_Variadic | K_Atomic
                                       | K_Transact
                              then
                                 B.Name := Idents.Intern (Current_Text);
                                 Advance;
                              else
                                 B.A := Parse_Path (In_Type => True);
                              end if;
                              Bounds.Append (Add (B));
                           end;
                           exit when not Skip (P_Plus);
                        end loop;
                        G.List := Make_List (Bounds);
                        N.A := Add (G);
                     end;
                  end if;
                  Expect (P_LBrace);
                  In_Protocol := True;
                  while Peek /= P_RBrace loop
                     declare
                        D : constant Decorations := Parse_Decorations;
                     begin
                        declare
                           Item_Pub : constant Boolean := Skip (K_Pub);
                        begin
                           if Peek = K_Const then
                              --  implanted_const (§9.3): 기본 식은 없어도
                              --  된다
                              declare
                                 C : Node := Fresh (N_Static);
                              begin
                                 Advance;
                                 C.Flags (F_Pub) := Item_Pub;
                                 C.Flags (F_Const) := True;
                                 C.Name := Take_Ident;
                                 Expect (P_Colon);
                                 C.A := Parse_Type;
                                 if Skip (P_Eq) then
                                    C.B := Expressions.Parse_Expression;
                                 end if;
                                 Expect (P_Semi);
                                 Items.Append (Add (C));
                              end;
                           else
                              Items.Append
                                (Parse_Subroutine (Is_Proto => False,
                                                   Pub => Item_Pub));
                           end if;
                        end;
                        Decorate (Items.Last_Element, D);
                     end;
                  end loop;
                  In_Protocol := False;
                  Expect (P_RBrace);
                  N.List := Make_List (Items);
                  return Add (N);
               end;
            when K_Instruct =>
               return Statements.Parse_Global_Instruct;
            when K_Trap =>
               --  trap 처리기: fn() -> !의 본문 (§7.10.1)
               declare
                  N     : Node := Fresh (N_Fn);
                  Never : constant Node := Fresh (N_Never_Type);
               begin
                  Advance;
                  N.Name := Idents.Intern ("trap");
                  N.Flags (F_Static) := True;   --  처리기 표시
                  N.A := Add (Never);
                  N.B := Statements.Parse_Block;
                  return Add (N);
               end;
            when others =>
               Fail ("expected item");
         end case;
      end;
   end Parse_Undecorated;

end Declarations;
