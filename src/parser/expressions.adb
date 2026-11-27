with Ada.Strings.Unbounded;
with Declarations;
with Idents;
with Parser;
with Scanner;
with Statements;
with Tokens;

package body Expressions is

   use AST;
   use Parser;
   use Tokens;

   --  §6.14의 이항 연산자 결합력. 클수록 강하다. 0은 이항 연산자 아님.
   type Assoc is (Leading, Non_Assoc);

   type Binding is record
      Power : Natural := 0;
      Kind  : Assoc   := Leading;
   end record;

   Cast_Power : constant := 17;

   function Binary_Binding (K : Token_Kind) return Binding is
     (case K is
        when P_Star | P_Slash | P_Percent | P_Star_Pipe | P_Slash_Pipe =>
           (16, Leading),
        when P_Star_At => (15, Non_Assoc),
        when P_Plus | P_Minus | P_Plus_Pipe | P_Minus_Pipe =>
           (14, Leading),
        when P_Plus_At => (13, Non_Assoc),
        when P_Shl | P_Shr => (12, Leading),
        when P_Amp => (11, Leading),
        when P_Caret => (10, Leading),
        when P_Pipe => (9, Leading),
        when P_Eq_Eq | P_Ne | P_Lt | P_Gt | P_Le | P_Ge => (8, Non_Assoc),
        when K_And => (7, Leading),
        when K_Xor => (6, Leading),
        when K_Or => (5, Leading),
        when P_Cas => (4, Non_Assoc),
        when P_Eq | P_Plus_Eq | P_Minus_Eq | P_Star_Eq | P_Slash_Eq
           | P_Percent_Eq | P_Plus_Pipe_Eq | P_Minus_Pipe_Eq
           | P_Star_Pipe_Eq | P_Slash_Pipe_Eq | P_Amp_Eq | P_Pipe_Eq
           | P_Caret_Eq | P_Shl_Eq | P_Shr_Eq =>
           (2, Non_Assoc),
        when others => (0, Leading));

   function Is_Assignment (K : Token_Kind) return Boolean is
     (Binary_Binding (K).Power = 2);

   function Parse_Binary (Min_Power : Natural) return Node_Id;

   function Literal (Kind : Node_Kind) return Node_Id is
      N : Node := Fresh (Kind);
   begin
      if Kind in N_Char_Lit | N_String_Lit then
         N.Text := Ada.Strings.Unbounded.To_Unbounded_String
           (Scanner.Literal_Content (Source, Current));
      else
         N.Text := Ada.Strings.Unbounded.To_Unbounded_String (Current_Text);
      end if;
      Advance;
      --  타입 접미사: [ ws, '~', ws, single_path ]  (§3.5.1)
      if Kind in N_Int_Lit | N_Float_Lit and then Skip (P_Tilde) then
         N.A := Declarations.Parse_Path (In_Type => True);
      end if;
      return Add (N);
   end Literal;

   --  '{' [ expression_list | field_init_list ] '}'
   function Construction_Items return List_Id is
      Items : Id_Vectors.Vector;
   begin
      Expect (P_LBrace);
      while Peek /= P_RBrace loop
         if Peek = P_Dot and then Peek (1) = T_Ident and then Peek (2) = P_Eq
         then
            declare
               F : Node := Fresh (N_Field_Init);
            begin
               Advance;
               F.Name := Take_Ident;
               Expect (P_Eq);
               F.A := Parse_Expression;
               Items.Append (Add (F));
            end;
         else
            Items.Append (Parse_Expression);
         end if;
         exit when not Skip (P_Comma);
      end loop;
      Expect (P_RBrace);
      return Make_List (Items);
   end Construction_Items;

   function Parse_Primary return Node_Id is
   begin
      case Peek is
         when T_Int =>
            return Literal (N_Int_Lit);
         when T_Float =>
            return Literal (N_Float_Lit);
         when T_Char =>
            return Literal (N_Char_Lit);
         when T_String | T_Raw_String =>
            return Literal (N_String_Lit);

         when T_Ident | K_Super | K_Srcroot | K_Selftype =>
            if Statements.Starts_Label then
               --  레이블 있는 구성 (§7.9)
               declare
                  Ignored : Boolean;
               begin
                  return Statements.Parse_Control (Ignored);
               end;
            end if;
            declare
               N : Node := Fresh (N_Name);
            begin
               N.A := Declarations.Parse_Path (In_Type => False);
               if Peek = P_Colon_Colon and then Peek (1) = K_Wild then
                  --  wild_construction (§6.2.4)
                  Advance;
                  Advance;
                  N.Kind := N_Wild_Construct;
               elsif Peek = P_Dot and then Peek (1) = P_LBrace then
                  --  composite_construction (§6.2.3)
                  Advance;
                  N.Kind := N_Construct;
                  N.Flags (F_Braces) := True;
                  N.List := Construction_Items;
               end if;
               return Add (N);
            end;

         when P_LParen =>
            Advance;
            declare
               E : constant Node_Id := Parse_Expression;
            begin
               if Skip (K_Impl) then
                  declare
                     Q : Node := Fresh (N_Qualified);
                  begin
                     Q.Pos := Nodes (Positive (E)).Pos;
                     Q.A := E;
                     Q.B := Declarations.Parse_Path (In_Type => True);
                     Expect (P_RParen);
                     if Peek = P_Colon_Colon then
                        --  (T impl P)::item (§9.2.1): 경로의 첫 단계
                        if Nodes (Positive (E)).Kind /= N_Name then
                           Fail ("expected a type before 'impl'");
                        end if;
                        declare
                           Seg  : Node := Fresh (N_Qual_Segment);
                           Path : Node := Fresh (N_Path);
                           Segs : Id_Vectors.Vector;
                           Rest : Node_Id;
                           N    : Node := Fresh (N_Name);
                        begin
                           Seg.A := Nodes (Positive (E)).A;   --  타입 경로
                           Seg.B := Q.B;
                           Segs.Append (Add (Seg));
                           Advance;
                           Rest := Declarations.Parse_Path (In_Type => False);
                           declare
                              L : constant List_Id :=
                                Nodes (Positive (Rest)).List;
                           begin
                              for I in 1 .. L.Count loop
                                 Segs.Append (Item (L, I));
                              end loop;
                           end;
                           Path.List := Make_List (Segs);
                           N.A := Add (Path);
                           return Add (N);
                        end;
                     elsif Peek /= P_Dot then
                        Fail ("expected '.' after a qualified receiver");
                     end if;
                     return Add (Q);
                  end;
               end if;
               Expect (P_RParen);
               Nodes (Positive (E)).Flags (F_Paren) := True;
               return E;
            end;

         when P_LBracket =>
            --  array_construction, repeat_construction (§6.2.5)
            declare
               N     : Node := Fresh (N_Array_Con);
               Items : Id_Vectors.Vector;
            begin
               Advance;
               if not Skip (P_RBracket) then
                  Items.Append (Parse_Expression);
                  if Skip (P_Semi) then
                     N.Kind := N_Repeat;
                     N.A := Items.First_Element;
                     N.B := Parse_Expression;
                     Expect (P_RBracket);
                     return Add (N);
                  end if;
                  while Skip (P_Comma) loop
                     exit when Peek = P_RBracket;
                     Items.Append (Parse_Expression);
                  end loop;
                  Expect (P_RBracket);
               end if;
               N.List := Make_List (Items);
               return Add (N);
            end;
         when P_Dot =>
            --  anon_struct_construction (§6.2.6)
            declare
               N : Node := Fresh (N_Anon);
            begin
               Advance;
               if Peek /= P_LBrace then
                  Fail ("expected '{'");
               end if;
               N.List := Construction_Items;
               if N.List.Count = 0 then
                  Fail ("an anonymous struct has at least one field");
               end if;
               return Add (N);
            end;
         when K_Self =>
            --  self는 self 매개변수의 이름이다 (§9.2)
            declare
               N    : Node := Fresh (N_Name);
               Path : Node := Fresh (N_Path);
               Seg  : Node := Fresh (N_Segment);
            begin
               Advance;
               Seg.Name := Idents.Intern ("self");
               Path.List := Make_List (Id_Vectors.To_Vector (Add (Seg), 1));
               N.A := Add (Path);
               return Add (N);
            end;
         when K_Trap =>
            declare
               N : constant Node := Fresh (N_Trap);
            begin
               Advance;
               return Add (N);
            end;
         when K_Unwritten =>
            declare
               N : constant Node := Fresh (N_Unwritten);
            begin
               Advance;
               return Add (N);
            end;
         when K_Cellbits =>
            --  cellbits (§5.3.1): 이 구현의 프로그램 기계와 번역 기계의
            --  셀 폭은 모두 8이고, 중재 기계는 그 큰 쪽이다 (§6.11.2)
            declare
               N : Node := Fresh (N_Int_Lit);
            begin
               Advance;
               if Skip (P_Colon_Colon) then
                  if Peek in K_Xlat | K_Arbit
                    or else (Peek = T_Ident and then Current_Text = "prog")
                  then
                     Advance;
                  else
                     Fail ("expected prog, xlat, or arbit");
                  end if;
               end if;
               N.Text := Ada.Strings.Unbounded.To_Unbounded_String ("8");
               N.Flags (F_Cellbits) := True;
               return Add (N);
            end;
         when K_Volatile | K_Guard =>
            --  ordering fence (§8.4.2)
            declare
               N    : Node := Fresh (N_Fence);
               Props : array (0 .. 3) of Boolean := [others => False];
               procedure Add (Bits : Natural) is
               begin
                  for K in Props'Range loop
                     if Bits / 2 ** K mod 2 = 1 then
                        Props (K) := True;
                     end if;
                  end loop;
               end Add;
               Mask : Natural := 0;
            begin
               N.Op := Peek;
               Advance;
               while Skip (P_Dot) loop
                  declare
                     W : constant String := Idents.Image (Take_Ident);
                  begin
                     if W = "rl" or else W = "lr" then
                        Add (1);
                     elsif W = "rs" or else W = "sr" then
                        Add (2);
                     elsif W = "wl" or else W = "lw" then
                        Add (4);
                     elsif W = "ws" or else W = "sw" then
                        Add (8);
                     elsif W = "r" then
                        Add (3);
                     elsif W = "w" then
                        Add (12);
                     elsif W = "l" then
                        Add (5);
                     elsif W = "s" then
                        Add (10);
                     else
                        Fail ("unknown fence word '" & W & "'");
                     end if;
                  end;
               end loop;
               Expect (P_LParen);
               Expect (P_RParen);
               for K in Props'Range loop
                  if Props (K) then
                     Mask := Mask + 2 ** K;
                  end if;
               end loop;
               N.Sym := (if Mask = 0 then 15 else Mask);
               return Add (N);
            end;

         when others =>
            if Statements.Starts_Control then
               declare
                  Ignored : Boolean;
               begin
                  return Statements.Parse_Control (Ignored);
               end;
            end if;
            Fail ("expected expression");
      end case;
   end Parse_Primary;

   function Parse_Postfix (Operand : Node_Id) return Node_Id is
      E : Node_Id := Operand;
   begin
      loop
         case Peek is
            when P_LParen =>
               declare
                  N    : Node := Fresh (N_Call);
                  Args : Id_Vectors.Vector;
               begin
                  Advance;
                  N.A := E;
                  while Peek /= P_RParen loop
                     Args.Append (Parse_Expression);
                     exit when not Skip (P_Comma);
                  end loop;
                  Expect (P_RParen);
                  N.List := Make_List (Args);
                  E := Add (N);
               end;

            when P_Dot =>
               declare
                  N : Node := Fresh (N_Field);
               begin
                  Advance;
                  N.A := E;
                  if Peek = T_Int then
                     N.Text := Ada.Strings.Unbounded.To_Unbounded_String
                       (Current_Text);
                     Advance;
                  else
                     N.Name := Take_Ident;
                  end if;
                  if Peek = P_LBracket then
                     --  e.m[T, …](args) (§6.3.3, §4.10): 타입 인자는 List
                     declare
                        Args : Id_Vectors.Vector;
                     begin
                        Advance;
                        loop
                           Args.Append (Declarations.Parse_Generic_Arg);
                           exit when not Skip (P_Comma)
                             or else Peek = P_RBracket;
                        end loop;
                        Expect (P_RBracket);
                        N.List := Make_List (Args);
                        if Peek /= P_LParen then
                           Fail ("expected '(' after the generic arguments"
                                 & " of a method");
                        end if;
                     end;
                  end if;
                  --  e.m(args)는 메서드 호출 (§6.3.3): 뒤의 '('가 호출로
                  --  만든다
                  E := Add (N);
               end;

            when P_Question =>
               --  contract propagation (§6.3.4)
               declare
                  N : Node := Fresh (N_Propagate);
               begin
                  Advance;
                  N.A := E;
                  E := Add (N);
               end;
            when P_LBracket =>
               Unimplemented ("generic arguments (§4.10)");
            when others =>
               return E;
         end case;
      end loop;
   end Parse_Postfix;

   function Is_Intrinsic_Token (Ahead : Natural) return Boolean is
     (Peek (Ahead) = T_Operand
      and then Text_Ahead (Ahead) in "'size" | "'align" | "'offset"
                                     | "'bound");

   --  type_intrinsic (§6.13): 타입 뒤에 'size 등. 문장 안에서 그런 토큰이
   --  보일 때만 타입으로 시험 삼아 읽어 본다.
   function Try_Intrinsic return Node_Id is
      Depth : Integer := 0;
      K     : Natural := 0;
   begin
      loop
         case Peek (K) is
            when T_EOF => return No_Node;
            when P_LParen | P_LBracket | P_LBrace => Depth := Depth + 1;
            when P_RParen | P_RBracket | P_RBrace =>
               Depth := Depth - 1;
               exit when Depth < 0;
            when P_Semi => exit when Depth <= 0;
            when others => null;
         end case;
         exit when Is_Intrinsic_Token (K);
         K := K + 1;
      end loop;
      if not Is_Intrinsic_Token (K) then
         return No_Node;
      end if;
      declare
         At_Start : constant Positive := Mark;
         T        : Node_Id := No_Node;
      begin
         Quiet := True;
         begin
            T := Declarations.Parse_Type;
         exception
            when Syntax_Error =>
               T := No_Node;
         end;
         Quiet := False;
         if T = No_Node or else not Is_Intrinsic_Token (0) then
            Rewind (At_Start);
            return No_Node;
         end if;
         declare
            N    : Node := Fresh (N_Intrinsic);
            Word : constant String := Current_Text;
         begin
            N.A := T;
            N.Name := Idents.Intern (Word (Word'First + 1 .. Word'Last));
            Advance;
            if Word = "'offset" then
               Expect (P_LParen);
               if Peek = T_Ident then
                  N.Name2 := Take_Ident;
               end if;
               Expect (P_Dot);
               if Peek = T_Int then
                  N.Text := Ada.Strings.Unbounded.To_Unbounded_String
                    (Current_Text);
                  N.Flags (F_Index) := True;
                  Advance;
               else
                  N.Text := Ada.Strings.Unbounded.To_Unbounded_String
                    (Idents.Image (Take_Ident));
               end if;
               Expect (P_RParen);
            elsif Word = "'bound" then
               Expect (P_LParen);
               if Peek in K_Numeric | K_Integer | K_Primitive | K_Copyable
                        | K_Variadic | K_Atomic | K_Transact | K_Type
               then
                  N.Name2 := Idents.Intern (Current_Text);
                  Advance;
               else
                  N.B := Declarations.Parse_Path (In_Type => True);
               end if;
               Expect (P_RParen);
            end if;
            N.Op := T_EOF;
            if Skip (P_Colon_Colon) then
               if Peek in K_Xlat | K_Arbit
                 or else (Peek = T_Ident and then Current_Text = "prog")
               then
                  N.Op := Peek;
                  Advance;
               else
                  Fail ("expected prog, xlat, or arbit");
               end if;
            end if;
            return Add (N);
         end;
      end;
   exception
      when Syntax_Error =>
         Quiet := False;
         raise;
   end Try_Intrinsic;

   --  전위 연산자 (§6.4)
   function Parse_Unary return Node_Id is
   begin
      if Peek in T_Ident | K_Selftype | K_Super | K_Srcroot | P_Amp
               | P_Dollar | P_Percent | P_LBracket | P_Dot | K_Fn | K_Dyn
               | K_Extern | K_Variadic | K_Airside | P_Question
      then
         declare
            I : constant Node_Id := Try_Intrinsic;
         begin
            if I /= No_Node then
               return I;
            end if;
         end;
      end if;
      case Peek is
         when P_Minus | P_Plus | P_Bang | P_Star =>
            declare
               N : Node := Fresh (N_Unary);
            begin
               N.Op := Peek;
               Advance;
               N.A := Parse_Unary;
               return Add (N);
            end;

         when P_Amp | P_Dollar | P_Percent =>
            declare
               N : Node := Fresh (N_Unary);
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
               N.A := Parse_Unary;
               return Add (N);
            end;

         when others =>
            return Parse_Postfix (Parse_Primary);
      end case;
   end Parse_Unary;

   function Parse_Binary (Min_Power : Natural) return Node_Id is
      Left      : Node_Id := Parse_Unary;
      Last_Non  : Natural := 0;  --  직전에 쓴 비결합 연산자의 결합력
   begin
      loop
         --  while의 continuation 'and then' (§7.5.1)
         exit when Peek = K_And and then Peek (1) = K_Then;
         if Peek = K_As and then Cast_Power >= Min_Power then
            declare
               N : Node := Fresh (N_Cast);
            begin
               Advance;
               N.A := Left;
               N.Flags (F_Reinterpret) := Skip (P_Bang);
               N.B := Declarations.Parse_Type;
               Left := Add (N);
            end;
         else
            declare
               Op : constant Token_Kind := Peek;
               B  : constant Binding := Binary_Binding (Op);
            begin
               exit when B.Power = 0 or else B.Power < Min_Power;
               if B.Kind = Non_Assoc and then Last_Non = B.Power then
                  Fail ("operator '" & Spelling (Op)
                        & "' is not associative");
               end if;
               if Op = P_Cas then
                  --  target >.< expected then new (§8.6)
                  declare
                     N : Node := Fresh (N_Cas);
                  begin
                     Advance;
                     N.A := Left;
                     N.B := Parse_Binary (B.Power + 1);
                     Expect (K_Then);
                     N.C := Parse_Binary (B.Power + 1);
                     Left := Add (N);
                  end;
                  Last_Non := B.Power;
                  goto Next;
               end if;
               declare
                  N : Node := Fresh
                    (if Is_Assignment (Op) then N_Assign else N_Binary);
               begin
                  Advance;
                  N.Op := Op;
                  N.A := Left;
                  N.B := Parse_Binary (B.Power + 1);
                  Left := Add (N);
               end;
               Last_Non := (if B.Kind = Non_Assoc then B.Power else 0);
            end;
         end if;
         <<Next>>
      end loop;
      return Left;
   end Parse_Binary;

   function Parse_Expression return Node_Id is (Parse_Binary (1));

end Expressions;
