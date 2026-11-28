with Strip;
with Diagnostics;
with Ada.Strings.Unbounded;
with Declarations;
with Expressions;
with Idents;
with Parser;
with Patterns;
with Tokens;

package body Statements is

   use AST;
   use Parser;
   use Tokens;
   use type Idents.Ident;

   function Starts_Label return Boolean is
     (Peek = T_Ident and then Peek (1) = P_Colon
      and then Peek (2) in P_LBrace | K_Loop | K_While | K_If | K_Match);

   --  contract 이름[…] 뒤: 짝이 맞는 ']' 다음 토큰이 선언을 잇는가
   function Contract_Decl_After_Bracket return Boolean is
      Depth : Natural := 0;
      K     : Natural := 2;
   begin
      loop
         case Peek (K) is
            when T_EOF => return False;
            when P_LBracket | P_LParen | P_LBrace => Depth := Depth + 1;
            when P_RBracket | P_RParen | P_RBrace =>
               Depth := Depth - 1;
               exit when Depth = 0;
            when others => null;
         end case;
         K := K + 1;
      end loop;
      return Peek (K + 1) in P_LBrace | P_Semi | K_With;
   end Contract_Decl_After_Bracket;

   function Starts_Control return Boolean is
     (Starts_Label
      or else Peek in P_LBrace | K_If | K_While | K_Loop | K_Airside
                    | K_Match | K_Return | K_Break | K_Continue | K_Express
      or else (Peek = K_Const and then Peek (1) in P_LBrace | P_Colon_Colon)
      or else (Peek in K_Xlat | K_Arbit and then Peek (1) = P_Question)
      or else Peek = K_Instruct
      or else (Peek = K_Contract
               and then not (Peek (1) = T_Ident
                             and then (Peek (2) in P_LBrace | P_Semi | K_With
                                       or else
                                         (Peek (2) = P_LBracket
                                          and then
                                          Contract_Decl_After_Bracket)))));

   --  label_ref = '.', ws, identifier ;
   function Parse_Label_Ref return Idents.Ident is
   begin
      if Peek = P_Dot and then Peek (1) = T_Ident then
         Advance;
         return Take_Ident;
      end if;
      return Idents.No_Ident;
   end Parse_Label_Ref;

   function Can_Start_Value return Boolean is
     (Peek not in P_Semi | P_RBrace | P_RParen | P_Comma | P_RBracket
                | K_Else | T_EOF);

   --  instruct 텍스트의 '(expr)를 따로 읽어 N.C(타입 노드 꼴의 목록)에 둔다
   --  (§6.12, §4.14). 현재 토큰은 그 텍스트다.
   procedure Read_Inline_Operands (N : in out Node) is
   begin
      declare
         T    : constant Token := Current;
         Src  : constant Strip.Stripped := Source;
         Txt  : constant String := Src.Text (T.First .. T.Last);
         J    : Natural := Txt'First;
         Hold : Node := Fresh (N_Anon_Type);
         Es   : Id_Vectors.Vector;
      begin
         while J <= Txt'Last loop
            if Txt (J) = '\' then
               J := J + 2;
            elsif Txt (J) = ''' and then J < Txt'Last
              and then Txt (J + 1) = '('
              and then (J = Txt'First
                        or else not Strip.Is_Ident_Char
                                      (Txt (J - 1)))
            then
               declare
                  Depth : Natural := 0;
                  K     : Natural := J + 1;
               begin
                  loop
                     exit when K > Txt'Last;
                     if Txt (K) = '(' then
                        Depth := Depth + 1;
                     elsif Txt (K) = ')' then
                        Depth := Depth - 1;
                        exit when Depth = 0;
                     end if;
                     K := K + 1;
                  end loop;
                  if K > Txt'Last then
                     Fail ("an inline expression operand is not"
                           & " closed");
                  end if;
                  declare
                     A : constant Positive := J + 2;
                     B : constant Natural := K - 1;
                     O : Strip.Origin_Array (1 .. B - A + 1);
                  begin
                     for X in A .. B loop
                        O (X - A + 1) := Src.Origin (X);
                     end loop;
                     Es.Append
                       (Parse_Sub_Expression
                          ((Source => Src.Source,
                            Text   => new String'(Txt (A .. B)),
                            Origin => new Strip.Origin_Array'(O))));
                  end;
                  J := K + 1;
               end;
            else
               J := J + 1;
            end if;
         end loop;
         if not Es.Is_Empty then
            Hold.List := Make_List (Es);
            N.C := Add (Hold);
         end if;
      end;
   end Read_Inline_Operands;

   function Parse_Global_Instruct return Node_Id is
      N : Node := Fresh (N_Instruct);
   begin
      Advance;
      if Peek /= T_Instruct_Text then
         Fail ("expected the instruction text of an instruct block");
      end if;
      N.Text := Ada.Strings.Unbounded.To_Unbounded_String (Current_Text);
      N.Name := Idents.Intern ("global");
      Read_Inline_Operands (N);
      Advance;
      return Add (N);
   end Parse_Global_Instruct;

   function Parse_Block return Node_Id is
      N     : Node := Fresh (N_Block);
      Items : Id_Vectors.Vector;
      --  블록의 번호를 먼저 정한다: 안의 항목이 그것을 가리킨다
      Self  : constant Node_Id := Add (N);
   begin
      Open_Blocks.Append (Self);
      Expect (P_LBrace);
      while Peek /= P_RBrace loop
         if Peek = T_EOF then
            Fail ("expected '}'");
         elsif Peek = K_Let then
            declare
               L : Node := Fresh (N_Let);
            begin
               Advance;
               if (Peek = T_Ident
                   and then Peek (1) in P_Colon | P_Eq | P_Semi | K_Else)
                 or else (Peek = K_Mut and then Peek (1) = T_Ident
                          and then Peek (2) in P_Colon | P_Eq | P_Semi
                                             | K_Else)
               then
                  --  식별자 패턴
                  L.Flags (F_Mut) := Skip (K_Mut);
                  L.Name := Take_Ident;
               else
                  L.P := Patterns.Parse_Pattern (Governed => True);
               end if;
               if Skip (P_Colon) then
                  L.A := Declarations.Parse_Type;
               end if;
               if Skip (P_Eq) then
                  L.B := Expressions.Parse_Expression;
               end if;
               if Skip (K_Else) then
                  if Skip (P_Dot) then
                     L.D := Patterns.Parse_Ident_Pat;
                  end if;
                  L.C := Parse_Block;
               end if;
               Expect (P_Semi);
               Items.Append (Add (L));
            end;
         elsif Declarations.Starts_Item then
            --  블록 안의 항목 (§4.1)
            declare
               It : constant Node_Id := Declarations.Parse_Item;
            begin
               if Kind (It) not in N_Fn | N_Struct | N_Enum | N_Contract
                                 | N_Static | N_Type_Alias | N_Use | N_Add
                                 | N_Path_Decl | N_Extern
               then
                  --  global_item: module, impl, protocol, global instruct
                  Diagnostics.Error
                    (Nodes (Positive (It)).Pos, "this item shall not appear"
                     & " within a block; only local items may (§4.1)");
               end if;
               Nodes (Positive (It)).Flags (F_Local) := True;
               Local_Items.Append (It);
               Owners.Append (Owner_Entry'(It, Open_Namespaces.Last_Element));
               Chains.Append (Chain_Entry'(It, Open_Blocks));
            end;
         elsif Starts_Control then
            declare
               Block_Form : Boolean;
               E          : constant Node_Id := Parse_Control (Block_Form);
            begin
               Items.Append (E);
               if not Block_Form then
                  if Peek in P_Semi then
                     Advance;
                  else
                     --  제어 식 뒤에 연산이 이어지는 꼴은 아직 받지 않는다
                     Expect (P_Semi);
                  end if;
               end if;
            end;
         elsif Skip (P_Semi) then
            null;
         else
            Items.Append (Expressions.Parse_Expression);
            Expect (P_Semi);
         end if;
      end loop;
      Expect (P_RBrace);
      Open_Blocks.Delete_Last;
      N.List := Make_List (Items);
      Nodes (Positive (Self)) := N;
      return Self;
   end Parse_Block;

   --  if_head, if_lead, else_branch / else_value (§7.3)
   function Parse_If (Ends_With_Block : out Boolean) return Node_Id is
      N : Node := Fresh (N_If);
   begin
      Expect (K_If);
      if Skip (K_Let) then
         --  if_let_head (§7.3.1)
         N.Flags (F_Let) := True;
         N.P := Patterns.Parse_Pattern (Governed => True);
         Expect (P_Eq);
         N.A := Expressions.Parse_Expression;
      else
         N.A := Expressions.Parse_Expression;
         if Skip (P_Arrow) then
            N.P := Patterns.Parse_Ident_Pat;
         end if;
      end if;

      declare
         Then_Form : constant Boolean := Skip (K_Then);
      begin
         N.B := (if Then_Form then Expressions.Parse_Expression
                 else Parse_Block);
         Ends_With_Block := not Then_Form;
         if Peek = K_Else then
            Advance;
            if Skip (P_Dot) then
               N.D := Patterns.Parse_Ident_Pat;
            end if;
            if Peek = P_LBrace then
               N.C := Parse_Block;
               Ends_With_Block := True;
            elsif Peek = K_If then
               N.C := Parse_If (Ends_With_Block);
            else
               N.C := Expressions.Parse_Expression;
               Ends_With_Block := False;
            end if;
         elsif Then_Form then
            Fail ("expected 'else'");
         end if;
      end;
      return Add (N);
   end Parse_If;

   function Parse_Control (Ends_With_Block : out Boolean) return Node_Id is
      Label : Idents.Ident := Idents.No_Ident;
   begin
      Ends_With_Block := True;
      if Starts_Label then
         Label := Take_Ident;
         Expect (P_Colon);
      end if;

      case Peek is
         when P_LBrace =>
            declare
               B : constant Node_Id := Parse_Block;
            begin
               Nodes (Positive (B)).Name := Label;
               return B;
            end;

         when K_Airside =>
            declare
               N : Node := Fresh (N_Airside);
            begin
               Advance;
               N.A := Parse_Block;
               return Add (N);
            end;

         when K_If =>
            declare
               N : constant Node_Id := Parse_If (Ends_With_Block);
            begin
               Nodes (Positive (N)).Name := Label;
               return N;
            end;

         when K_Loop =>
            declare
               N : Node := Fresh (N_Loop);
            begin
               Advance;
               N.Name := Label;
               N.A := Parse_Block;
               return Add (N);
            end;

         when K_While =>
            declare
               N : Node := Fresh (N_While);
            begin
               Advance;
               N.Name := Label;
               if Skip (K_Let) then
                  N.Flags (F_Let) := True;
                  N.P := Patterns.Parse_Pattern (Governed => True);
                  Expect (P_Eq);
                  N.A := Expressions.Parse_Expression;
               else
                  N.A := Expressions.Parse_Expression;
                  if Skip (P_Arrow) then
                     N.P := Patterns.Parse_Ident_Pat;
                  end if;
               end if;
               declare
                  Then_Form : constant Boolean := Skip (K_Then);
               begin
                  N.B := (if Then_Form then Expressions.Parse_Expression
                          else Parse_Block);
                  Ends_With_Block := not Then_Form;
                  if Peek = K_And and then Peek (1) = K_Then then
                     --  continuation (§7.5.1)
                     Advance;
                     Advance;
                     N.List := Make_List
                       (Id_Vectors.To_Vector
                          ((if Then_Form then Expressions.Parse_Expression
                            else Parse_Block), 1));
                  end if;
                  if Peek = K_Else then
                     Advance;
                     if Skip (P_Dot) then
                        N.D := Patterns.Parse_Ident_Pat;
                     end if;
                     if Peek = P_LBrace then
                        N.C := Parse_Block;
                        Ends_With_Block := True;
                     else
                        N.C := Expressions.Parse_Expression;
                        Ends_With_Block := False;
                     end if;
                  elsif Then_Form then
                     Fail ("expected 'else'");
                  end if;
               end;
               return Add (N);
            end;

         when K_Return =>
            declare
               N : Node := Fresh (N_Return);
            begin
               Advance;
               Ends_With_Block := False;
               if Can_Start_Value then
                  N.A := Expressions.Parse_Expression;
               end if;
               return Add (N);
            end;

         when K_Break =>
            declare
               N : Node := Fresh (N_Break);
            begin
               Advance;
               Ends_With_Block := False;
               N.Name := Parse_Label_Ref;
               if Can_Start_Value then
                  N.A := Expressions.Parse_Expression;
               end if;
               return Add (N);
            end;

         when K_Continue =>
            declare
               N : Node := Fresh (N_Continue);
            begin
               Advance;
               Ends_With_Block := False;
               N.Name := Parse_Label_Ref;
               return Add (N);
            end;

         when K_Express =>
            declare
               N : Node := Fresh (N_Express);
            begin
               Advance;
               Ends_With_Block := False;
               N.Name := Parse_Label_Ref;
               N.A := Expressions.Parse_Expression;
               return Add (N);
            end;
         when K_Match =>
            declare
               N    : Node := Fresh (N_Match);
               Alts : Id_Vectors.Vector;
            begin
               Advance;
               N.Name := Label;
               N.A := Expressions.Parse_Expression;
               Expect (P_LBrace);
               while Peek /= P_RBrace loop
                  declare
                     Alt : Node := Fresh (N_Alt);
                  begin
                     Alt.P := Patterns.Parse_Pattern (Governed => False);
                     if Skip (K_If) then
                        Alt.A := Expressions.Parse_Expression;
                     end if;
                     Expect (P_Arrow);
                     Alt.B := Expressions.Parse_Expression;
                     Expect (P_Semi);
                     Alts.Append (Add (Alt));
                  end;
               end loop;
               Expect (P_RBrace);
               N.List := Make_List (Alts);
               return Add (N);
            end;
         when K_Const =>
            declare
               N : Node := Fresh (N_Const_Block);
            begin
               Advance;
               if Peek = P_Colon_Colon then
                  Unimplemented ("const blocks that name a machine (§6.11)");
               end if;
               N.A := Parse_Block;
               return Add (N);
            end;
         when K_Xlat | K_Arbit =>
            --  eval_cond (§6.11)
            declare
               N : Node := Fresh (N_Eval_Cond);
            begin
               N.Op := Peek;
               Advance;
               Expect (P_Question);
               if Skip (K_Then) then
                  N.B := Expressions.Parse_Expression;
                  Ends_With_Block := False;
                  Expect (K_Else);
                  if Peek = P_LBrace then
                     N.C := Parse_Block;
                     Ends_With_Block := True;
                  else
                     N.C := Expressions.Parse_Expression;
                  end if;
               else
                  N.B := Parse_Block;
                  if Skip (K_Else) then
                     if Peek = P_LBrace then
                        N.C := Parse_Block;
                     else
                        N.C := Expressions.Parse_Expression;
                        Ends_With_Block := False;
                     end if;
                  end if;
               end if;
               return Add (N);
            end;
         when K_Instruct =>
            --  instruct_block (§6.12): 명령 텍스트와 constraint clause
            declare
               N     : Node := Fresh (N_Instruct);
               Items : Id_Vectors.Vector;
            begin
               Advance;
               if Peek /= T_Instruct_Text then
                  Fail ("expected the instruction text of an instruct block");
               end if;
               N.Text := Ada.Strings.Unbounded.To_Unbounded_String
                 (Current_Text);
               Read_Inline_Operands (N);
               Advance;
               if Skip (K_With) then
                  Expect (P_LBrace);
                  while Peek /= P_RBrace loop
                     declare
                        I    : Node := Fresh (N_Instruct_Item);
                        Word : constant String :=
                          (if Peek = T_Ident then Current_Text else "");
                     begin
                        if Word not in "in" | "out" | "io" | "clobber" then
                           Fail ("expected in, out, io, or clobber");
                        end if;
                        I.Name := Take_Ident;
                        Expect (P_LParen);
                        if Word = "clobber" then
                           loop
                              Ada.Strings.Unbounded.Append
                                (I.Text, Current_Text & " ");
                              if Peek /= T_Ident then
                                 Fail ("expected a mill identifier");
                              end if;
                              Advance;
                              exit when not Skip (P_Comma);
                           end loop;
                        else
                           if Peek not in T_Operand | T_Ident then
                              Fail ("expected an operand target");
                           end if;
                           I.Text := Ada.Strings.Unbounded.To_Unbounded_String
                             (Current_Text);
                           Advance;
                        end if;
                        Expect (P_RParen);
                        if Word in "in" | "io" then
                           Expect (P_Eq);
                           I.A := Expressions.Parse_Expression;
                        end if;
                        if Word in "out" | "io" then
                           Expect (P_Arrow);
                           declare
                              V    : Node := Fresh (N_Name);
                              Path : Node := Fresh (N_Path);
                              Seg  : Node := Fresh (N_Segment);
                           begin
                              Seg.Name := Take_Ident;
                              Path.List := Make_List
                                (Id_Vectors.To_Vector (Add (Seg), 1));
                              V.A := Add (Path);
                              I.B := Add (V);
                           end;
                        end if;
                        Expect (P_Semi);
                        Items.Append (Add (I));
                     end;
                  end loop;
                  Expect (P_RBrace);
               end if;
               N.List := Make_List (Items);
               Ends_With_Block := True;
               return Add (N);
            end;
         when K_Contract =>
            --  contract extraction (§7.2.3)
            declare
               N : Node := Fresh (N_Extract);
            begin
               Advance;
               N.A := Expressions.Parse_Expression;
               Expect (K_Else);
               if Skip (P_Dot) then
                  N.D := Patterns.Parse_Ident_Pat;
               end if;
               if Peek = P_LBrace then
                  N.C := Parse_Block;
               else
                  N.C := Expressions.Parse_Expression;
                  Ends_With_Block := False;
               end if;
               return Add (N);
            end;
         when others =>
            Fail ("expected expression");
      end case;
   end Parse_Control;

end Statements;
