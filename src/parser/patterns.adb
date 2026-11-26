with Ada.Strings.Unbounded;
with Declarations;
with Parser;
with Scanner;
with Tokens;

package body Patterns is

   use AST;
   use Parser;
   use Tokens;

   function Parse_Body (Governed : Boolean) return Node_Id;

   function Parse_Ident_Pat return Node_Id is
      N : Node := Fresh (N_Pat_Ident);
   begin
      N.Flags (F_Mut) := Skip (K_Mut);
      N.Flags (F_Bind) := True;
      N.Name := Take_Ident;
      return Add (N);
   end Parse_Ident_Pat;

   --  literal_pat = [ sign ], ( integer_literal | float_literal )
   --              | char_literal ;
   function Parse_Literal return Node_Id is
      L    : Node := Fresh (N_Int_Lit);
      Sign : constant Boolean := Peek = P_Minus;
   begin
      if Peek in P_Minus | P_Plus then
         Advance;
      end if;
      case Peek is
         when T_Int =>
            L.Text := Ada.Strings.Unbounded.To_Unbounded_String
              ((if Sign then "-" else "") & Current_Text);
            Advance;
            if Skip (P_Tilde) then
               L.A := Declarations.Parse_Path (In_Type => True);
            end if;
         when T_Char =>
            if Sign then
               Fail ("a character literal pattern carries no sign");
            end if;
            L.Kind := N_Char_Lit;
            L.Text := Ada.Strings.Unbounded.To_Unbounded_String
              (Scanner.Literal_Content (Source, Current));
            Advance;
         when T_Float =>
            --  부동소수점 리터럴 패턴 (§4.11): 전순서의 == 로 맞춘다
            L.Kind := N_Float_Lit;
            L.Text := Ada.Strings.Unbounded.To_Unbounded_String
              ((if Sign then "-" else "") & Current_Text);
            Advance;
            if Skip (P_Tilde) then
               L.A := Declarations.Parse_Path (In_Type => True);
            end if;
         when others =>
            Fail ("expected literal");
      end case;
      declare
         N : Node := Fresh (N_Pat_Lit);
      begin
         N.Pos := L.Pos;
         N.A := Add (L);
         return Add (N);
      end;
   end Parse_Literal;

   --  field_pat = [ "let" ], [ "mut" ], [ identifier, '=' ], '.',
   --              identifier, [ '@', pattern ] ;
   function Parse_Field (Governed : Boolean) return Node_Id is
      N : Node := Fresh (N_Pat_Field);
   begin
      N.Flags (F_Bind) := Governed or else Skip (K_Let);
      N.Flags (F_Mut) := Skip (K_Mut);
      if Peek = T_Ident then
         N.Name2 := Take_Ident;
         Expect (P_Eq);
      end if;
      Expect (P_Dot);
      N.Name := Take_Ident;
      if Skip (P_At) then
         N.P := Parse_Pattern (N.Flags (F_Bind));
      end if;
      return Add (N);
   end Parse_Field;

   --  '{' 안: field_pat_list 또는 unnamed_pat_list
   procedure Parse_List (N : in out Node; Governed : Boolean) is
      Items : Id_Vectors.Vector;
   begin
      Expect (P_LBrace);
      N.Flags (F_Braces) := True;
      if Peek /= P_RBrace then
         N.Flags (F_Named) :=
           Peek = P_Dot
           or else (Peek in K_Let | K_Mut
                    and then (Peek (1) = P_Dot
                              or else (Peek (1) in K_Mut | T_Ident
                                       and then Peek (2) in P_Dot | P_Eq)))
           or else (Peek = T_Ident and then Peek (1) = P_Eq);
      end if;
      while Peek /= P_RBrace loop
         if Peek = P_Ellipsis then
            if not N.Flags (F_Named) then
               Fail ("'...' appears only in a named-field destructuring");
            end if;
            Advance;
            N.Flags (F_Ellipsis) := True;
            exit;
         end if;
         Items.Append (if N.Flags (F_Named) then Parse_Field (Governed)
                       else Parse_Pattern (Governed));
         exit when not Skip (P_Comma);
      end loop;
      Expect (P_RBrace);
      N.List := Make_List (Items);
   end Parse_List;

   function Parse_Primary (Governed : Boolean) return Node_Id is
   begin
      case Peek is
         when K_Let =>
            Advance;
            return Parse_Body (Governed => True);
         when P_Question =>
            declare
               N : constant Node := Fresh (N_Pat_Ignore);
            begin
               Advance;
               return Add (N);
            end;
         when K_Wild =>
            declare
               N : Node := Fresh (N_Pat_Wild);
            begin
               Advance;
               if Skip (P_LParen) then
                  N.Name := Take_Ident;
                  Expect (P_RParen);
               end if;
               return Add (N);
            end;
         when P_Dot =>
            declare
               N : Node := Fresh (N_Pat_Anon);
            begin
               Advance;
               Parse_List (N, Governed);
               if N.Flags (F_Named) then
                  Fail ("an anonymous struct pattern lists patterns");
               end if;
               return Add (N);
            end;
         when P_LBracket =>
            --  slice_pat (§7.4.2)
            declare
               N     : Node := Fresh (N_Pat_Slice);
               Items : Id_Vectors.Vector;
            begin
               Advance;
               while Peek /= P_RBracket loop
                  if Peek = P_Ellipsis then
                     declare
                        Rest : constant Node := Fresh (N_Pat_Rest);
                     begin
                        Advance;
                        Items.Append (Add (Rest));
                     end;
                  else
                     Items.Append (Parse_Pattern (Governed));
                  end if;
                  exit when not Skip (P_Comma);
               end loop;
               Expect (P_RBracket);
               N.List := Make_List (Items);
               return Add (N);
            end;
         when T_String | T_Raw_String =>
            declare
               N : Node := Fresh (N_Pat_String);
            begin
               N.Text := Ada.Strings.Unbounded.To_Unbounded_String
                 (Scanner.Literal_Content (Source, Current));
               Advance;
               return Add (N);
            end;
         when P_Minus | P_Plus | T_Int | T_Char | T_Float =>
            declare
               Lo : constant Node_Id := Parse_Literal;
            begin
               if Peek in P_Dot_Dot | P_Dot_Dot_Eq then
                  declare
                     N : Node := Fresh (N_Pat_Range);
                  begin
                     N.Pos := Nodes (Positive (Lo)).Pos;
                     N.Flags (F_Closed) := Peek = P_Dot_Dot_Eq;
                     Advance;
                     N.A := Lo;
                     N.B := Parse_Literal;
                     return Add (N);
                  end;
               end if;
               return Lo;
            end;
         when K_Mut =>
            if not Governed then
               Fail ("'mut' appears only where 'let' governs the pattern");
            end if;
            declare
               I : constant Node_Id := Parse_Ident_Pat;
            begin
               if Skip (P_At) then
                  declare
                     N : Node := Fresh (N_Pat_Bind);
                  begin
                     N.Pos := Nodes (Positive (I)).Pos;
                     N.Name := Nodes (Positive (I)).Name;
                     N.Flags (F_Mut) := True;
                     N.Flags (F_Bind) := True;
                     N.P := Parse_Pattern (Governed);
                     return Add (N);
                  end;
               end if;
               return I;
            end;
         when T_Ident | K_Self | K_Super | K_Srcroot =>
            if Governed and then Peek = T_Ident
              and then Peek (1) not in P_Colon_Colon | P_Dot | P_LBracket
            then
               declare
                  I : constant Node_Id := Parse_Ident_Pat;
               begin
                  if Skip (P_At) then
                     declare
                        N : Node := Fresh (N_Pat_Bind);
                     begin
                        N.Pos := Nodes (Positive (I)).Pos;
                        N.Name := Nodes (Positive (I)).Name;
                        N.Flags (F_Bind) := True;
                        N.P := Parse_Pattern (Governed);
                        return Add (N);
                     end;
                  end if;
                  return I;
               end;
            end if;
            declare
               N : Node := Fresh (N_Pat_Composite);
            begin
               N.A := Declarations.Parse_Path (In_Type => False);
               if Peek = P_Dot and then Peek (1) = P_LBrace then
                  Advance;
                  Parse_List (N, Governed);
               end if;
               return Add (N);
            end;
         when others =>
            Fail ("expected pattern");
      end case;
   end Parse_Primary;

   --  or_pat = pattern_body, '|', pattern_body
   function Parse_Body (Governed : Boolean) return Node_Id is
      Left : Node_Id := Parse_Primary (Governed);
   begin
      while Peek = P_Pipe loop
         declare
            N : Node := Fresh (N_Pat_Or);
         begin
            N.Pos := Nodes (Positive (Left)).Pos;
            Advance;
            N.A := Left;
            N.B := Parse_Primary (Governed);
            Left := Add (N);
         end;
      end loop;
      return Left;
   end Parse_Body;

   function Parse_Pattern (Governed : Boolean) return Node_Id is
   begin
      if Skip (K_Let) then
         return Parse_Body (Governed => True);
      end if;
      return Parse_Body (Governed);
   end Parse_Pattern;

end Patterns;
