with Ada.Containers.Indefinite_Ordered_Sets;
with Ada.Containers.Vectors;
with Ada.Strings.Unbounded;
with Diagnostics;

package body Strip is

   use Ada.Strings.Unbounded;

   package Name_Sets is new Ada.Containers.Indefinite_Ordered_Sets (String);

   package Offset_Vectors is new Ada.Containers.Vectors (Positive, Positive);

   --  번역 기계의 환경이 주는 flag (§10.8, KCSS §4.12): 차례대로 적용한다
   type Env_Entry is record
      Name : Unbounded_String;
      Set  : Boolean;
   end record;
   package Env_Vectors is new Ada.Containers.Vectors (Positive, Env_Entry);
   Env : Env_Vectors.Vector;

   procedure Environment_Flag (Name : String; Set : Boolean) is
   begin
      Env.Append (Env_Entry'(To_Unbounded_String (Name), Set));
   end Environment_Flag;

   function Initial_Flags return Name_Sets.Set is
      R : Name_Sets.Set;
   begin
      for E of Env loop
         if E.Set then
            R.Include (To_String (E.Name));
         else
            R.Exclude (To_String (E.Name));
         end if;
      end loop;
      return R;
   end Initial_Flags;

   function Position
     (S : Stripped; Index : Positive) return Source_Map.Source_Pos
   is
   begin
      if Index > S.Origin'Last then
         return (S.Source, S.Origin (S.Origin'Last) + 1);
      end if;
      return (S.Source, S.Origin (Index));
   end Position;

   function Char_Length (C : Character) return Positive is
      B : constant Natural := Character'Pos (C);
   begin
      if B < 16#C0# then
         return 1;
      elsif B < 16#E0# then
         return 2;
      elsif B < 16#F0# then
         return 3;
      else
         return 4;
      end if;
   end Char_Length;

   function Char_Literal_End (S : String; I : Positive) return Natural is
      J : Positive := I + 1;
   begin
      if J > S'Last then
         return 0;
      end if;
      if S (J) = '\' then
         if J + 1 > S'Last then
            return 0;
         elsif S (J + 1) = 'x' then
            for D in 1 .. Hex_Escape_Digits loop
               if J + 1 + D > S'Last or else not Is_Hex (S (J + 1 + D)) then
                  return 0;
               end if;
            end loop;
            J := J + 2 + Hex_Escape_Digits;
         elsif S (J + 1) in '0' | 'a' | 'b' | 't' | 'n' | 'v' | 'f' | 'r'
                          | '\' | ''' | '"'
         then
            J := J + 2;
         else
            return 0;
         end if;
      elsif S (J) in ''' | ASCII.LF | ASCII.CR then
         return 0;
      else
         J := J + Char_Length (S (J));
      end if;
      if J <= S'Last and then S (J) = ''' then
         return J;
      end if;
      return 0;
   end Char_Literal_End;

   function Run (Id : Source_Map.Source_Id) return Stripped is
      Raw : constant Source_Map.Text_Access := Source_Map.Text (Id);

      --  줄 끝 인식 단계: 마지막이 줄 끝이 아니면 하나 덧붙인다 (§3.2)
      Needs_Newline : constant Boolean :=
        Raw'Length = 0 or else Raw (Raw'Last) /= ASCII.LF;
      Src : constant String :=
        Raw.all & (if Needs_Newline then [1 => ASCII.LF] else "");

      Out_Text : Unbounded_String;
      Out_Map  : Offset_Vectors.Vector;
      I        : Positive := Src'First;

      --  포함된 line branch의 terminator 자리 (0이면 없다, §10.9)
      Line_Term     : Natural := 0;
      Line_Term_Len : Natural := 0;

      --  리터럴과 주석이 닫혀야 하는 끝
      function Limit return Natural is
        (if Line_Term /= 0 then Line_Term - 1 else Src'Last);

      procedure Unclosed (Start : Positive; What : String) is
      begin
         if Line_Term /= 0 then
            Diagnostics.Error
              (Source_Map.Source_Pos'(Id, Natural'Min (Start, Raw'Length + 1)),
               "an included line flag branch shall close its literals and"
               & " comments before its terminator");
         else
            Diagnostics.Error
              (Source_Map.Source_Pos'(Id, Natural'Min (Start, Raw'Length + 1)),
               "unterminated " & What);
         end if;
      end Unclosed;

      function At_Pos (K : Positive) return Source_Map.Source_Pos is
        ((Id, Natural'Min (K, Raw'Length + 1)));

      procedure Emit (C : Character; From : Positive) is
      begin
         Append (Out_Text, C);
         Out_Map.Append (Natural'Min (From, Raw'Length + 1));
      end Emit;

      procedure Emit_Through (Last : Natural) is
      begin
         while I <= Last loop
            Emit (Src (I), I);
            I := I + 1;
         end loop;
      end Emit_Through;

      function Peek (K : Natural) return Character is
        (if I + K <= Src'Last then Src (I + K) else ASCII.NUL);

      function Prev_Is_Ident return Boolean is
        (Length (Out_Text) > 0
         and then Is_Ident_Char (Element (Out_Text, Length (Out_Text))));

      --  '#' 다음 단어
      function Directive_Word return String is
         J : Natural := I + 1;
      begin
         while J <= Src'Last and then Is_Ident_Char (Src (J)) loop
            J := J + 1;
         end loop;
         return Src (I + 1 .. J - 1);
      end Directive_Word;

      procedure Scan_String is
         Start : constant Positive := I;
      begin
         Emit_Through (I);
         loop
            if I > Limit then
               Unclosed (Start, "string literal");
               return;
            end if;
            if Src (I) = '\' and then I < Src'Last then
               Emit_Through (I + 1);
            elsif Src (I) = '"' then
               Emit_Through (I);
               return;
            else
               Emit_Through (I);
            end if;
         end loop;
      end Scan_String;

      procedure Scan_Raw_String is
         Start  : constant Positive := I;
         Hashes : Natural := 0;
      begin
         Emit_Through (I);  --  r
         while Src (I) = '#' loop
            Hashes := Hashes + 1;
            Emit_Through (I);
         end loop;
         Emit_Through (I);  --  "
         loop
            if I > Limit then
               Unclosed (Start, "raw string literal");
               return;
            end if;
            if Src (I) = '"'
              and then I + Hashes <= Src'Last
              and then Src (I + 1 .. I + Hashes) = [1 .. Hashes => '#']
            then
               Emit_Through (I + Hashes);
               return;
            end if;
            Emit_Through (I);
         end loop;
      end Scan_Raw_String;

      procedure Scan_Block_Comment is
         Start : constant Positive := I;
         Depth : Natural := 1;
      begin
         I := I + 2;
         while Depth > 0 loop
            if I > Limit then
               Unclosed (Start, "block comment");
               return;
            end if;
            if Src (I) = '/' and then Peek (1) = '*' then
               Depth := Depth + 1;
               I := I + 2;
            elsif Src (I) = '*' and then Peek (1) = '/' then
               Depth := Depth - 1;
               I := I + 2;
            else
               I := I + 1;
            end if;
         end loop;
         Emit (' ', Start);
      end Scan_Block_Comment;

      function Is_Raw_String_Opening return Boolean is
         J : Positive := I + 1;
      begin
         if Prev_Is_Ident then
            return False;
         end if;
         while J <= Src'Last and then Src (J) = '#' loop
            J := J + 1;
         end loop;
         return J <= Src'Last and then Src (J) = '"';
      end Is_Raw_String_Opening;

      --  flag (§10.8)와 flag chain (§10.9) -----------------------------
      Flags : Name_Sets.Set := Initial_Flags;

      type Chain is record
         Parent_Active : Boolean := True;   --  둘러싼 영역이 포함되는가
         Taken         : Boolean := False;  --  앞 branch가 포함되었다
         Current       : Boolean := False;  --  지금 branch가 포함된다
         Else_Seen     : Boolean := False;
         Awaiting      : Boolean := False;  --  '#'로 끝난 line branch 뒤
         Last_Line     : Boolean := False;  --  마지막 branch가 line branch
         Start         : Positive := 1;
      end record;
      package Chain_Vectors is new Ada.Containers.Vectors (Positive, Chain);
      Chains : Chain_Vectors.Vector;

      function Region_Active return Boolean is
        (Chains.Is_Empty
         or else (Chains.Last_Element.Parent_Active
                  and then Chains.Last_Element.Current));

      --  I가 줄에서 공백 아닌 첫 문자인가
      function At_Line_Start (K : Positive) return Boolean is
         J : Natural := K - 1;
      begin
         while J >= Src'First and then Src (J) in ' ' | ASCII.HT loop
            J := J - 1;
         end loop;
         return J < Src'First or else Src (J) = ASCII.LF;
      end At_Line_Start;

      function Line_End (K : Positive) return Positive is
         J : Positive := K;
      begin
         while Src (J) /= ASCII.LF loop
            J := J + 1;
         end loop;
         return J;
      end Line_End;

      function Is_Flag_Word (W : String) return Boolean is
        (W in "flag_if" | "flag_else_if" | "flag_else" | "flag_endif");

      --  flag_expr (§10.9): ! > and > xor > or, 왼쪽부터 결합
      function Flag_Expr (J : in out Positive) return Boolean is
         Bad : exception;

         procedure Skip_Ws is
         begin
            while Src (J) in ' ' | ASCII.HT | ASCII.LF | ASCII.CR loop
               J := J + 1;
            end loop;
         end Skip_Ws;

         function Word return String is
            K : Positive := J;
         begin
            while Is_Ident_Char (Src (K)) loop
               K := K + 1;
            end loop;
            return Src (J .. K - 1);
         end Word;

         function Is_Op (W : String) return Boolean is
         begin
            Skip_Ws;
            return Word = W
              and then not Is_Ident_Char (Src (J + W'Length));
         end Is_Op;

         function Or_E return Boolean;

         function Unary return Boolean is
         begin
            Skip_Ws;
            if Src (J) = '!' then
               J := J + 1;
               return not Unary;
            elsif Src (J) = '(' then
               J := J + 1;
               declare
                  V : constant Boolean := Or_E;
               begin
                  Skip_Ws;
                  if Src (J) /= ')' then
                     raise Bad;
                  end if;
                  J := J + 1;
                  return V;
               end;
            elsif Is_Ident_Start (Src (J)) then
               declare
                  W : constant String := Word;
               begin
                  if W in "and" | "xor" | "or" then
                     raise Bad;
                  end if;
                  J := J + W'Length;
                  return Flags.Contains (W);
               end;
            end if;
            raise Bad;
         end Unary;

         function And_E return Boolean is
            V : Boolean := Unary;
         begin
            while Is_Op ("and") loop
               J := J + 3;
               V := Unary and then V;
            end loop;
            return V;
         end And_E;

         function Xor_E return Boolean is
            V : Boolean := And_E;
         begin
            while Is_Op ("xor") loop
               J := J + 3;
               V := V xor And_E;
            end loop;
            return V;
         end Xor_E;

         function Or_E return Boolean is
            V : Boolean := Xor_E;
         begin
            while Is_Op ("or") loop
               J := J + 2;
               V := Xor_E or else V;
            end loop;
            return V;
         end Or_E;

         Start : constant Positive := J;
      begin
         return V : Boolean do
            V := Or_E;
         end return;
      exception
         when Bad | Constraint_Error =>
            Diagnostics.Error (At_Pos (Start), "malformed flag expression");
            --  그 줄의 마지막 ')'로 넘어가 이어서 읽는다
            J := Start;
            for K in Start .. Line_End (Start) loop
               if Src (K) = ')' then
                  J := K;
               end if;
            end loop;
            return False;
      end Flag_Expr;

      --  #flag(x), #unflag(x) (§10.8)
      procedure Flag_Decl (Set : Boolean) is
         J : Positive := I + 1 + (if Set then 4 else 6);
         K : Positive;
      begin
         while Src (J) in ' ' | ASCII.HT loop
            J := J + 1;
         end loop;
         if Src (J) /= '(' then
            Diagnostics.Error (At_Pos (J), "expected '(' after the flag"
                               & " directive");
            I := J;
            return;
         end if;
         J := J + 1;
         while Src (J) in ' ' | ASCII.HT loop
            J := J + 1;
         end loop;
         K := J;
         while Is_Ident_Char (Src (K)) loop
            K := K + 1;
         end loop;
         if K = J or else not Is_Ident_Start (Src (J)) then
            Diagnostics.Error (At_Pos (J), "expected a flag name");
            I := J;
            return;
         end if;
         declare
            Name : constant String := Src (J .. K - 1);
         begin
            J := K;
            while Src (J) in ' ' | ASCII.HT loop
               J := J + 1;
            end loop;
            if Src (J) /= ')' then
               Diagnostics.Error (At_Pos (J), "expected ')'");
               I := J;
               return;
            end if;
            if Set then
               Flags.Include (Name);
            else
               Flags.Exclude (Name);
            end if;
            Emit (' ', I);
            I := J + 1;
         end;
      end Flag_Decl;

      --  #flag_if, #flag_else_if, #flag_else, #flag_endif (§10.9)
      procedure Flag_Directive (W : String) is
         D   : constant Positive := I;
         LE  : constant Positive := Line_End (I);
         E   : Positive := I + 1 + W'Length;
         Holds : Boolean := True;
         Last : Natural := LE - 1;
         Term, Term_Len : Natural := 0;
         Active_Before : Boolean;
      begin
         if not At_Line_Start (D) then
            Diagnostics.Error (At_Pos (D), "a '#" & W & "' directive shall"
                               & " be the first thing on its line");
         end if;
         if W in "flag_if" | "flag_else_if" then
            while Src (E) in ' ' | ASCII.HT loop
               E := E + 1;
            end loop;
            if Src (E) /= '(' then
               Diagnostics.Error (At_Pos (E), "expected '(' after '#" & W
                                  & "'");
            else
               E := E + 1;
               Holds := Flag_Expr (E);
               while Src (E) in ' ' | ASCII.HT loop
                  E := E + 1;
               end loop;
               if Src (E) = ')' then
                  E := E + 1;
               else
                  Diagnostics.Error (At_Pos (E), "expected ')'");
                  E := LE;
               end if;
            end if;
         end if;
         --  줄 끝의 terminator
         while Last >= E and then Src (Last) in ' ' | ASCII.HT | ASCII.CR
         loop
            Last := Last - 1;
         end loop;
         if W /= "flag_endif" and then Last >= E and then Src (Last) = '#'
         then
            if Last - 1 >= E and then Src (Last - 1) = '#' then
               Term := Last - 1;
               Term_Len := 2;
            else
               Term := Last;
               Term_Len := 1;
            end if;
         elsif Last >= E then
            Diagnostics.Error (At_Pos (E), "a block flag branch directive or"
                               & " '#flag_endif' shall be alone on its line");
         end if;

         if W = "flag_if" then
            Active_Before := Region_Active;
            Chains.Append (Chain'(Parent_Active => Active_Before,
                                  Taken => Holds, Current => Holds,
                                  Else_Seen => False, Awaiting => False,
                                  Last_Line => Term /= 0, Start => D));
         elsif Chains.Is_Empty then
            Diagnostics.Error (At_Pos (D), "'#" & W & "' ends or continues"
                               & " no flag chain");
            I := LE;
            return;
         else
            declare
               C : Chain := Chains.Last_Element;
            begin
               if W = "flag_endif" then
                  if C.Last_Line then
                     Diagnostics.Error
                       (At_Pos (D), "'#flag_endif' shall not end a flag"
                        & " chain whose last branch is a line flag branch");
                  end if;
                  Chains.Delete_Last;
                  Emit (' ', D);
                  I := LE;
                  return;
               end if;
               if C.Else_Seen then
                  Diagnostics.Error (At_Pos (D), "'#" & W & "' after"
                                     & " '#flag_else'");
               end if;
               C.Current := not C.Taken and then Holds;
               C.Taken := C.Taken or else C.Current;
               C.Else_Seen := W = "flag_else";
               C.Awaiting := False;
               C.Last_Line := Term /= 0;
               Chains.Replace_Element (Chains.Last_Index, C);
            end;
         end if;
         Emit (' ', D);
         if Term = 0 then
            I := LE;   --  block branch: 다음 줄부터
         elsif Region_Active then
            I := E;
            Line_Term := Term;
            Line_Term_Len := Term_Len;
         else
            I := Term;
            Line_Term := Term;
            Line_Term_Len := Term_Len;
         end if;
      end Flag_Directive;

      --  line branch의 terminator에 닿았다
      procedure End_Line_Branch is
         C : Chain := Chains.Last_Element;
      begin
         I := Line_Term + Line_Term_Len;
         if Line_Term_Len = 2 then
            Chains.Delete_Last;
         else
            C.Awaiting := True;
            Chains.Replace_Element (Chains.Last_Index, C);
         end if;
         Line_Term := 0;
      end End_Line_Branch;
   begin
      while I <= Src'Last loop
         if Line_Term /= 0 and then I >= Line_Term then
            if I > Line_Term
              and then Line_Term + Line_Term_Len <= I
            then
               Unclosed (Line_Term, "");
            end if;
            End_Line_Branch;
            goto Continue;
         end if;
         if not Chains.Is_Empty and then Chains.Last_Element.Awaiting
           and then Src (I) not in ' ' | ASCII.HT | ASCII.LF | ASCII.CR
           and then not (Src (I) = '#'
                         and then Directive_Word in "flag_else_if"
                                                  | "flag_else")
         then
            Diagnostics.Error
              (At_Pos (Chains.Last_Element.Start), "a flag chain shall not"
               & " end with a line flag branch terminated by '#'");
            Chains.Delete_Last;
         end if;
         if Src (I) = '#' and then Is_Flag_Word (Directive_Word)
           and then (Region_Active or else At_Line_Start (I))
         then
            Flag_Directive (Directive_Word);
            goto Continue;
         elsif not Region_Active then
            --  포함되지 않은 텍스트는 토큰으로 나누지 않는다
            if Src (I) = ASCII.LF then
               Emit (ASCII.LF, I);
            end if;
            I := I + 1;
            goto Continue;
         end if;
         declare
            C : constant Character := Src (I);
         begin
            if C = '"' then
               Scan_String;
            elsif C = 'r' and then Is_Raw_String_Opening then
               Scan_Raw_String;
            elsif C = ''' and then Char_Literal_End (Src, I) > 0 then
               Emit_Through (Char_Literal_End (Src, I));
            elsif C = 'i' and then Peek (1) = '#'
              and then Is_Ident_Start (Peek (2))
              and then not Prev_Is_Ident
            then
               --  raw identifier: '#'가 지시어로 읽히지 않게 통째로 넘긴다
               Emit_Through (I + 1);
               while I <= Src'Last and then Is_Ident_Char (Src (I)) loop
                  Emit_Through (I);
               end loop;
            elsif C = '/' and then Peek (1) = '/' then
               Emit (' ', I);
               while Src (I) /= ASCII.LF loop
                  I := I + 1;
               end loop;
            elsif C = '/' and then Peek (1) = '*' then
               Scan_Block_Comment;
            elsif C = '*' and then Peek (1) = '/' then
               Diagnostics.Error
                 (At_Pos (I), "'*/' outside a block comment");
               Emit_Through (I + 1);
            elsif C = '#' and then Directive_Word in "flag" | "unflag" then
               Flag_Decl (Directive_Word = "flag");
            else
               Emit_Through (I);
            end if;
         end;
         <<Continue>>
      end loop;
      if Line_Term /= 0 then
         End_Line_Branch;
      end if;
      for C of Chains loop
         if C.Awaiting then
            Diagnostics.Error
              (At_Pos (C.Start), "a flag chain shall not end with a line"
               & " flag branch terminated by '#'");
         else
            Diagnostics.Error
              (At_Pos (C.Start), "this flag chain has no '#flag_endif'");
         end if;
      end loop;

      declare
         Origin : Origin_Array (1 .. Natural (Out_Map.Length));
      begin
         for K in Origin'Range loop
            Origin (K) := Out_Map (K);
         end loop;
         return
           (Source => Id,
            Text   => new String'(To_String (Out_Text)),
            Origin => new Origin_Array'(Origin));
      end;
   end Run;

end Strip;
