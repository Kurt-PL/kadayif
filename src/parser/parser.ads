--  파서 진입점과 공용 상태
--
--  Declarations, Statements, Expressions가 이 커서를 함께 쓴다.
--  구문 오류는 진단을 낸 뒤 Syntax_Error로 항목 단위까지 되감는다.
with AST;
with Idents;
with Source_Map;
with Strip;
with Tokens;

package Parser is

   --  source_unit = ws, { item, ws } ;  (§10.1)
   function Parse (S : Strip.Stripped) return AST.Node_Id;

   Syntax_Error : exception;

   function Peek (Ahead : Natural := 0) return Tokens.Token_Kind;
   function Current return Tokens.Token;
   procedure Advance;

   --  되감기: 지금 자리를 기억했다가 그리로 돌아간다
   function Mark return Positive;
   procedure Rewind (To : Positive);

   --  시험 삼아 읽는 동안: 구문 오류를 알리지 않고 Syntax_Error만 던진다
   Quiet : Boolean := False;

   --  Ahead번째 뒤 토큰의 철자
   function Text_Ahead (Ahead : Natural) return String;

   --  현재 토큰이 K면 넘기고 True
   function Skip (K : Tokens.Token_Kind) return Boolean;
   procedure Expect (K : Tokens.Token_Kind);

   function Here return Source_Map.Source_Pos;
   function Current_Text return String;

   --  식별자를 기대하고 넘긴다
   function Take_Ident return Idents.Ident;

   --  현재 위치에서 오류를 보고하고 Syntax_Error를 던진다
   procedure Fail (Message : String) with No_Return;
   procedure Unimplemented (What : String) with No_Return;

   function Source return Strip.Stripped;

   --  원천의 한 구간(S)을 따로 토큰으로 나눠 식 하나로 읽는다 (instruct의
   --  '(expr), §6.12). 지금 읽던 자리는 그대로다.
   function Parse_Sub_Expression (S : Strip.Stripped) return AST.Node_Id;

   --  위치만 채운 노드
   function Fresh (Kind : AST.Node_Kind) return AST.Node;

end Parser;
