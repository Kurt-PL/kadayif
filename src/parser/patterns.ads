--  패턴 (§4.11)
with AST;

package Patterns is

   --  pattern = [ "let", ws ], pattern_body ;  Governed면 이미 let이
   --  다스린다.
   function Parse_Pattern (Governed : Boolean) return AST.Node_Id;

   --  ident_pat = [ "mut", ws ], identifier ;  (else_bind, -> 뒤)
   function Parse_Ident_Pat return AST.Node_Id;

end Patterns;
