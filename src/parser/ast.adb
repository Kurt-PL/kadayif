package body AST is

   --  모든 리스트가 이어 붙는 평면 저장소
   Lists : Id_Vectors.Vector;

   function Add (N : Node) return Node_Id is
   begin
      Nodes.Append (N);
      return Node_Id (Nodes.Last_Index);
   end Add;

   function Make_List (Items : Id_Vectors.Vector) return List_Id is
      First : constant Natural := Natural (Lists.Length) + 1;
   begin
      for N of Items loop
         Lists.Append (N);
      end loop;
      return (First, Natural (Items.Length));
   end Make_List;

   function Item (L : List_Id; Index : Positive) return Node_Id is
     (Lists (L.First + Index - 1));

   function Chain_Of (Item : Node_Id) return Id_Vectors.Vector is
   begin
      for E of Chains loop
         if E.Item = Item then
            return E.Chain;
         end if;
      end loop;
      return Id_Vectors.Empty_Vector;
   end Chain_Of;

   function Namespace_Of (Item : Node_Id) return Node_Id is
   begin
      for E of reverse Owners loop
         if E.Item = Item then
            return E.Space;
         end if;
      end loop;
      return No_Node;
   end Namespace_Of;

end AST;
