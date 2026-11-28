with Ada.Containers.Ordered_Sets;
with Ada.Containers.Vectors;
with Diagnostics;
with Idents;
with Symbols;
with Tokens;
with Types;

package body Flow is

   use AST;
   use Tokens;
   use Types;
   use type Symbols.Symbol_Kind;

   package Symbol_Sets is new Ada.Containers.Ordered_Sets (Natural);
   use type Symbol_Sets.Set;

   --  어떤 trace에서 그럴 수 있는 바인딩들. Dead면 이 지점에 이르는
   --  trace가 없다.
   type State is record
      Invalid   : Symbol_Sets.Set;  --  값을 옮겼다 (§8.7)
      Uninit    : Symbol_Sets.Set;  --  아직 초기화되지 않았다 (§4.3)
      Assigned  : Symbol_Sets.Set;  --  이미 저장했다 (단일 대입, §4.3)
      Dead      : Boolean := False;
   end record;

   function Merge (A, B : State) return State is
     (if A.Dead then B elsif B.Dead then A
      else (A.Invalid or B.Invalid, A.Uninit or B.Uninit,
            A.Assigned or B.Assigned, False));

   Dead_State : constant State := (Dead => True, others => <>);

   type Loop_Context is record
      Node      : Node_Id;
      Breaks    : State := Dead_State;
      Continues : State := Dead_State;
   end record;
   package Loop_Vectors is new Ada.Containers.Vectors (Positive, Loop_Context);

   Loops  : Loop_Vectors.Vector;
   Silent : Boolean := False;  --  루프의 고정점을 찾는 동안은 진단하지 않는다

   function Get (N : Node_Id) return Node is (Nodes (Positive (N)));
   function Type_Of (N : Node_Id) return Type_Id is (Type_Id (Get (N).Ty));

   --  자동 객체 바인딩을 가리키는 이름 식의 심볼, 아니면 0
   function Binding (N : Node_Id) return Natural is
      R : constant Node := Get (N);
   begin
      if R.Kind = N_Name and then R.Sym /= 0
        and then Symbols.Get (Symbols.Symbol_Id (R.Sym)).Kind
                 in Symbols.Sym_Local | Symbols.Sym_Param
      then
         return R.Sym;
      end if;
      return 0;
   end Binding;

   --  참조를 거치지 않는 필드 열의 바깥 바인딩: p.a.b → p
   function Root (N : Node_Id) return Natural is
      R : constant Node := Get (N);
   begin
      if R.Kind = N_Field and then Kind (Type_Of (R.A)) /= Ty_Ref then
         return Root (R.A);
      end if;
      return Binding (N);
   end Root;

   --  참조를 거치지 않는 필드 열이 static 바인딩에서 시작하는가
   function Static_Base (N : Node_Id) return Boolean is
      R : constant Node := Get (N);
   begin
      if R.Kind = N_Field and then Kind (Type_Of (R.A)) /= Ty_Ref then
         return Static_Base (R.A);
      end if;
      return R.Kind = N_Name and then R.Sym /= 0
        and then Symbols.Get (Symbols.Symbol_Id (R.Sym)).Kind
                 = Symbols.Sym_Static;
   end Static_Base;

   --  permanent object에서 복사할 수 없는 값을 꺼낼 수 없다 (§4.5, §8.7)
   procedure Static_Load (N : Node_Id) is
   begin
      if not Silent and then not Is_Copyable (Type_Of (N)) then
         Diagnostics.Error
           (Get (N).Pos, "a value of type '" & Image (Type_Of (N))
            & "' cannot be transferred out of a permanent object");
      end if;
   end Static_Load;

   function Name (Sym : Natural) return String is
     ("'" & Idents.Image (Symbols.Get (Symbols.Symbol_Id (Sym)).Name) & "'");

   --  바인딩의 객체를 읽거나, 관리 참조를 만들거나, 구성 객체에
   --  저장한다: 옮기지 않았고 확실히 초기화되어 있어야 한다
   procedure Require_Valid (S : State; Sym : Natural; At_Node : Node_Id) is
   begin
      if Sym = 0 or else S.Dead or else Silent then
         return;
      elsif S.Invalid.Contains (Sym) then
         Diagnostics.Error
           (Get (At_Node).Pos,
            Name (Sym) & " is used after its value was transferred");
      elsif S.Uninit.Contains (Sym) then
         Diagnostics.Error
           (Get (At_Node).Pos,
            Name (Sym) & " is used before it is definitely initialized");
      end if;
   end Require_Valid;

   --  바인딩 Sym에 값을 통째로 저장한다
   procedure Store_Whole
     (S : in out State; Sym : Natural; At_Node : Node_Id) is
   begin
      if S.Dead then
         return;
      end if;
      --  초기식이 있는 단일 대입 바인딩은 의미 분석이 이미 거절한다
      if not Symbols.Get (Symbols.Symbol_Id (Sym)).Mutable
        and then Symbols.Get (Symbols.Symbol_Id (Sym)).Deferred
        and then S.Assigned.Contains (Sym) and then not Silent
      then
         Diagnostics.Error
           (Get (At_Node).Pos,
            Name (Sym) & " is a single-assignment binding stored into more"
            & " than once on some trace");
      end if;
      S.Assigned.Include (Sym);
      S.Uninit.Exclude (Sym);
      S.Invalid.Exclude (Sym);
   end Store_Whole;

   procedure Walk (N : Node_Id; S : in out State);

   --  contract의 두 페이로드 타입이 모두 복사 가능한가
   function Payloads_Copyable (T : Type_Id) return Boolean is
   begin
      if Kind (T) = Ty_Verdict then
         return Is_Copyable (Get (T).Pass) and then Is_Copyable (Get (T).Fail);
      end if;
      declare
         C : constant Composite_Info := Info (T);
      begin
         for V of C.Variants loop
            for F of V.Fields loop
               if not Is_Copyable (F.Ty) then
                  return False;
               end if;
            end loop;
         end loop;
      end;
      return True;
   end Payloads_Copyable;

   --  값을 내는 적재. 복사할 수 없으면 원천의 바깥 객체를 무효로 한다.
   procedure Load (N : Node_Id; S : in out State) is
      Base : constant Natural := Root (N);
      Part : Node_Id := N;
   begin
      Require_Valid (S, Base, N);
      if not Silent and then not Is_Copyable (Type_Of (N)) then
         --  소멸자가 with destruct인 타입의 객체에서 꺼내는 전이 (§8.7)
         while Get (Part).Kind = N_Field
           and then Kind (Type_Of (Get (Part).A)) /= Ty_Ref
         loop
            Part := Get (Part).A;
            if Kind (Type_Of (Part)) = Ty_Composite
              and then Info (Type_Of (Part)).Destruct /= 0
            then
               Diagnostics.Error
                 (Get (N).Pos, "a value cannot be transferred out of a"
                  & " constituent of an object of type '"
                  & Image (Type_Of (Part)) & "', which declares with"
                  & " destruct");
               exit;
            end if;
         end loop;
      end if;
      if not S.Dead and then not Is_Copyable (Type_Of (N)) then
         S.Invalid.Include (Base);
      end if;
   end Load;

   --  값을 쓰지 않고 객체만 살피는 사용: 판별자만 읽기, 매칭만 하기
   procedure Inspect (N : Node_Id; S : in out State) is
      Base : constant Natural := Root (N);
   begin
      if Base = 0 and then Static_Base (N) then
         null;  --  permanent object를 들여다볼 뿐이다
      elsif Base = 0 then
         Walk (N, S);
      else
         Require_Valid (S, Base, N);
      end if;
   end Inspect;

   --  패턴이 들이는 바인딩 (or-pattern은 앞쪽만: 뒤쪽은 같은 바인딩)
   procedure Pattern_Syms (P : Node_Id; Into : in out Symbol_Sets.Set) is
      R : constant Node := (if P = No_Node then (others => <>) else Get (P));
   begin
      case R.Kind is
         when N_Pat_Ident =>
            if R.Sym /= 0 then
               Into.Include (R.Sym);
            end if;
         when N_Pat_Bind | N_Pat_Field =>
            if R.Sym /= 0
              and then (R.Kind = N_Pat_Bind or else R.Flags (F_Bind))
            then
               Into.Include (R.Sym);
            end if;
            Pattern_Syms (R.P, Into);
         when N_Pat_Or =>
            Pattern_Syms (R.A, Into);
         when N_Pat_Composite | N_Pat_Anon | N_Pat_Slice =>
            for I in 1 .. R.List.Count loop
               Pattern_Syms (Item (R.List, I), Into);
            end loop;
         when others =>
            null;
      end case;
   end Pattern_Syms;

   --  패턴이 복사할 수 없는 부분을 묶는가: 그러면 매칭이 그것을 옮긴다
   function Takes (P : Node_Id) return Boolean is
      Syms : Symbol_Sets.Set;
   begin
      Pattern_Syms (P, Syms);
      return (for some X of Syms =>
                not Is_Copyable (Type_Id (Symbols.Get
                                           (Symbols.Symbol_Id (X)).Ty)));
   end Takes;

   --  패턴의 바인딩을 초기화한다
   procedure Bind (P : Node_Id; S : in out State) is
      Syms : Symbol_Sets.Set;
   begin
      Pattern_Syms (P, Syms);
      for X of Syms loop
         S.Assigned.Exclude (X);
         Store_Whole (S, X, P);
      end loop;
   end Bind;

   procedure Walk_List (L : List_Id; S : in out State) is
   begin
      for I in 1 .. L.Count loop
         Walk (Item (L, I), S);
      end loop;
   end Walk_List;

   function Find (Target : Node_Id) return Positive is
   begin
      for I in reverse Loops.First_Index .. Loops.Last_Index loop
         if Loops (I).Node = Target then
            return I;
         end if;
      end loop;
      raise Program_Error;
   end Find;

   --  while과 loop: 머리의 상태가 더 넓어지지 않을 때까지 조용히
   --  돌린 뒤, 그 상태로 한 번 더 돌며 진단한다
   procedure Walk_Loop (N : Node_Id; S : in out State) is
      R       : constant Node := Get (N);
      Head    : State := S;
      Saved   : constant Boolean := Silent;
      Exit_St : State;   --  조건식이 루프를 끝낸 상태
      Brk_St  : State;   --  break로 나간 상태

      procedure Once (Report : Boolean) is
         Body_St : State := Head;
         Ctx     : Loop_Context;
      begin
         Silent := Saved or else not Report;
         Ctx.Node := N;
         Loops.Append (Ctx);
         Exit_St := Dead_State;
         if R.Kind = N_While then
            if R.P /= No_Node and then Takes (R.P) then
               Walk (R.A, Body_St);
            else
               Inspect (R.A, Body_St);
            end if;
            Exit_St := Body_St;
            Bind (R.P, Body_St);
            Walk (R.B, Body_St);
            if R.List.Count > 0 then
               --  continue 뒤에도 continuation을 평가한다 (§7.5.1)
               Ctx := Loops.Last_Element;
               Body_St := Merge (Body_St, Ctx.Continues);
               Ctx.Continues := Dead_State;
               Loops.Replace_Element (Loops.Last_Index, Ctx);
               Walk (Item (R.List, 1), Body_St);
            end if;
         else
            Walk (R.A, Body_St);
         end if;
         Ctx := Loops.Last_Element;
         Loops.Delete_Last;
         Brk_St := Ctx.Breaks;
         Body_St := Merge (Body_St, Ctx.Continues);
         Head := Merge (Head, Body_St);
      end Once;

   begin
      for Round in 1 .. 64 loop
         declare
            Before : constant State := Head;
         begin
            Once (Report => False);
            exit when Head = Before;
         end;
      end loop;
      Once (Report => True);
      Silent := Saved;
      if R.Kind = N_While and then R.C /= No_Node then
         --  else 갈래 (§7.5.1)
         Bind (R.D, Exit_St);
         Walk (R.C, Exit_St);
      end if;
      S := Merge (Exit_St, Brk_St);
   end Walk_Loop;

   procedure Walk_Inner (N : Node_Id; S : in out State);

   procedure Walk (N : Node_Id; S : in out State) is
   begin
      if N = No_Node or else S.Dead then
         return;
      end if;
      if Get (N).Flags (F_Target) and then Get (N).Kind /= N_While
        and then Get (N).Kind /= N_Loop
      then
         --  express가 겨누는 구성: express한 상태가 구성 뒤로 이어진다
         declare
            Ctx : Loop_Context;
         begin
            Ctx.Node := N;
            Loops.Append (Ctx);
            Walk_Inner (N, S);
            Ctx := Loops.Last_Element;
            Loops.Delete_Last;
            S := Merge (S, Ctx.Breaks);
         end;
      else
         Walk_Inner (N, S);
      end if;
   end Walk;

   procedure Walk_Inner (N : Node_Id; S : in out State) is
   begin
      declare
         R : constant Node := Get (N);
      begin
         case R.Kind is
            when N_Name =>
               --  서브루틴 이름처럼 바인딩이 아닌 이름은 적재하지 않는다
               if Binding (N) /= 0 then
                  Load (N, S);
               elsif Static_Base (N) then
                  Static_Load (N);
               end if;

            when N_Field =>
               if Static_Base (N) then
                  Static_Load (N);
               elsif Root (N) /= 0 then
                  Load (N, S);
               elsif Kind (Type_Of (R.A)) in Ty_Ref | Ty_Slice then
                  --  참조 투명성: 참조를 옮기지 않는다
                  Inspect (R.A, S);
               else
                  Walk (R.A, S);
               end if;

            when N_Let =>
               if R.P /= No_Node and then R.B = No_Node then
                  --  패턴으로 미룬 초기화 (§4.3): 바인딩은 아직 비어 있다
                  declare
                     Syms : Symbol_Sets.Set;
                  begin
                     Pattern_Syms (R.P, Syms);
                     if not S.Dead then
                        for X of Syms loop
                           S.Uninit.Include (X);
                           S.Assigned.Exclude (X);
                           S.Invalid.Exclude (X);
                        end loop;
                     end if;
                  end;
                  return;
               elsif R.P /= No_Node then
                  --  패턴: 가져가는 부분이 있을 때만 옮긴다
                  if Takes (R.P) then
                     Walk (R.B, S);
                  else
                     Inspect (R.B, S);
                  end if;
                  if R.C /= No_Node then
                     declare
                        Else_St : State := S;
                     begin
                        Bind (R.D, Else_St);
                        Walk (R.C, Else_St);
                     end;
                  end if;
                  Bind (R.P, S);
                  return;
               end if;
               Walk (R.B, S);
               if R.Sym /= 0 and then not S.Dead then
                  if R.B = No_Node then
                     --  지연 초기화: 아직 아무것도 저장하지 않았다
                     S.Uninit.Include (R.Sym);
                     S.Assigned.Exclude (R.Sym);
                     S.Invalid.Exclude (R.Sym);
                  else
                     S.Assigned.Exclude (R.Sym);
                     Store_Whole (S, R.Sym, N);
                  end if;
               end if;

            when N_Assign =>
               declare
                  Target : constant Natural := Binding (R.A);
               begin
                  if Target /= 0 and then R.Op = P_Eq then
                     --  바인딩에 직접 저장하면 다시 유효해진다
                     Walk (R.B, S);
                     Store_Whole (S, Target, N);
                  elsif Target /= 0 then
                     --  복합 대입: 읽고 나서 저장한다
                     Require_Valid (S, Target, R.A);
                     Walk (R.B, S);
                     Store_Whole (S, Target, N);
                  else
                     --  구성 객체에 저장하거나 복합 대입: 바깥 객체가
                     --  유효해야 한다
                     if Root (R.A) /= 0 then
                        Require_Valid (S, Root (R.A), R.A);
                     elsif Get (R.A).Kind = N_Unary then
                        --  *p = v: 참조로 대상을 가리킬 뿐 옮기지 않는다
                        Inspect (Get (R.A).A, S);
                     else
                        Walk (R.A, S);
                     end if;
                     Walk (R.B, S);
                  end if;
               end;

            when N_Unary =>
               case R.Op is
                  when P_Percent =>
                     --  비관리 참조를 만드는 것은 적재가 아니다
                     if Root (R.A) = 0 and then not Static_Base (R.A) then
                        if Get (R.A).Kind = N_Unary then
                           Walk (Get (R.A).A, S);
                        else
                           Walk (R.A, S);
                        end if;
                     end if;
                  when P_Bang =>
                     --  극성 반전은 매칭하고 페이로드를 가져간다 (§7.2.1).
                     --  옮겨지는 것은 가져간 페이로드뿐이다 (§8.7).
                     if Is_Contract (Type_Of (R.A))
                       and then Payloads_Copyable (Type_Of (R.A))
                     then
                        Inspect (R.A, S);
                     else
                        Walk (R.A, S);
                     end if;
                  when P_Star =>
                     --  역참조는 참조로 대상을 가리킬 뿐 참조를 옮기지 않는다
                     Inspect (R.A, S);
                  when P_Amp | P_Dollar =>
                     --  관리 참조를 만드는 것은 적재가 아니지만, 무효인
                     --  객체에는 만들 수 없다
                     if Root (R.A) /= 0 then
                        Require_Valid (S, Root (R.A), R.A);
                     elsif Static_Base (R.A) then
                        null;  --  permanent object를 가리킬 뿐이다
                     elsif Get (R.A).Kind = N_Unary
                       and then Get (R.A).Op = P_Star
                     then
                        Inspect (Get (R.A).A, S);
                     else
                        Walk (R.A, S);
                     end if;
                  when others =>
                     Walk (R.A, S);
               end case;

            when N_Cast =>
               --  판별자 추출과 참조의 캐스트는 값을 옮기지 않는다
               if Is_Variant (Type_Of (R.A))
                 or else Kind (Type_Of (R.A)) in Ty_Ref | Ty_Slice
               then
                  Inspect (R.A, S);
               else
                  Walk (R.A, S);
               end if;

            when N_Binary =>
               if R.Op in K_And | K_Or | K_Xor then
                  --  피연산자는 매칭만 한다
                  Inspect (R.A, S);
                  if R.Op = K_Xor then
                     Inspect (R.B, S);
                  else
                     declare
                        Right : State := S;
                     begin
                        Inspect (R.B, Right);
                        S := Merge (S, Right);
                     end;
                  end if;
               else
                  Walk (R.A, S);
                  Walk (R.B, S);
               end if;

            when N_Repeat =>
               Walk (R.A, S);

            when N_Const_Block | N_Fence =>
               null;   --  번역 시점에 따로 평가한다 (§6.11)

            when N_Cas =>
               Walk (R.A, S);
               Walk (R.B, S);
               Walk (R.C, S);

            when N_Instruct =>
               --  in을 평가하고 out 바인딩에 저장한다 (§6.12)
               for I in 1 .. R.List.Count loop
                  Walk (Get (Item (R.List, I)).A, S);
               end loop;
               for I in 1 .. R.List.Count loop
                  if Get (Item (R.List, I)).B /= No_Node
                    and then Get (Get (Item (R.List, I)).B).Sym /= 0
                  then
                     Store_Whole (S, Get (Get (Item (R.List, I)).B).Sym, N);
                  end if;
               end loop;

            when N_Eval_Cond =>
               declare
                  Else_St : State := S;
               begin
                  Walk (R.B, S);
                  Walk (R.C, Else_St);
                  S := Merge (S, Else_St);
               end;

            when N_Call | N_Construct | N_Anon | N_Block | N_Array_Con =>
               if R.Kind = N_Call then
                  Walk (R.A, S);
               end if;
               Walk_List (R.List, S);

            when N_Field_Init =>
               Walk (R.A, S);

            when N_Airside =>
               Walk (R.A, S);

            when N_If =>
               if R.P /= No_Node and then Takes (R.P) then
                  Walk (R.A, S);
               else
                  Inspect (R.A, S);
               end if;
               declare
                  Else_St : State := S;
               begin
                  Bind (R.P, S);
                  Walk (R.B, S);
                  Bind (R.D, Else_St);
                  Walk (R.C, Else_St);
                  S := Merge (S, Else_St);
               end;

            when N_Match =>
               if (for some I in 1 .. R.List.Count =>
                     Takes (Get (Item (R.List, I)).P))
               then
                  Walk (R.A, S);
               else
                  Inspect (R.A, S);
               end if;
               declare
                  Cur    : State := S;
                  Result : State := Dead_State;
               begin
                  for I in 1 .. R.List.Count loop
                     declare
                        Alt : constant Node := Get (Item (R.List, I));
                        St  : State := Cur;
                     begin
                        Bind (Alt.P, St);
                        if Alt.A /= No_Node then
                           Inspect (Alt.A, St);
                           Cur := Merge (Cur, St);
                        end if;
                        Walk (Alt.B, St);
                        Result := Merge (Result, St);
                     end;
                  end loop;
                  S := Result;
               end;

            when N_While | N_Loop =>
               Walk_Loop (N, S);

            when N_Break | N_Continue | N_Express =>
               Walk (R.A, S);
               if R.Sym /= 0 and then not S.Dead then
                  declare
                     I   : constant Positive := Find (Node_Id (R.Sym));
                     Ctx : Loop_Context := Loops (I);
                  begin
                     if R.Kind in N_Break | N_Express then
                        Ctx.Breaks := Merge (Ctx.Breaks, S);
                     else
                        Ctx.Continues := Merge (Ctx.Continues, S);
                     end if;
                     Loops.Replace_Element (I, Ctx);
                  end;
               end if;
               S := Dead_State;

            when N_Return =>
               Walk (R.A, S);
               S := Dead_State;

            when others =>
               null;
         end case;
      end;
   end Walk_Inner;

   procedure Check_Transfers (Fn : Node_Id) is
      S : State;
   begin
      Loops.Clear;
      Silent := False;
      Walk (Get (Fn).B, S);
   end Check_Transfers;

end Flow;
