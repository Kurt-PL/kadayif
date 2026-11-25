--  타깃 독립 c1 구동부: 식 트리 → Instruction_Set 경유 명령열
--
--  c1974의 rcexpr처럼 식을 세 문맥으로 내린다. 값 문맥은 Temp 하나에
--  값을 남기고, 효과 문맥은 값을 버리고, 조건 문맥은 계약의 성패에
--  따라 분기한다. 피연산자는 언제나 앞쪽부터 평가한다 (§2.1.1).
with AST;
with Calling;
with Instruction_Set;
with Sections;

package Emit is

   --  의미 분석을 마친 단위를 M의 명령 버퍼와 Obj의 데이터로 내린다.
   --  번역 한계나 미구현 요소를 만나면 진단을 내고 OK는 False다.
   --  Helper면 번역 시점 평가의 도우미를 만든다 (§6.11): 번역 기계에서
   --  평가하는 것으로 xlat?를 고르고, 진입점 kxe_main은 Check.Roots를
   --  차례로 평가해 그 셀을 표준 출력에 쓴다. 프로그램 기계 환경의
   --  서브루틴을 부르면 종료 코드 Forbidden_Exit로 끝난다 (§10.5).
   Forbidden_Exit : constant := 70;
   Trap_Exit      : constant := 71;   --  번역 시점 평가가 trap을 불렀다
   Helper_Entry   : constant String := "kxe_main";

   procedure Generate
     (Unit       : AST.Node_Id;
      M          : in out Instruction_Set.ISA'Class;
      Convention : Calling.Convention'Class;
      Obj        : in out Sections.Object;
      OK         : out Boolean;
      Helper     : Boolean := False);

   --  Generate의 결과를 어셈블리 텍스트로
   function Text
     (M : Instruction_Set.ISA'Class; Obj : Sections.Object) return String;

end Emit;
