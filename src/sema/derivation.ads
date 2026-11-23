--  chain rules: derivation chain, routes, lifetime (§8.1.1, §8.1.2, §8.3)
--
--  서브루틴 본문(프레임) 하나를 작은 명령열로 낮춘 뒤, 규격이 말하는
--  선택(choice)을 그대로 세계(world) 하나로 삼아 앞으로 실행한다.
--  세계는 객체가 지키는(keeps) 참조, 참조의 referent, 그리고 각 참조의
--  possible referents·stem·파생 관계를 담는다. 한 선택에서 둘 이상이
--  가능하면 세계를 나눈다.
--
--  pending은 뒤를 보아야 정해지므로 의심(suspect)으로 바꾸어 앞으로
--  나른다. store-kind access가 pending일 수 있는 exclusive 참조 e와
--  겹치는데 e를 거치지 않으면 (e, 그 접근)을 의심으로 남기고, 그 뒤 e나
--  e에서 파생된 참조가 쓰이는 세계가 있으면 위반이다.
--
--  한 지점을 여러 번 지나면 참조는 방문마다 다르다 (§8.1.1). 한 생성
--  지점의 참조는 이번 방문, 직전 방문, 그보다 이른 방문들의 셋으로
--  나누어 두고, 마지막 것만 여럿을 합친다. 합친 참조나 요약 객체가 걸린
--  위반은 정확히 판정하지 못한 것이므로 위반으로 진단하지 않고 미구현으로
--  멈춘다. 그래서 이 검사는 적합한 프로그램을 위반으로 거절하지 않는다.
with AST;

package Derivation is

   procedure Check_Body (Fn : AST.Node_Id);

end Derivation;
