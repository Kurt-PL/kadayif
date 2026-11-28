--  링크 편집: 오브젝트를 실행 파일로 (KCSS §3의 link phase)
--
--  지금은 kadayif가 메모리에 만든 오브젝트 하나를 Mach-O arm64 실행
--  파일로 링크한다. 동적 라이브러리는 받고, 외부 .o와 정적
--  라이브러리는 아직 받지 않는다.
with Ada.Strings.Unbounded;
with Libraries;
with Sections;
with Targets;

package Linker is

   type Options is record
      --  -l로 찾은 라이브러리, 명령행 순서
      Libraries : Standard.Libraries.Library_Vectors.Vector;
      --  -R로 준 실행 시 검색 경로
      Rpaths    : Standard.Libraries.String_Vectors.Vector;
      --  진입점 심볼 (꾸미기 전 이름)
      Entry_Point : Ada.Strings.Unbounded.Unbounded_String :=
        Ada.Strings.Unbounded.To_Unbounded_String ("main");
      --  -G: 동적 라이브러리 (KCSS §4.3)
      Dylib     : Boolean := False;
      --  -s: 지역 심볼을 남기지 않는다 (KCSS §4.3)
      Strip     : Boolean := False;
      --  -Q size: 산출물 크기의 상한 (바이트, 0이면 없다, KCSS §4.7)
      Size_Limit : Long_Long_Integer := 0;
      --  함께 링크할 오브젝트 (kc -c가 만든 .o, KCSS §5)
      Objects   : Standard.Libraries.String_Vectors.Vector;
   end record;

   --  실패하면 진단을 내고 False
   function Link
     (Obj    : Sections.Object;
      Output : String;
      Target : Targets.Target;
      Opts   : Options) return Boolean;

end Linker;
