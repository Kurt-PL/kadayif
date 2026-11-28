--  번역 다섯 단계 구동 (§10.2): 소스 처리 → #add 수집 → 선언 수집 →
--  의미 분석·번역 시점 평가 → opaque code 방출
with Linker;

package Pipeline is

   type Stop_After is
     (Analysis,     --  -y: 4단계까지
      Instructions, --  -S: 어셈블리 텍스트
      Object_File,  --  -c: 오브젝트와 인터페이스 원천 (Output & ".kr")
      Artefact);    --  실행 파일

   --  번역 기계의 환경이 주는 접두 (KCSS -P, §10.6): Path는 절대 경로
   procedure Environment_Prefix (Name, Path : String);

   --  성공하면 True. 실패하면 출력을 남기지 않는다 (§2.8.1).
   function Translate
     (Input  : String;
      Output : String;
      Stop   : Stop_After;
      Link   : Linker.Options) return Boolean;

end Pipeline;
