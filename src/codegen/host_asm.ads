--  instruct 블록의 명령 텍스트를 번역 기계의 어셈블러로 조립한다 (§6.12)
--
--  명령 텍스트의 문법은 구현 정의다. 이 구현은 그 텍스트를 호스트의
--  어셈블러에 넘겨 나온 기계어를 그대로 쓴다. 기호를 가리키는 텍스트는
--  재배치가 생기므로 받지 않는다.
with Ada.Containers.Vectors;
with Ada.Strings.Unbounded;
with Interfaces;

package Host_Asm is

   package Word_Vectors is new Ada.Containers.Vectors
     (Positive, Interfaces.Unsigned_32, Interfaces."=");

   procedure Assemble
     (Text  : String;
      Words : out Word_Vectors.Vector;
      Ok    : out Boolean;
      Why   : out Ada.Strings.Unbounded.Unbounded_String);

   --  전역 instruct 블록 (§4.14): 텍스트를 조립한 오브젝트를 Obj에 남긴다
   procedure Assemble_Object
     (Text : String;
      Obj  : String;
      Ok   : out Boolean;
      Why  : out Ada.Strings.Unbounded.Unbounded_String);

end Host_Asm;
