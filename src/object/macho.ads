with Ada.Containers.Vectors;
--  Mach-O: 어셈블리 지시어, 심볼 표기, 오브젝트 파일 쓰기
with Sections;

package MachO is

   --  C 계열 관례대로 외부 심볼 앞에 '_'를 붙인다
   function Symbol (Name : String) return String is ("_" & Name);

   --  어셈블러 지역 레이블: 심볼 표에 남지 않는다
   function Local_Label (Name : String) return String is ("L" & Name);

   --  링커 전용 심볼: 심볼 표에 지역 심볼로 남는다
   function Private_Symbol (Name : String) return String is ("l_" & Name);

   Text_Section  : constant String :=
     ".section __TEXT,__text,regular,pure_instructions";
   Const_Section : constant String := ".section __TEXT,__const";
   Data_Section  : constant String := ".section __DATA,__data";
   Ptr_Data_Section : constant String := ".section __DATA_CONST,__const";

   --  arm64 MH_OBJECT 파일 (KCSS -c의 object representation). 쓸 수 없으면
   --  False.
   function Write_Object (Obj : Sections.Object; Path : String)
                          return Boolean;

   --  Write_Object가 쓴 꼴의 MH_OBJECT를 읽는다. 읽을 수 없으면 False.
   function Read_Object (Path : String; Obj : out Sections.Object)
                         return Boolean;

   package Object_Vectors is new Ada.Containers.Vectors
     (Positive, Sections.Object, Sections."=");

   --  ar 묶음(name.sl, libname.a)의 오브젝트들. 읽을 수 없는 구성원이
   --  있으면 False.
   function Read_Archive (Path : String; Objs : out Object_Vectors.Vector)
                          return Boolean;

   --  From을 Into 뒤에 붙인다: 섹션은 16셀 정렬로 잇고, 정의된 지역 심볼은
   --  Unit으로 이름을 가르며, 외부 심볼은 이름으로 잇는다. 같은 외부 심볼을
   --  둘이 정의하면 진단을 내고 Ok는 거짓.
   procedure Merge (Into : in out Sections.Object; From : Sections.Object;
                    Unit : Positive; Ok : out Boolean);

end MachO;
