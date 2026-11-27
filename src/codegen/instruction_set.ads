--  ISA가 구현할 추상 인터페이스
--
--  Emit은 c1974의 c1처럼 식 트리를 따라 내려가며 이 연산들을 부른다.
--  Temp는 c1의 레지스터 번호처럼 평가 깊이를 나타내는 가상 레지스터이고,
--  ISA가 실제 레지스터에 대응시킨다. 레지스터의 값은 언제나 표준형
--  (타입 폭을 넘는 비트를 부호 또는 0으로 채운 64비트)이다.
with Interfaces;
with Sections;
with Targets;

package Instruction_Set is

   type Temp is new Natural;
   type Label is new Positive;

   --  스칼라 값의 모양. Size는 셀(바이트) 수.
   type Scalar is record
      Size   : Positive := 8;
      Signed : Boolean  := False;
   end record;

   Word : constant Scalar := (8, False);

   type Condition is (Eq, Ne, Lt, Le, Gt, Ge, Lo, Ls, Hi, Hs);
   function Negate (C : Condition) return Condition is
     (case C is
        when Eq => Ne, when Ne => Eq,
        when Lt => Ge, when Ge => Lt, when Le => Gt, when Gt => Le,
        when Lo => Hs, when Hs => Lo, when Ls => Hi, when Hi => Ls);

   --  Shift_*는 64비트 레지스터 전체를 (횟수 mod 64)만큼 민다.
   --  Mul_High는 64비트 곱의 위쪽 64비트 (Ty.Signed로 부호를 정한다).
   type Arith_Op is (Add, Sub, Mul, Div, Remainder, Bit_And, Bit_Or, Bit_Xor,
                     Shift_Left, Shift_Right_Logical, Shift_Right_Arith,
                     Mul_High);
   type Unary_Op is (Neg, Bit_Not);

   type ISA is abstract tagged limited null record;

   --  동시에 쓸 수 있는 Temp의 수
   function Max_Temps (M : ISA) return Natural is abstract;

   --  오브젝트 형식 (지시어와 재배치 표기)
   function Format (M : ISA) return Targets.Format_Kind is abstract;

   --  서브루틴. Frame_Size는 자동 객체 영역의 셀 수.
   procedure Begin_Function
     (M : in out ISA; Symbol : String; Global : Boolean;
      Frame_Size : Natural) is abstract;
   procedure End_Function (M : in out ISA) is abstract;
   procedure Jump_To_Return (M : in out ISA) is abstract;

   function New_Label (M : in out ISA) return Label is abstract;
   procedure Place (M : in out ISA; L : Label) is abstract;
   procedure Jump (M : in out ISA; L : Label) is abstract;

   procedure Load_Immediate
     (M : in out ISA; Dst : Temp; Value : Interfaces.Unsigned_64)
   is abstract;
   procedure Move (M : in out ISA; Dst, Src : Temp) is abstract;

   --  프레임: Offset은 프레임 기준점 아래로의 거리
   procedure Load_Frame
     (M : in out ISA; Dst : Temp; Offset : Natural; Ty : Scalar)
   is abstract;
   procedure Store_Frame
     (M : in out ISA; Src : Temp; Offset : Natural; Ty : Scalar)
   is abstract;
   procedure Frame_Address (M : in out ISA; Dst : Temp; Offset : Natural)
   is abstract;

   --  [Addr + Offset]의 스칼라
   procedure Load_Field
     (M : in out ISA; Dst, Addr : Temp; Offset : Natural; Ty : Scalar)
   is abstract;
   procedure Store_Field
     (M : in out ISA; Src, Addr : Temp; Offset : Natural; Ty : Scalar)
   is abstract;

   --  정확히 Size(1–8)바이트: 적재는 0으로 확장하고, 저장은 하위 바이트만
   procedure Load_Bytes
     (M : in out ISA; Dst, Addr : Temp; Offset : Natural; Size : Positive)
   is abstract;
   procedure Store_Bytes
     (M : in out ISA; Src, Addr : Temp; Offset : Natural; Size : Positive)
   is abstract;

   --  집합체: [Dst .. Dst + Size)에 [Src ..)를 복사하거나 0으로 채운다
   procedure Copy_Memory (M : in out ISA; Dst, Src : Temp; Size : Natural)
   is abstract;
   procedure Zero_Memory (M : in out ISA; Dst : Temp; Size : Natural)
   is abstract;

   procedure Add_Immediate
     (M : in out ISA; Dst, Src : Temp; Value : Natural) is abstract;

   --  데이터 레이블의 주소
   --  실행 순서 펜스 (§8.4.2): 성질 집합에 맞는 가장 값싼 장벽
   type Fence_Properties is record
      Relay_Loads, Relay_Stores, Hold_Loads, Hold_Stores : Boolean := False;
   end record;
   procedure Fence (M : in out ISA; P : Fence_Properties) is abstract;

   --  비교 후 교환 (§8.6): Addr가 가리키는 Size 셀을 Expected와 비교해
   --  같으면 New를 쓴다. Expected에는 읽은 값이 남는다.
   procedure Compare_Swap
     (M : in out ISA; Expected, New_Value, Addr : Temp; Size : Positive)
   is abstract;

   --  부동소수점 (§5.4). 값은 Temp에 비트로 있다 (폭 Bits 밖은 0).
   --  Op는 Add, Sub, Mul, Div. 반올림은 가장 가까운 짝수로.
   procedure Float_Arith
     (M : in out ISA; Op : Arith_Op; Dst, Left, Right : Temp; Bits : Positive)
   is abstract;
   --  정수(Wide면 64비트) → 부동소수점
   procedure Float_From_Int
     (M : in out ISA; Dst, Src : Temp; Signed, Wide : Boolean;
      Bits : Positive) is abstract;
   --  부동소수점 → 정수 (0 쪽으로 자르고 포화, NaN은 0)
   procedure Int_From_Float
     (M : in out ISA; Dst, Src : Temp; Signed, Wide : Boolean;
      Bits : Positive) is abstract;
   --  형식 변환. To_Odd면 round-to-odd (64 → 32만).
   procedure Float_Convert
     (M : in out ISA; Dst, Src : Temp; From, To : Positive;
      To_Odd : Boolean := False) is abstract;
   --  부동소수점 인자·결과 레지스터 (0번이 결과)
   procedure Move_To_Fp_Argument
     (M : in out ISA; Index : Natural; Src : Temp; Bits : Positive)
   is abstract;
   procedure Move_From_Fp_Argument
     (M : in out ISA; Dst : Temp; Index : Natural; Bits : Positive)
   is abstract;

   --  실행을 멈춘다 (trap의 기본 동작, §7.10)
   procedure Halt (M : in out ISA) is abstract;

   --  스택에서 Size(16의 배수인 셀 수를 담은 Temp)만큼 잡고 그 주소를 Dst에.
   --  함수를 떠날 때 함께 풀린다 (다형 본문의 열린 타입 객체, §4.10.2).
   procedure Stack_Allocate (M : in out ISA; Dst, Size : Temp) is abstract;

   --  Dst := Src의 64비트 앞자리 0의 수
   procedure Count_Leading_Zeros (M : in out ISA; Dst, Src : Temp)
   is abstract;

   --  Size(Temp, 셀 수)만큼 Src에서 Dst로. Size는 망가뜨린다.
   procedure Copy_Memory_Dynamic (M : in out ISA; Dst, Src, Size : Temp)
   is abstract;

   --  instruct 블록 (§6.12): 이름으로 지정한 레지스터(mill identifier)와
   --  프레임 사이, 스택에 보존하고 되살리기, 조립한 기계어 그대로
   function Is_Mill_Register (M : ISA; Name : String) return Boolean
   is abstract;
   procedure Load_Frame_Named
     (M : in out ISA; Name : String; Offset : Natural; Ty : Scalar)
   is abstract;
   procedure Store_Frame_Named
     (M : in out ISA; Name : String; Offset : Natural; Ty : Scalar)
   is abstract;
   procedure Push_Named (M : in out ISA; Name : String) is abstract;
   procedure Pop_Named (M : in out ISA; Name : String) is abstract;
   procedure Raw_Word (M : in out ISA; W : Interfaces.Unsigned_32)
   is abstract;
   --  이름 붙인·차례 피연산자에 쓸 레지스터 (K번째), 너비 Size의 이름
   function Operand_Register (M : ISA; K : Natural; Size : Positive)
                              return String is abstract;

   --  가져온 데이터의 주소: GOT 칸에서 읽는다 (§10.5)
   procedure Import_Data_Address
     (M : in out ISA; Dst : Temp; Symbol : String) is abstract;

   --  가져온 서브루틴의 주소 (§5.10)
   procedure Import_Address (M : in out ISA; Dst : Temp; Symbol : String)
   is abstract;
   procedure Data_Address (M : in out ISA; Dst : Temp; Symbol : String)
   is abstract;

   procedure Arith
     (M : in out ISA; Op : Arith_Op; Dst, Left, Right : Temp; Ty : Scalar)
   is abstract;
   procedure Unary (M : in out ISA; Op : Unary_Op; Dst, Src : Temp)
   is abstract;

   --  레지스터를 Ty의 표준형으로 맞춘다
   procedure Normalize (M : in out ISA; R : Temp; Ty : Scalar) is abstract;

   procedure Compare_And_Set
     (M : in out ISA; Dst, Left, Right : Temp; C : Condition) is abstract;
   procedure Compare_And_Branch
     (M : in out ISA; Left, Right : Temp; C : Condition; Target : Label)
   is abstract;
   --  R = Value 이면(Equal) 또는 아니면 Target으로
   procedure Test_And_Branch
     (M : in out ISA; R : Temp; Value : Natural; Equal : Boolean;
      Target : Label) is abstract;

   --  호출
   procedure Save_Temp (M : in out ISA; R : Temp) is abstract;

   --  서브루틴에 들어온 뒤 밀어 둔 스택 셀 수 (내보낸 순서대로 센다), 그리고
   --  센 수는 그대로 두고 sp만 되돌리기 (식 밖으로 뛰는 break·continue)
   function Stack_Depth (M : ISA) return Natural is abstract;
   procedure Drop_Stack (M : in out ISA; Bytes : Natural) is abstract;
   procedure Restore_Temp (M : in out ISA; R : Temp) is abstract;
   procedure Reserve_Outgoing (M : in out ISA; Size : Natural) is abstract;
   procedure Release_Outgoing (M : in out ISA; Size : Natural) is abstract;
   procedure Store_Outgoing
     (M : in out ISA; Src : Temp; Offset : Natural; Ty : Scalar)
   is abstract;
   procedure Move_To_Argument (M : in out ISA; Index : Natural; Src : Temp)
   is abstract;
   procedure Move_From_Argument
     (M : in out ISA; Dst : Temp; Index : Natural) is abstract;
   --  나가는 스택 인자 영역의 Offset 주소
   procedure Stack_Address (M : in out ISA; Dst : Temp; Offset : Natural)
   is abstract;
   --  들어온 스택 인자 영역의 Offset 주소
   procedure Incoming_Address
     (M : in out ISA; Dst : Temp; Offset : Natural) is abstract;
   --  스택 포인터 기준 Offset의 한 워드를 읽는다
   procedure Load_Stack (M : in out ISA; Dst : Temp; Offset : Natural)
   is abstract;
   procedure Call (M : in out ISA; Symbol : String) is abstract;
   --  Target이 담은 주소의 서브루틴을 부른다
   procedure Call_Register (M : in out ISA; Target : Temp) is abstract;
   procedure Move_From_Result (M : in out ISA; Dst : Temp) is abstract;
   procedure Move_To_Result (M : in out ISA; Src : Temp) is abstract;

   --  진입 시 인자: 레지스터 Index의 값을 프레임에 저장하거나,
   --  호출자 스택의 Offset에서 읽는다
   procedure Store_Incoming
     (M : in out ISA; Index : Natural; Offset : Natural; Ty : Scalar)
   is abstract;
   procedure Load_Incoming
     (M : in out ISA; Dst : Temp; Offset : Natural; Ty : Scalar)
   is abstract;

   --  모은 명령을 내보낸다: 어셈블리 텍스트(Listing)로, 또는 기계어와
   --  심볼·재배치를 Obj의 Text 섹션으로
   procedure Write_Text (M : ISA) is abstract;
   procedure Write_Code (M : ISA; Obj : in out Sections.Object) is abstract;

end Instruction_Set;
