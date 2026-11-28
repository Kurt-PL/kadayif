with AArch64.Encode;
with Ada.Containers.Indefinite_Vectors;
with Ada.Containers.Vectors;
with Ada.Streams.Stream_IO;
with Ada.Strings.Unbounded;
with Diagnostics;
with GNAT.OS_Lib;
with GNAT.SHA256;
with Interfaces;

package body MachO.Executable is

   use Ada.Strings.Unbounded;
   use Interfaces;
   use Sections;

   package E renames AArch64.Encode;

   --  arm64 macOS의 가상 메모리 페이지와 코드 서명이 해시하는 페이지
   VM_Page   : constant := 16#4000#;
   Hash_Page : constant := 16#1000#;
   --  이미지의 가상 주소 기준: 실행 파일은 __PAGEZERO 뒤, 동적 라이브러리는 0
   Base      : Unsigned_64 := 16#1_0000_0000#;

   Dylinker : constant String := "/usr/lib/dyld";

   function Align (N, A : Natural) return Natural is ((N + A - 1) / A * A);

   package Index_Vectors is new Ada.Containers.Vectors (Positive, Positive);

   --  export trie (dyld): 이름 → 이미지 기준 주소. 이름은 정렬되어 있다.
   package Name_Vectors is new Ada.Containers.Indefinite_Vectors
     (Positive, String);
   package Nat_Vectors is new Ada.Containers.Vectors (Positive, Natural);

   function Export_Trie
     (Names : Name_Vectors.Vector; Addrs : Nat_Vectors.Vector)
      return Byte_Vectors.Vector
   is
      type Edge is record
         Label : Unbounded_String;
         Child : Positive;
      end record;
      package Edge_Vectors is new Ada.Containers.Vectors (Positive, Edge);
      type Trie_Node is record
         Terminal : Boolean := False;
         Addr     : Natural := 0;
         Edges    : Edge_Vectors.Vector;
         Offset   : Natural := 0;
      end record;
      package Node_Vectors is new Ada.Containers.Vectors
        (Positive, Trie_Node);
      Nodes : Node_Vectors.Vector;

      function Nm (K : Positive) return String is (Names.Element (K));

      function Uleb_Len (V : Natural) return Positive is
         X : Natural := V;
         L : Positive := 1;
      begin
         while X >= 128 loop
            X := X / 128;
            L := L + 1;
         end loop;
         return L;
      end Uleb_Len;

      --  Names (Lo .. Hi)는 앞 L 글자가 같다
      function Build (Lo, Hi : Positive; L : Natural) return Positive is
         Me : Trie_Node;
         I  : Natural := Lo;
         Id : Positive;
      begin
         Nodes.Append (Me);
         Id := Nodes.Last_Index;
         if Lo <= Hi and then Nm (Lo)'Length = L then
            Me.Terminal := True;
            Me.Addr := Addrs (Lo);
            I := Lo + 1;
         end if;
         while I <= Hi loop
            declare
               C : constant Character := Nm (I) (Nm (I)'First + L);
               J : Natural := I;
               P : Natural;
            begin
               while J + 1 <= Hi
                 and then Nm (J + 1)'Length > L
                 and then Nm (J + 1) (Nm (J + 1)'First + L) = C
               loop
                  J := J + 1;
               end loop;
               --  그 무리의 가장 긴 공통 머리
               P := L + 1;
               loop
                  exit when Nm (I)'Length <= P;
                  declare
                     Ok : Boolean := True;
                  begin
                     for K in I .. J loop
                        if Nm (K)'Length <= P
                          or else Nm (K) (Nm (K)'First + P)
                                  /= Nm (I) (Nm (I)'First + P)
                        then
                           Ok := False;
                        end if;
                     end loop;
                     exit when not Ok;
                  end;
                  P := P + 1;
               end loop;
               declare
                  Child : constant Positive := Build (I, J, P);
               begin
                  Me.Edges.Append
                    (Edge'(To_Unbounded_String
                        (Nm (I) (Nm (I)'First + L
                                    .. Nm (I)'First + P - 1)),
                      Child));
               end;
               I := J + 1;
            end;
         end loop;
         Nodes.Replace_Element (Id, Me);
         return Id;
      end Build;

      function Size_Of (N : Trie_Node) return Natural is
         S : Natural := 1;   --  자식 수
      begin
         if N.Terminal then
            S := S + Uleb_Len (1 + Uleb_Len (N.Addr))
              + 1 + Uleb_Len (N.Addr);
         else
            S := S + 1;
         end if;
         for E of N.Edges loop
            S := S + Length (E.Label) + 1 + Uleb_Len (Nodes (E.Child).Offset);
         end loop;
         return S;
      end Size_Of;

      Out_B   : Byte_Vectors.Vector;
      Changed : Boolean := True;
      Root    : Positive;

      procedure Uleb (V : Natural) is
         X : Natural := V;
      begin
         loop
            if X < 128 then
               Out_B.Append (Byte (X));
               exit;
            end if;
            Out_B.Append (Byte (X mod 128 + 128));
            X := X / 128;
         end loop;
      end Uleb;
   begin
      if Names.Is_Empty then
         Nodes.Append (Trie_Node'(others => <>));
         Root := 1;
      else
         Root := Build (1, Natural (Names.Length), 0);
      end if;
      pragma Assert (Root = 1);
      --  자리를 정한다: 크기가 바뀌지 않을 때까지
      while Changed loop
         Changed := False;
         declare
            Off : Natural := 0;
         begin
            for I in Nodes.First_Index .. Nodes.Last_Index loop
               if Nodes (I).Offset /= Off then
                  declare
                     N : Trie_Node := Nodes (I);
                  begin
                     N.Offset := Off;
                     Nodes.Replace_Element (I, N);
                     Changed := True;
                  end;
               end if;
               Off := Off + Size_Of (Nodes (I));
            end loop;
         end;
      end loop;
      for N of Nodes loop
         if N.Terminal then
            Uleb (1 + Uleb_Len (N.Addr));
            Out_B.Append (0);   --  EXPORT_SYMBOL_FLAGS_KIND_REGULAR
            Uleb (N.Addr);
         else
            Out_B.Append (0);
         end if;
         Out_B.Append (Byte (N.Edges.Length));
         for E of N.Edges loop
            for Ch of To_String (E.Label) loop
               Out_B.Append (Byte (Character'Pos (Ch)));
            end loop;
            Out_B.Append (0);
            Uleb (Nodes (E.Child).Offset);
         end loop;
      end loop;
      return Out_B;
   end Export_Trie;

   function Write
     (Obj        : Sections.Object;
      Path       : String;
      Entry_Name : String;
      Identifier : String;
      Dylibs     : Libraries.Library_Vectors.Vector;
      Rpaths     : Libraries.String_Vectors.Vector;
      Strip      : Boolean := False;
      Dylib      : Boolean := False;
      Install    : String := "") return Boolean
   is
      --  동적 라이브러리에는 __PAGEZERO가 없다: 세그먼트 번호가 하나 당겨진다
      Z    : constant Natural := (if Dylib then 1 else 0);
      Buf  : Byte_Vectors.Vector;
      Code : Byte_Vectors.Vector := Obj.Contents (Text);

      ------------------------------------------------------------------
      --  바이트 쓰기 (Mach-O는 리틀 엔디언, 코드 서명은 빅 엔디언)

      procedure U8 (V : Natural) is
      begin
         Buf.Append (Byte (V));
      end U8;

      procedure U16 (V : Natural) is
      begin
         U8 (V mod 256);
         U8 (V / 256);
      end U16;

      procedure U32 (V : Unsigned_32) is
      begin
         for K in 0 .. 3 loop
            Buf.Append (Byte (Shift_Right (V, 8 * K) and 16#FF#));
         end loop;
      end U32;

      procedure U32 (V : Natural) is
      begin
         U32 (Unsigned_32 (V));
      end U32;

      procedure U64 (V : Unsigned_64) is
      begin
         U32 (Unsigned_32 (V and 16#FFFF_FFFF#));
         U32 (Unsigned_32 (Shift_Right (V, 32)));
      end U64;

      procedure U64 (V : Natural) is
      begin
         U64 (Unsigned_64 (V));
      end U64;

      procedure BE32_Word (V : Unsigned_32) is
      begin
         for K in reverse 0 .. 3 loop
            Buf.Append (Byte (Shift_Right (V, 8 * K) and 16#FF#));
         end loop;
      end BE32_Word;

      procedure BE32 (V : Natural) is
      begin
         BE32_Word (Unsigned_32 (V));
      end BE32;

      procedure BE64 (V : Natural) is
      begin
         BE32 (0);
         BE32 (V);
      end BE64;

      procedure Name16 (S : String) is
      begin
         for K in 1 .. 16 loop
            U8 (if K <= S'Length then Character'Pos (S (S'First + K - 1))
                else 0);
         end loop;
      end Name16;

      procedure Text_Bytes (S : String) is
      begin
         for C of S loop
            U8 (Character'Pos (C));
         end loop;
      end Text_Bytes;

      procedure Pad_To (N : Natural) is
      begin
         while Natural (Buf.Length) < N loop
            U8 (0);
         end loop;
      end Pad_To;

      function Word_At (V : Byte_Vectors.Vector; Off : Natural)
                        return Unsigned_32 is
        (Unsigned_32 (V.Element (Off))
         or Shift_Left (Unsigned_32 (V.Element (Off + 1)), 8)
         or Shift_Left (Unsigned_32 (V.Element (Off + 2)), 16)
         or Shift_Left (Unsigned_32 (V.Element (Off + 3)), 24));

      procedure Put_Word
        (V : in out Byte_Vectors.Vector; Off : Natural; W : Unsigned_32) is
      begin
         for K in 0 .. 3 loop
            V.Replace_Element
              (Off + K, Byte (Shift_Right (W, 8 * K) and 16#FF#));
         end loop;
      end Put_Word;

      procedure Segment
        (Name : String; VM_Addr, VM_Size : Unsigned_64;
         File_Off, File_Size : Natural; Prot : Natural; N_Sects : Natural;
         Flags : Natural := 0) is
      begin
         U32 (Natural'(16#19#));
         U32 (72 + 80 * N_Sects);
         Name16 (Name);
         U64 (VM_Addr);
         U64 (VM_Size);
         U64 (File_Off);
         U64 (File_Size);
         U32 (Prot);
         U32 (Prot);
         U32 (N_Sects);
         U32 (Flags);
      end Segment;

      procedure Section
        (Name, Seg : String; Off, Size, Align_Log2 : Natural;
         Flags : Unsigned_32; Reserved1, Reserved2 : Natural := 0) is
      begin
         Name16 (Name);
         Name16 (Seg);
         U64 (Base + Unsigned_64 (Off));
         U64 (Size);
         U32 (Off);
         U32 (Align_Log2);
         U32 (Natural'(0));
         U32 (Natural'(0));
         U32 (Flags);
         U32 (Reserved1);
         U32 (Reserved2);
         U32 (Natural'(0));
      end Section;

      ------------------------------------------------------------------
      --  가져오는 심볼과 진입점

      Imports  : Index_Vectors.Vector;
      Ordinals : Index_Vectors.Vector;  --  가져오는 심볼마다 라이브러리 순번
      Entry_Sym : Natural := 0;

      --  경로를 담는 로드 명령의 크기
      function Path_Command (Header : Natural; Text : String) return Natural
      is (Align (Header + Text'Length + 1, 8));

   begin
      Base := (if Dylib then 0 else 16#1_0000_0000#);
      for R of Obj.Relocs loop
         if not Obj.Symbols (R.Target).Defined then
            --  가져온 서브루틴의 주소(adrp/add)는 그 stub을 가리킨다
            if not Imports.Contains (R.Target) then
               --  자료 안의 주소(Abs64)는 dyld가 bind한다
               Imports.Append (R.Target);
            end if;
         end if;
      end loop;
      for I in Obj.Symbols.First_Index .. Obj.Symbols.Last_Index loop
         if Obj.Symbols (I).Name = Entry_Name
           and then Obj.Symbols (I).Defined
           and then Obj.Symbols (I).Section = Text
         then
            Entry_Sym := I;
         end if;
      end loop;
      --  가져오는 심볼마다 처음 내보내는 라이브러리. 내보내기를 다 알지
      --  못하는 라이브러리는 다른 데서 찾지 못했을 때의 마지막 후보다.
      for I of Imports loop
         declare
            Name    : constant String := To_String (Obj.Symbols (I).Name);
            Found   : Natural := 0;
            Partial : Natural := 0;
         begin
            for D in Dylibs.First_Index .. Dylibs.Last_Index loop
               if Found = 0 and then Dylibs (D).Exports.Contains (Name) then
                  Found := D;
               elsif Partial = 0 and then Dylibs (D).Partial then
                  Partial := D;
               end if;
            end loop;
            if Found = 0 then
               Found := Partial;
            end if;
            if Found = 0 then
               Diagnostics.Report
                 (Diagnostics.Error,
                  "link edit failed: undefined symbol '" & Name
                  & "' in the linked libraries");
               return False;
            end if;
            Ordinals.Append (Found);
         end;
      end loop;

      if Entry_Sym = 0 and then not Dylib then
         Diagnostics.Report
           (Diagnostics.Error,
            "link edit failed: no entry point '" & Entry_Name & "'");
         return False;
      end if;

      declare
         N_Imp    : constant Natural := Natural (Imports.Length);
         PD_Len   : constant Natural := Size (Obj, Sections.Ptr_Data);
         Has_PD   : constant Boolean := PD_Len > 0;
         Has_Data : constant Boolean := N_Imp > 0 or else Has_PD;
         Has_RW   : constant Boolean := Size (Obj, Sections.Data) > 0;
         N_Segs   : constant Natural :=
           3 - Z + (if Has_Data then 1 else 0) + (if Has_RW then 1 else 0);

         Dylinker_Cmd : constant Natural :=
           (if Dylib then Path_Command (24, Install)
            else Align (12 + Dylinker'Length + 1, 8));
         Dylib_Cmds   : constant Natural :=
           [for L of Dylibs => Path_Command
              (24, To_String (L.Install_Name))]'Reduce ("+", 0);
         Rpath_Cmds   : constant Natural :=
           [for R of Rpaths => Path_Command (12, R)]'Reduce ("+", 0);
         N_Cmds : constant Natural :=
           N_Segs + 7 + Natural (Dylibs.Length) + Natural (Rpaths.Length)
           + (if Dylib then 1 else 0);   --  LC_UUID
         Cmds : constant Natural :=
           (if Dylib then 0 else 72) + (72 + 3 * 80)
           + (if Has_Data then 72 + 80 + (if Has_PD then 80 else 0) else 0)
           + (if Has_RW then 72 + 80 else 0) + 72
           + 16 + 24 + 80 + Dylinker_Cmd + 24 + (if Dylib then 16 else 24)
           + Dylib_Cmds + Rpath_Cmds + (if Dylib then 24 else 0)
           + 16;

         --  __TEXT: 헤더, 로드 명령, __text, __stubs, __const
         Text_Off  : constant Natural := Align (32 + Cmds, 16);
         Text_Len  : constant Natural := Natural (Code.Length);
         Stubs_Off : constant Natural := Align (Text_Off + Text_Len, 4);
         Stubs_Len : constant Natural := 12 * N_Imp;
         Const_Off : constant Natural := Align (Stubs_Off + Stubs_Len, 8);
         Const_Len : constant Natural := Size (Obj, Const);
         Text_Seg  : constant Natural :=
           Align (Const_Off + Const_Len, VM_Page);

         --  __DATA_CONST: __got
         Data_Off  : constant Natural := Text_Seg;
         Got_Len   : constant Natural := 8 * N_Imp;
         PD_Off    : constant Natural := Align (Data_Off + Got_Len, 16);
         Data_Seg  : constant Natural :=
           (if Has_Data then Align (PD_Off + PD_Len - Data_Off, VM_Page)
            else 0);

         --  __DATA: __data (permanent object, §2.2.6)
         RW_Off    : constant Natural := Data_Off + Data_Seg;
         RW_Len    : constant Natural := Size (Obj, Sections.Data);
         RW_Seg    : constant Natural :=
           (if Has_RW then Align (RW_Len, VM_Page) else 0);
         LE_Off    : constant Natural := RW_Off + RW_Seg;

         --  chained fixups (LE_Off에서 시작하는 덩어리 안의 오프셋)
         Image_Size   : constant Natural := 4 + 4 * N_Segs;
         Seg_Info     : constant Natural :=
           (if Has_Data then Align (32 + Image_Size, 8)
            else 32 + Image_Size);
         Data_Pages   : constant Natural := Data_Seg / VM_Page;
         Seg_Size     : constant Natural :=
           (if Has_Data then 22 + 2 * Data_Pages else 0);
         --  __DATA 안의 포인터 (참조를 담는 permanent object)
         RW_Fix       : constant Boolean :=
           (for some R of Obj.Relocs =>
              R.Kind = Abs64 and then R.Section = Sections.Data);
         RW_Index     : constant Natural := (if Has_Data then 3 else 2) - Z;
         RW_Info      : constant Natural := Align (Seg_Info + Seg_Size, 8);
         RW_Pages     : constant Natural := RW_Seg / VM_Page;
         RW_Size      : constant Natural :=
           (if RW_Fix then 22 + 2 * RW_Pages else 0);
         Imports_Off  : constant Natural :=
           (if RW_Fix then Align (RW_Info + RW_Size, 4)
            else Align (Seg_Info + Seg_Size, 4));
         Symbols_Off  : constant Natural := Imports_Off + 4 * N_Imp;

         function Import_Name (K : Positive) return String is
           (To_String (Obj.Symbols (Imports (K)).Name));

         Symbols_Len : Natural := 0;
      begin
         for K in 1 .. N_Imp loop
            Symbols_Len := Symbols_Len + Import_Name (K)'Length + 1;
         end loop;

         declare
            Fixups_Size : constant Natural :=
              Align (Symbols_Off + Symbols_Len, 8);

            --  심볼 표: 지역, 정의된 외부(이름 순), 가져온 것
            Locals, Externals : Index_Vectors.Vector;
            Header_Name : constant String :=
              (if Dylib then "__mh_dylib_header" else "__mh_execute_header");
            N_Syms : Natural;

            function Name_Of (I : Positive) return String is
              (To_String (Obj.Symbols (I).Name));
         begin
            for I in Obj.Symbols.First_Index .. Obj.Symbols.Last_Index loop
               if Obj.Symbols (I).Defined then
                  if Obj.Symbols (I).Global then
                     declare
                        Pos : Positive := Externals.Last_Index + 1;
                     begin
                        for J in Externals.First_Index .. Externals.Last_Index
                        loop
                           if Name_Of (I) < Name_Of (Externals (J)) then
                              Pos := J;
                              exit;
                           end if;
                        end loop;
                        Externals.Insert (Pos, I);
                     end;
                  elsif not Strip then
                     Locals.Append (I);
                  end if;
               end if;
            end loop;
            N_Syms := Natural (Locals.Length) + 1
              + Natural (Externals.Length) + N_Imp;

            declare
               --  동적 라이브러리가 내보내는 것: 정의된 외부 심볼 (이름 순)
               function Export_Addr (I : Positive) return Natural is
                 (Obj.Symbols (I).Offset
                  + (case Obj.Symbols (I).Section is
                       when Text  => Text_Off,
                       when Const => Const_Off,
                       when Sections.Data => RW_Off,
                       when Ptr_Data => PD_Off));
               function Make_Trie return Byte_Vectors.Vector is
                  Ns : Name_Vectors.Vector;
                  As : Nat_Vectors.Vector;
               begin
                  if Dylib then
                     for I of Externals loop
                        Ns.Append (Name_Of (I));
                        As.Append (Export_Addr (I));
                     end loop;
                  end if;
                  return Export_Trie (Ns, As);
               end Make_Trie;
               Trie     : constant Byte_Vectors.Vector := Make_Trie;
               Trie_Off : constant Natural := LE_Off + Fixups_Size;
               Trie_Len : constant Natural :=
                 (if Dylib then Align (Natural (Trie.Length), 8) else 0);
               Sym_Off  : constant Natural := Trie_Off + Trie_Len;
               Ind_Off  : constant Natural := Sym_Off + 16 * N_Syms;
               Str_Off  : constant Natural := Ind_Off + 8 * N_Imp;

               Strings  : Unbounded_String :=
                 To_Unbounded_String ("" & ASCII.NUL);
               Str_Size : Natural;
               Sig_Off  : Natural;
               Slots    : Natural;
               CD_Len   : Natural;
               Sig_Size : Natural;
               LE_Size  : Natural;

               function Addr_Of (I : Positive) return Natural is
                 (Obj.Symbols (I).Offset
                  + (case Obj.Symbols (I).Section is
                       when Text  => Text_Off,
                       when Const => Const_Off,
                       when Sections.Data => RW_Off,
                       when Ptr_Data => PD_Off));

               --  __DATA_CONST 안의 포인터 자리 (세그먼트 기준 오프셋 순)
               type Fixup is record
                  Offset : Natural;
                  Bind   : Boolean;
                  --  바인드면 가져온 것의 번호, 아니면 가리키는 곳의
                  --  파일 오프셋
                  Value  : Natural;
               end record;
               package Fixup_Vectors is new Ada.Containers.Vectors
                 (Positive, Fixup);
               function Before (A, B : Fixup) return Boolean is
                 (A.Offset < B.Offset);
               package Fixup_Sort is new Fixup_Vectors.Generic_Sorting
                 (Before);
               Fixups    : Fixup_Vectors.Vector;
               RW_Fixups : Fixup_Vectors.Vector;

               function Undefined_Index (K : Positive) return Natural is
                 (Natural (Locals.Length) + 1 + Natural (Externals.Length)
                  + K - 1);

               procedure Nlist
                 (Name : String; N_Type, Sect, Desc : Natural;
                  Value : Unsigned_64) is
               begin
                  U32 (Length (Strings));
                  Append (Strings, Name & ASCII.NUL);
                  U8 (N_Type);
                  U8 (Sect);
                  U16 (Desc);
                  U64 (Value);
               end Nlist;

               procedure Defined_Nlist (I : Positive; Ext : Boolean) is
               begin
                  Nlist (Name_Of (I), 16#0E# + (if Ext then 1 else 0),
                         (case Obj.Symbols (I).Section is
                            when Text  => 1,
                            when Const => 3,
                            when Ptr_Data => 5,
                            when Sections.Data =>
                              (if Has_Data then (if Has_PD then 6 else 5)
                               else 4)),
                         0, Base + Unsigned_64 (Addr_Of (I)));
               end Defined_Nlist;

            begin
               for K in 1 .. N_Imp loop
                  Fixups.Append (Fixup'(8 * (K - 1), True, K - 1));
               end loop;
               for R of Obj.Relocs loop
                  if R.Kind = Abs64 then
                     declare
                        Imp : constant Boolean :=
                          not Obj.Symbols (R.Target).Defined;
                        V   : constant Natural :=
                          (if Imp then Imports.Find_Index (R.Target) - 1
                           else Addr_Of (R.Target));
                     begin
                        if R.Section = Ptr_Data then
                           Fixups.Append
                             (Fixup'(PD_Off - Data_Off + R.Offset, Imp, V));
                        elsif R.Section = Sections.Data then
                           RW_Fixups.Append (Fixup'(R.Offset, Imp, V));
                        end if;
                     end;
                  end if;
               end loop;
               Fixup_Sort.Sort (Fixups);
               Fixup_Sort.Sort (RW_Fixups);

               --  문자열 표의 크기를 먼저 정한다
               declare
                  Total : Natural := 1 + Header_Name'Length + 1;
               begin
                  for I of Locals loop
                     Total := Total + Name_Of (I)'Length + 1;
                  end loop;
                  for I of Externals loop
                     Total := Total + Name_Of (I)'Length + 1;
                  end loop;
                  for K in 1 .. N_Imp loop
                     Total := Total + Import_Name (K)'Length + 1;
                  end loop;
                  Str_Size := Align (Total, 8);
               end;
               Sig_Off := Align (Str_Off + Str_Size, 16);
               Slots := (Sig_Off + Hash_Page - 1) / Hash_Page;
               CD_Len := 88 + Identifier'Length + 1 + 32 * Slots;
               Sig_Size := Align (20 + CD_Len, 16);
               LE_Size := Sig_Off + Sig_Size - LE_Off;

               ---------------------------------------------------------
               --  재배치 적용 (파일 오프셋 = 가상 주소 - Base)

               for R of Obj.Relocs loop
                  if R.Kind /= Abs64 then
                     declare
                        P : constant Natural := Text_Off + R.Offset;
                        T : Natural;
                        W : Unsigned_32 := Word_At (Code, R.Offset);
                     begin
                        if R.Kind in Got_Page21 | Got_Load12
                          and then not Obj.Symbols (R.Target).Defined
                        then
                           --  가져온 것의 GOT 칸
                           T := Data_Off
                             + 8 * (Imports.Find_Index (R.Target) - 1);
                        elsif R.Kind in Got_Page21 | Got_Load12 then
                           --  다른 오브젝트에서 온 정의: GOT를 거치지 않고
                           --  ldr를 add로 바꾼다 (GOT relaxation)
                           T := Addr_Of (R.Target);
                           if R.Kind = Got_Load12 then
                              W := 16#9100_0000# or (W and 16#3FF#);
                           end if;
                        elsif Obj.Symbols (R.Target).Defined then
                           T := Addr_Of (R.Target);
                        else
                           T := Stubs_Off + 12 * (Imports.Find_Index (R.Target)
                                                  - 1);
                        end if;
                        case R.Kind is
                           when Branch26 =>
                              W := E.Patch_Branch (W, (T - P) / 4);
                           when Page21 | Got_Page21 =>
                              W := E.Patch_Page (W, T / 4096 - P / 4096);
                           when Got_Load12 =>
                              W := E.Patch_Imm12
                                (W, (if Obj.Symbols (R.Target).Defined
                                     then T mod 4096
                                     else (T mod 4096) / 8));
                           when Page_Off12 =>
                              W := E.Patch_Imm12 (W, T mod 4096);
                           when Abs64 =>
                              null;
                        end case;
                        Put_Word (Code, R.Offset, W);
                     end;
                  end if;
               end loop;

               ---------------------------------------------------------
               --  mach_header_64

               U32 (Unsigned_32'(16#FEED_FACF#));
               U32 (Unsigned_32'(16#0100_000C#));
               U32 (Natural'(0));
               --  MH_EXECUTE 또는 MH_DYLIB
               U32 (Natural'(if Dylib then 6 else 2));
               U32 (N_Cmds);
               U32 (Cmds);
               --  NOUNDEFS | DYLDLINK | TWOLEVEL | PIE, 또는
               --  NOUNDEFS | DYLDLINK | TWOLEVEL | NO_REEXPORTED_DYLIBS
               U32 (Unsigned_32'(if Dylib then 16#0010_0085#
                                 else 16#0020_0085#));
               U32 (Natural'(0));

               if not Dylib then
                  Segment ("__PAGEZERO", 0, Base, 0, 0, 0, 0);
               end if;
               Segment ("__TEXT", Base, Unsigned_64 (Text_Seg), 0, Text_Seg,
                        5, 3);
               Section ("__text", "__TEXT", Text_Off, Text_Len, 2,
                        16#8000_0400#);
               Section ("__stubs", "__TEXT", Stubs_Off, Stubs_Len, 2,
                        16#8000_0408#, 0, 12);
               Section ("__const", "__TEXT", Const_Off, Const_Len, 3, 0);
               if Has_Data then
                  --  SG_READ_ONLY: 바인딩을 마치면 읽기 전용
                  Segment ("__DATA_CONST", Base + Unsigned_64 (Data_Off),
                           Unsigned_64 (Data_Seg), Data_Off, Data_Seg, 3,
                           (if Has_PD then 2 else 1), 16#10#);
                  Section ("__got", "__DATA_CONST", Data_Off, Got_Len, 3,
                           16#6#, N_Imp);
                  if Has_PD then
                     Section ("__const", "__DATA_CONST", PD_Off, PD_Len, 4,
                              0);
                  end if;
               end if;
               if Has_RW then
                  Segment ("__DATA", Base + Unsigned_64 (RW_Off),
                           Unsigned_64 (RW_Seg), RW_Off, RW_Seg, 3, 1);
                  Section ("__data", "__DATA", RW_Off, RW_Len, 3, 0);
               end if;
               Segment ("__LINKEDIT", Base + Unsigned_64 (LE_Off),
                        Unsigned_64 (Align (LE_Size, VM_Page)), LE_Off,
                        LE_Size, 1, 0);

               --  LC_DYLD_CHAINED_FIXUPS
               U32 (Unsigned_32'(16#8000_0034#));
               U32 (Natural'(16));
               U32 (LE_Off);
               U32 (Fixups_Size);

               --  LC_SYMTAB
               U32 (Natural'(2));
               U32 (Natural'(24));
               U32 (Sym_Off);
               U32 (N_Syms);
               U32 (Str_Off);
               U32 (Str_Size);

               --  LC_DYSYMTAB
               U32 (Natural'(16#B#));
               U32 (Natural'(80));
               U32 (Natural'(0));
               U32 (Natural (Locals.Length));
               U32 (Natural (Locals.Length));
               U32 (Natural (Externals.Length) + 1);
               U32 (Natural (Locals.Length) + Natural (Externals.Length) + 1);
               U32 (N_Imp);
               for K in 1 .. 6 loop
                  U32 (Natural'(0));
               end loop;
               U32 ((if N_Imp > 0 then Ind_Off else 0));
               U32 (2 * N_Imp);
               for K in 1 .. 4 loop
                  U32 (Natural'(0));
               end loop;

               --  LC_LOAD_DYLINKER, 또는 동적 라이브러리면 LC_ID_DYLIB
               declare
                  Start : constant Natural := Natural (Buf.Length);
               begin
                  if Dylib then
                     U32 (Natural'(16#D#));
                     U32 (Dylinker_Cmd);
                     U32 (Natural'(24));
                     U32 (Natural'(2));
                     U32 (Natural'(16#1_0000#));
                     U32 (Natural'(16#1_0000#));
                     Text_Bytes (Install);
                  else
                     U32 (Natural'(16#E#));
                     U32 (Dylinker_Cmd);
                     U32 (Natural'(12));
                     Text_Bytes (Dylinker);
                  end if;
                  Pad_To (Start + Dylinker_Cmd);
               end;

               --  LC_BUILD_VERSION: macOS 15.0
               U32 (Natural'(16#32#));
               U32 (Natural'(24));
               U32 (Natural'(1));
               U32 (Natural'(16#000F_0000#));
               U32 (Natural'(16#000F_0000#));
               U32 (Natural'(0));

               if Dylib then
                  --  LC_UUID: dyld가 동적 라이브러리에 요구한다. 코드의
                  --  해시에서 (버전 4 꼴로)
                  declare
                     function Code_Text return String is
                        R : String (1 .. Natural (Code.Length));
                     begin
                        for K in R'Range loop
                           R (K) := Character'Val (Code (K - 1));
                        end loop;
                        return R;
                     end Code_Text;
                     H : constant String :=
                       GNAT.SHA256.Digest (String'(Code_Text));
                     function Hex (K : Natural) return Natural is
                       (Natural'Value ("16#" & H (H'First + 2 * K
                                                  .. H'First + 2 * K + 1)
                                       & "#"));
                  begin
                     U32 (Natural'(16#1B#));
                     U32 (Natural'(24));
                     for K in 0 .. 15 loop
                        U8 ((case K is
                               when 6 => Hex (K) mod 16 + 16#40#,
                               when 8 => Hex (K) mod 64 + 16#80#,
                               when others => Hex (K)));
                     end loop;
                  end;
                  --  LC_DYLD_EXPORTS_TRIE
                  U32 (Unsigned_32'(16#8000_0033#));
                  U32 (Natural'(16));
                  U32 (Trie_Off);
                  U32 (Natural (Trie.Length));
               else
                  --  LC_MAIN
                  U32 (Unsigned_32'(16#8000_0028#));
                  U32 (Natural'(24));
                  U64 (Addr_Of (Entry_Sym));
                  U64 (Natural'(0));
               end if;

               --  LC_LOAD_DYLIB: 순번은 이 순서로 1부터
               for L of Dylibs loop
                  declare
                     Name  : constant String := To_String (L.Install_Name);
                     Start : constant Natural := Natural (Buf.Length);
                  begin
                     U32 (Natural'(16#C#));
                     U32 (Path_Command (24, Name));
                     U32 (Natural'(24));
                     U32 (Natural'(2));
                     U32 (L.Current);
                     U32 (L.Compat);
                     Text_Bytes (Name);
                     Pad_To (Start + Path_Command (24, Name));
                  end;
               end loop;

               --  LC_RPATH
               for R of Rpaths loop
                  declare
                     Start : constant Natural := Natural (Buf.Length);
                  begin
                     U32 (Unsigned_32'(16#8000_001C#));
                     U32 (Path_Command (12, R));
                     U32 (Natural'(12));
                     Text_Bytes (R);
                     Pad_To (Start + Path_Command (12, R));
                  end;
               end loop;

               --  LC_CODE_SIGNATURE
               U32 (Natural'(16#1D#));
               U32 (Natural'(16));
               U32 (Sig_Off);
               U32 (Sig_Size);

               ---------------------------------------------------------
               --  섹션 내용

               Pad_To (Text_Off);
               for B of Code loop
                  Buf.Append (B);
               end loop;
               Pad_To (Stubs_Off);
               for K in 1 .. N_Imp loop
                  declare
                     S : constant Natural := Stubs_Off + 12 * (K - 1);
                     G : constant Natural := Data_Off + 8 * (K - 1);
                  begin
                     U32 (E.Patch_Page (E.Adrp (16), G / 4096 - S / 4096));
                     U32 (E.Load_Store_Unsigned
                            (False, 8, False, 16, 16, G mod 4096));
                     U32 (E.Br (16));
                  end;
               end loop;
               Pad_To (Const_Off);
               for B of Obj.Contents (Const) loop
                  Buf.Append (B);
               end loop;
               Pad_To (Text_Seg);

               --  __DATA_CONST: GOT의 바인드와 __const의 rebase를 한
               --  사슬로 (DYLD_CHAINED_PTR_64, next는 4바이트 단위)
               if Has_Data then
                  declare
                     Seg : array (0 .. Data_Seg - 1) of Unsigned_8 :=
                       [others => 0];
                     procedure Put64 (At_Off : Natural; V : Unsigned_64) is
                     begin
                        for I in 0 .. 7 loop
                           Seg (At_Off + I) :=
                             Unsigned_8 (Shift_Right (V, 8 * I) and 16#FF#);
                        end loop;
                     end Put64;
                  begin
                     for I in 0 .. PD_Len - 1 loop
                        Seg (PD_Off - Data_Off + I) :=
                          Obj.Contents (Ptr_Data) (I);
                     end loop;
                     for I in Fixups.First_Index .. Fixups.Last_Index loop
                        declare
                           F    : constant Fixup := Fixups (I);
                           Next : Natural := 0;
                        begin
                           if I < Fixups.Last_Index
                             and then Fixups (I + 1).Offset / VM_Page
                                      = F.Offset / VM_Page
                           then
                              Next := (Fixups (I + 1).Offset - F.Offset) / 4;
                           end if;
                           if F.Bind then
                              Put64 (F.Offset,
                                     Shift_Left (Unsigned_64'(1), 63)
                                     or Shift_Left (Unsigned_64 (Next), 51)
                                     or Unsigned_64 (F.Value));
                           else
                              Put64 (F.Offset,
                                     Shift_Left (Unsigned_64 (Next), 51)
                                     or (Base + Unsigned_64 (F.Value)));
                           end if;
                        end;
                     end loop;
                     for B of Seg loop
                        Buf.Append (B);
                     end loop;
                  end;
               end if;
               if Has_RW then
                  Pad_To (RW_Off);
                  declare
                     Seg : array (0 .. RW_Len - 1) of Unsigned_8;
                  begin
                     for I in 0 .. RW_Len - 1 loop
                        Seg (I) := Obj.Contents (Sections.Data) (I);
                     end loop;
                     for I in RW_Fixups.First_Index .. RW_Fixups.Last_Index
                     loop
                        declare
                           F    : constant Fixup := RW_Fixups (I);
                           Next : Natural := 0;
                           V    : Unsigned_64;
                        begin
                           if I < RW_Fixups.Last_Index
                             and then RW_Fixups (I + 1).Offset / VM_Page
                                      = F.Offset / VM_Page
                           then
                              Next := (RW_Fixups (I + 1).Offset - F.Offset)
                                / 4;
                           end if;
                           V := (if F.Bind
                                 then Shift_Left (Unsigned_64'(1), 63)
                                      or Shift_Left (Unsigned_64 (Next), 51)
                                      or Unsigned_64 (F.Value)
                                 else Shift_Left (Unsigned_64 (Next), 51)
                                      or (Base + Unsigned_64 (F.Value)));
                           for B in 0 .. 7 loop
                              Seg (F.Offset + B) :=
                                Unsigned_8 (Shift_Right (V, 8 * B) and 16#FF#);
                           end loop;
                        end;
                     end loop;
                     for B of Seg loop
                        Buf.Append (B);
                     end loop;
                  end;
               end if;
               Pad_To (LE_Off);

               ---------------------------------------------------------
               --  __LINKEDIT: chained fixups

               U32 (Natural'(0));                     --  fixups_version
               U32 (Natural'(32));                    --  starts_offset
               U32 (Imports_Off);
               U32 (Symbols_Off);
               U32 (N_Imp);
               U32 (Natural'(1));                     --  DYLD_CHAINED_IMPORT
               U32 (Natural'(0));                     --  압축 없음
               Pad_To (LE_Off + 32);
               U32 (N_Segs);
               for S in 0 .. N_Segs - 1 loop
                  U32 ((if Has_Data and then S = 2 - Z then Seg_Info - 32
                        elsif RW_Fix and then S = RW_Index then RW_Info - 32
                        else 0));
               end loop;
               if Has_Data then
                  Pad_To (LE_Off + Seg_Info);
                  U32 (Seg_Size);
                  U16 (VM_Page);
                  U16 (2);                            --  DYLD_CHAINED_PTR_64
                  U64 (Data_Off);
                  U32 (Natural'(0));
                  U16 (Data_Pages);
                  for P in 0 .. Data_Pages - 1 loop
                     declare
                        Start : Natural := 16#FFFF#;
                     begin
                        for F of Fixups loop
                           if F.Offset / VM_Page = P then
                              Start := F.Offset mod VM_Page;
                              exit;
                           end if;
                        end loop;
                        U16 (Start);
                     end;
                  end loop;
               end if;
               if RW_Fix then
                  Pad_To (LE_Off + RW_Info);
                  U32 (RW_Size);
                  U16 (VM_Page);
                  U16 (2);                            --  DYLD_CHAINED_PTR_64
                  U64 (RW_Off);
                  U32 (Natural'(0));
                  U16 (RW_Pages);
                  for P in 0 .. RW_Pages - 1 loop
                     declare
                        Start : Natural := 16#FFFF#;
                     begin
                        for F of RW_Fixups loop
                           if F.Offset / VM_Page = P then
                              Start := F.Offset mod VM_Page;
                              exit;
                           end if;
                        end loop;
                        U16 (Start);
                     end;
                  end loop;
               end if;
               Pad_To (LE_Off + Imports_Off);
               declare
                  Name_Off : Natural := 0;
               begin
                  for K in 1 .. N_Imp loop
                     --  lib_ordinal | name_offset << 9
                     U32 (Ordinals (K) + Name_Off * 512);
                     Name_Off := Name_Off + Import_Name (K)'Length + 1;
                  end loop;
               end;
               for K in 1 .. N_Imp loop
                  Text_Bytes (Import_Name (K) & ASCII.NUL);
               end loop;
               if Dylib then
                  Pad_To (Trie_Off);
                  for B of Trie loop
                     Buf.Append (B);
                  end loop;
               end if;
               Pad_To (Sym_Off);

               --  nlist_64
               for I of Locals loop
                  Defined_Nlist (I, Ext => False);
               end loop;
               --  REFERENCED_DYNAMICALLY
               Nlist (Header_Name, 16#0F#, 1, 16#10#, Base);
               for I of Externals loop
                  Defined_Nlist (I, Ext => True);
               end loop;
               for K in 1 .. N_Imp loop
                  --  N_EXT, n_desc의 상위 바이트가 라이브러리 순번
                  Nlist (Import_Name (K), 16#01#, 0, 256 * Ordinals (K), 0);
               end loop;

               --  간접 심볼 표: __stubs, 그다음 __got
               for Pass in 1 .. 2 loop
                  for K in 1 .. N_Imp loop
                     U32 (Undefined_Index (K));
                  end loop;
               end loop;

               Text_Bytes (To_String (Strings));
               Pad_To (Sig_Off);

               ---------------------------------------------------------
               --  ad-hoc 코드 서명: SuperBlob 하나에 CodeDirectory 하나

               declare
                  Hashes : Unbounded_String;
               begin
                  for Slot in 0 .. Slots - 1 loop
                     declare
                        First : constant Natural := Slot * Hash_Page;
                        Last  : constant Natural :=
                          Natural'Min (Sig_Off, First + Hash_Page) - 1;
                        Page  : String (1 .. Last - First + 1);
                        Hex   : GNAT.SHA256.Message_Digest;
                     begin
                        for K in Page'Range loop
                           Page (K) := Character'Val (Buf (First + K - 1));
                        end loop;
                        Hex := GNAT.SHA256.Digest (Page);
                        for K in 0 .. 31 loop
                           Append (Hashes, Character'Val
                             (Integer'Value
                                ("16#" & Hex (2 * K + 1 .. 2 * K + 2) & "#")));
                        end loop;
                     end;
                  end loop;

                  BE32_Word (16#FADE_0CC0#);           --  CSMAGIC_EMBEDDED
                  BE32 (20 + CD_Len);
                  BE32 (1);
                  BE32 (0);                            --  CSSLOT_CODEDIRECTORY
                  BE32 (20);

                  BE32_Word (16#FADE_0C02#);           --  CODEDIRECTORY
                  BE32 (CD_Len);
                  BE32 (16#0002_0400#);                --  version
                  BE32 (16#0002_0002#);       --  adhoc | linker-signed
                  BE32 (88 + Identifier'Length + 1);   --  hashOffset
                  BE32 (88);                           --  identOffset
                  BE32 (0);                            --  nSpecialSlots
                  BE32 (Slots);
                  BE32 (Sig_Off);                      --  codeLimit
                  U8 (32);                             --  hashSize
                  U8 (2);                              --  SHA-256
                  U8 (0);                              --  platform
                  U8 (12);                             --  log2 pageSize
                  BE32 (0);                            --  spare2
                  BE32 (0);                            --  scatterOffset
                  BE32 (0);                            --  teamOffset
                  BE32 (0);                            --  spare3
                  BE64 (0);                            --  codeLimit64
                  BE64 (0);                            --  execSegBase
                  BE64 (Text_Seg);                     --  execSegLimit
                  BE64 (1);                    --  CS_EXECSEG_MAIN_BINARY
                  Text_Bytes (Identifier & ASCII.NUL);
                  Text_Bytes (To_String (Hashes));
                  Pad_To (Sig_Off + Sig_Size);
               end;
            end;
         end;
      end;

      declare
         use Ada.Streams.Stream_IO;
         F : File_Type;
      begin
         Create (F, Out_File, Path);
         for B of Buf loop
            Byte'Write (Stream (F), B);
         end loop;
         Close (F);
         GNAT.OS_Lib.Set_Executable (Path);
         return True;
      exception
         when others =>
            Diagnostics.Report
              (Diagnostics.Halt, "cannot write '" & Path & "'");
            return False;
      end;
   end Write;

end MachO.Executable;
