with Ada.Streams.Stream_IO;
with Ada.Strings.Fixed;
with Diagnostics;
with Ada.Strings.Unbounded;
with Interfaces;

package body MachO is

   function Trim_Image (N : Natural) return String is
     (Ada.Strings.Fixed.Trim (N'Image, Ada.Strings.Left));

   procedure Diagnostics_Duplicate (Name : String) is
   begin
      Diagnostics.Report
        (Diagnostics.Error, "duplicate definitions of the external symbol '"
         & Name & "'");
   end Diagnostics_Duplicate;

   use Ada.Strings.Unbounded;
   use Interfaces;
   use Sections;

   --  <mach-o/loader.h>, <mach-o/nlist.h>, <mach-o/arm64/reloc.h>
   MH_MAGIC_64       : constant := 16#FEED_FACF#;
   CPU_TYPE_ARM64    : constant := 16#0100_000C#;
   MH_OBJECT         : constant := 1;
   LC_SEGMENT_64     : constant := 16#19#;
   LC_SYMTAB         : constant := 16#2#;
   LC_DYSYMTAB       : constant := 16#B#;
   LC_BUILD_VERSION  : constant := 16#32#;
   PLATFORM_MACOS    : constant := 1;
   MACOS_15          : constant := 16#000F_0000#;
   S_ATTR_CODE       : constant := 16#8000_0400#;
   N_EXT             : constant := 16#01#;
   N_SECT            : constant := 16#0E#;

   Header_Size  : constant := 32;
   Segment_Size : constant := 72;
   Section_Size : constant := 80;
   Build_Size   : constant := 24;
   Symtab_Size  : constant := 24;
   Dysymtab_Size : constant := 80;

   function Reloc_Type (K : Reloc_Kind) return Unsigned_32 is
     (case K is
        when Branch26   => 2,
        when Page21     => 3,
        when Page_Off12 => 4,
        when Abs64      => 0,    --  ARM64_RELOC_UNSIGNED
        when Got_Page21 => 5,    --  ARM64_RELOC_GOT_LOAD_PAGE21
        when Got_Load12 => 6);   --  ARM64_RELOC_GOT_LOAD_PAGEOFF12

   function Align (N, A : Natural) return Natural is ((N + A - 1) / A * A);

   --  섹션 차례 (n_sect - 1): __TEXT,__text, __TEXT,__const, __DATA,__data,
   --  __DATA,__const (포인터를 담는 읽기 전용 자료)
   Sect_Name : constant array (Section_Kind) of String (1 .. 7) :=
     [Text => "__text ", Const => "__const", Data => "__data ",
      Ptr_Data => "__const"];
   Seg_Name  : constant array (Section_Kind) of String (1 .. 6) :=
     [Text | Const => "__TEXT", Data | Ptr_Data => "__DATA"];

   function Trim (S : String) return String is
     (if S (S'Last) = ' ' then S (S'First .. S'Last - 1) else S);

   function Write_Object (Obj : Sections.Object; Path : String)
                          return Boolean
   is
      Out_Bytes : Byte_Vectors.Vector;

      procedure U8 (V : Natural) is
      begin
         Out_Bytes.Append (Byte (V));
      end U8;

      procedure U32 (V : Unsigned_32) is
      begin
         for K in 0 .. 3 loop
            Out_Bytes.Append (Byte (Shift_Right (V, 8 * K) and 16#FF#));
         end loop;
      end U32;

      procedure U32 (V : Natural) is
      begin
         U32 (Unsigned_32 (V));
      end U32;

      procedure U64 (V : Natural) is
      begin
         U32 (V);
         U32 (Natural'(0));
      end U64;

      procedure Name16 (S : String) is
      begin
         for K in 1 .. 16 loop
            U8 (if K <= S'Length then Character'Pos (S (S'First + K - 1))
                else 0);
         end loop;
      end Name16;

      procedure Pad_To (N : Natural) is
      begin
         while Natural (Out_Bytes.Length) < N loop
            U8 (0);
         end loop;
      end Pad_To;

      Sect_Count : constant := 4;

      --  섹션 주소: 차례대로 16셀 정렬
      Addr : array (Section_Kind) of Natural;
      Relocs_Of : array (Section_Kind) of Natural := [others => 0];

      type Group is (Local, External, Undefined);
      function Group_Of (S : Sections.Symbol) return Group is
        (if not S.Defined then Undefined
         elsif S.Global then External else Local);

      Order : array (1 .. Natural (Obj.Symbols.Length)) of Positive;
      Index : array (1 .. Natural (Obj.Symbols.Length)) of Natural;
      Count : array (Group) of Natural := [others => 0];
      Next  : Natural := 0;

      Strings : Unbounded_String := To_Unbounded_String ([1 => ASCII.NUL]);
      Load_Cmds : constant Natural :=
        Segment_Size + Sect_Count * Section_Size + Build_Size + Symtab_Size
        + Dysymtab_Size;
      Data_Off  : constant Natural := Align (Header_Size + Load_Cmds, 16);
      Total_VM  : Natural := 0;
   begin
      for K in Section_Kind loop
         Addr (K) := Align (Total_VM, 16);
         Total_VM := Addr (K) + Size (Obj, K);
      end loop;
      for R of Obj.Relocs loop
         Relocs_Of (R.Section) := Relocs_Of (R.Section) + 1;
      end loop;
      for G in Group loop
         for I in Obj.Symbols.First_Index .. Obj.Symbols.Last_Index loop
            if Group_Of (Obj.Symbols (I)) = G then
               Next := Next + 1;
               Order (Next) := I;
               Index (I) := Next - 1;
               Count (G) := Count (G) + 1;
            end if;
         end loop;
      end loop;

      declare
         Reloc_Off : constant Natural := Align (Data_Off + Total_VM, 8);
         Sym_Off   : constant Natural := Reloc_Off + 8 * Natural
           (Obj.Relocs.Length);
         Str_Off   : constant Natural := Sym_Off + 16 * Order'Length;
         Str_Index : array (Order'Range) of Natural;
         R_Start   : array (Section_Kind) of Natural;
         Acc       : Natural := Reloc_Off;
      begin
         for K in Section_Kind loop
            R_Start (K) := Acc;
            Acc := Acc + 8 * Relocs_Of (K);
         end loop;
         for K in Order'Range loop
            Str_Index (K) := Length (Strings);
            Append (Strings, To_String (Obj.Symbols (Order (K)).Name)
                    & ASCII.NUL);
         end loop;
         while Length (Strings) mod 8 /= 0 loop
            Append (Strings, ASCII.NUL);
         end loop;

         --  mach_header_64
         U32 (Unsigned_32'(MH_MAGIC_64));
         U32 (Unsigned_32'(CPU_TYPE_ARM64));
         U32 (Natural'(0));
         U32 (Natural'(MH_OBJECT));
         U32 (Natural'(4));  --  로드 명령 수
         U32 (Load_Cmds);
         U32 (Natural'(16#2000#));   --  MH_SUBSECTIONS_VIA_SYMBOLS 없음
         U32 (Natural'(0));

         --  LC_SEGMENT_64: 이름 없는 세그먼트 하나에 섹션 넷
         U32 (Natural'(LC_SEGMENT_64));
         U32 (Natural'(Segment_Size + Sect_Count * Section_Size));
         Name16 ("");
         U64 (0);
         U64 (Total_VM);
         U64 (Data_Off);
         U64 (Total_VM);
         U32 (Natural'(7));
         U32 (Natural'(7));
         U32 (Natural'(Sect_Count));
         U32 (Natural'(0));
         for K in Section_Kind loop
            Name16 (Trim (Sect_Name (K)));
            Name16 (Seg_Name (K));
            U64 (Addr (K));
            U64 (Size (Obj, K));
            U32 ((if Size (Obj, K) > 0 then Data_Off + Addr (K) else 0));
            U32 (Natural'(if K = Text then 2 else 4));   --  2^align
            U32 ((if Relocs_Of (K) > 0 then R_Start (K) else 0));
            U32 (Relocs_Of (K));
            U32 (Unsigned_32'(if K = Text then S_ATTR_CODE else 0));
            U32 (Natural'(0));
            U32 (Natural'(0));
            U32 (Natural'(0));
         end loop;

         --  LC_BUILD_VERSION
         U32 (Natural'(LC_BUILD_VERSION));
         U32 (Natural'(Build_Size));
         U32 (Natural'(PLATFORM_MACOS));
         U32 (Natural'(MACOS_15));
         U32 (Natural'(MACOS_15));
         U32 (Natural'(0));

         --  LC_SYMTAB
         U32 (Natural'(LC_SYMTAB));
         U32 (Natural'(Symtab_Size));
         U32 (Sym_Off);
         U32 (Natural'(Order'Length));
         U32 (Str_Off);
         U32 (Length (Strings));

         --  LC_DYSYMTAB
         U32 (Natural'(LC_DYSYMTAB));
         U32 (Natural'(Dysymtab_Size));
         U32 (Natural'(0));
         U32 (Count (Local));
         U32 (Count (Local));
         U32 (Count (External));
         U32 (Count (Local) + Count (External));
         U32 (Count (Undefined));
         for K in 1 .. 12 loop
            U32 (Natural'(0));
         end loop;

         --  섹션 내용
         for K in Section_Kind loop
            Pad_To (Data_Off + Addr (K));
            for B of Obj.Contents (K) loop
               Out_Bytes.Append (B);
            end loop;
         end loop;

         --  재배치: r_address, symbolnum:24 pcrel:1 length:2 extern:1 type:4
         Pad_To (Reloc_Off);
         for K in Section_Kind loop
            for R of Obj.Relocs loop
               if R.Section = K then
                  U32 (R.Offset);
                  U32 (Unsigned_32 (Index (R.Target))
                       or (if R.Kind in Branch26 | Page21 | Got_Page21
                           then Shift_Left (1, 24) else 0)
                       or Shift_Left ((if R.Kind = Abs64 then 3 else 2), 25)
                       or Shift_Left (1, 27)
                       or Shift_Left (Reloc_Type (R.Kind), 28));
               end if;
            end loop;
         end loop;

         --  nlist_64
         for K in Order'Range loop
            declare
               S : constant Sections.Symbol := Obj.Symbols (Order (K));
            begin
               U32 (Str_Index (K));
               if S.Defined then
                  U8 (N_SECT + (if S.Global then N_EXT else 0));
                  U8 (Section_Kind'Pos (S.Section) + 1);
                  U8 (0);
                  U8 (0);
                  U64 (Addr (S.Section) + S.Offset);
               else
                  U8 (N_EXT);
                  U8 (0);
                  U8 (0);
                  U8 (0);
                  U64 (0);
               end if;
            end;
         end loop;

         for C of To_String (Strings) loop
            U8 (Character'Pos (C));
         end loop;
      end;

      declare
         use Ada.Streams.Stream_IO;
         F : File_Type;
      begin
         Create (F, Out_File, Path);
         for B of Out_Bytes loop
            Byte'Write (Stream (F), B);
         end loop;
         Close (F);
         return True;
      exception
         when others =>
            return False;
      end;
   end Write_Object;

   function Parse_Object (Bytes : Byte_Vectors.Vector;
                          Obj   : out Sections.Object) return Boolean;

   function Read_File (Path : String; Bytes : out Byte_Vectors.Vector)
                       return Boolean is
      use Ada.Streams.Stream_IO;
      F : File_Type;
      B : Byte;
   begin
      Bytes.Clear;
      Open (F, In_File, Path);
      while not End_Of_File (F) loop
         Byte'Read (Stream (F), B);
         Bytes.Append (B);
      end loop;
      Close (F);
      return True;
   exception
      when others =>
         return False;
   end Read_File;

   function Read_Object (Path : String; Obj : out Sections.Object)
                         return Boolean
   is
      Bytes : Byte_Vectors.Vector;
   begin
      Obj := (others => <>);
      return Read_File (Path, Bytes) and then Parse_Object (Bytes, Obj);
   end Read_Object;

   function Read_Archive (Path : String; Objs : out Object_Vectors.Vector)
                          return Boolean
   is
      Bytes : Byte_Vectors.Vector;
      P     : Natural := 8;
      function Field (Off, Len : Natural) return String is
         R : String (1 .. Len);
      begin
         for I in 0 .. Len - 1 loop
            R (I + 1) := Character'Val (Bytes (Off + I));
         end loop;
         return R;
      end Field;
   begin
      Objs.Clear;
      if not Read_File (Path, Bytes) or else Natural (Bytes.Length) < 8
        or else Field (0, 8) /= "!<arch>" & ASCII.LF
      then
         return False;
      end if;
      while P + 60 <= Natural (Bytes.Length) loop
         declare
            Name : constant String := Field (P, 16);
            Size : constant Natural :=
              Natural'Value (Ada.Strings.Fixed.Trim (Field (P + 48, 10),
                                                     Ada.Strings.Both));
            Data : Natural := P + 60;
            Len  : Natural := Size;
            Nm   : Unbounded_String :=
              To_Unbounded_String (Ada.Strings.Fixed.Trim (Name,
                                                           Ada.Strings.Both));
         begin
            if Name (1 .. 3) = "#1/" then
               --  BSD: 이름은 자료 앞에
               declare
                  NL : constant Natural :=
                    Natural'Value (Ada.Strings.Fixed.Trim
                                     (Name (4 .. 16), Ada.Strings.Both));
               begin
                  Nm := To_Unbounded_String (Field (Data, NL));
                  Data := Data + NL;
                  Len := Size - NL;
               end;
            end if;
            if Index (Nm, "__.SYMDEF") = 0 then
               declare
                  M : Byte_Vectors.Vector;
                  O : Sections.Object;
               begin
                  for I in 0 .. Len - 1 loop
                     M.Append (Bytes (Data + I));
                  end loop;
                  if not Parse_Object (M, O) then
                     return False;
                  end if;
                  Objs.Append (O);
               end;
            end if;
            P := P + 60 + Size + (Size mod 2);
         end;
      end loop;
      return True;
   exception
      when others =>
         return False;
   end Read_Archive;

   function Parse_Object (Bytes : Byte_Vectors.Vector;
                          Obj   : out Sections.Object) return Boolean
   is

      function B (At_Off : Natural) return Unsigned_32 is
        (Unsigned_32 (Byte'(Bytes.Element (At_Off))));
      function U32 (At_Off : Natural) return Unsigned_32 is
        (B (At_Off) or Shift_Left (B (At_Off + 1), 8)
         or Shift_Left (B (At_Off + 2), 16)
         or Shift_Left (B (At_Off + 3), 24));
      function N32 (At_Off : Natural) return Natural is
        (Natural (U32 (At_Off)));

      function Str16 (At_Off : Natural) return String is
         R : Unbounded_String;
      begin
         for K in 0 .. 15 loop
            exit when Bytes (At_Off + K) = 0;
            Append (R, Character'Val (Bytes (At_Off + K)));
         end loop;
         return To_String (R);
      end Str16;

      Kind_Of : array (1 .. 255) of Section_Kind := [others => Text];
      Addr_Of : array (1 .. 255) of Natural := [others => 0];
      N_Sects : Natural := 0;
      package Nat_Vectors is new Ada.Containers.Vectors (Natural, Positive);
      Sym_Map : Nat_Vectors.Vector;   --  nlist 색인 → 심볼
      type Rel_Sec is record
         Kind : Section_Kind;
         Off, N : Natural;
         Base : Natural := 0;   --  이 섹션이 놓인 곳 (같은 종류를 이었다)
      end record;
      Rels : array (1 .. 255) of Rel_Sec;
   begin
      Obj := (others => <>);
      if Natural (Bytes.Length) < Header_Size
        or else U32 (0) /= MH_MAGIC_64 or else U32 (4) /= CPU_TYPE_ARM64
        or else N32 (12) /= MH_OBJECT
      then
         return False;
      end if;
      declare
         Cmds : constant Natural := N32 (16);
         P    : Natural := Header_Size;
      begin
         for C in 1 .. Cmds loop
            declare
               Cmd : constant Natural := N32 (P);
               Len : constant Natural := N32 (P + 4);
            begin
               if Cmd = LC_SEGMENT_64 then
                  for S in 0 .. N32 (P + 64) - 1 loop
                     declare
                        Q     : constant Natural := P + Segment_Size
                          + S * Section_Size;
                        Sect  : constant String := Str16 (Q);
                        Seg   : constant String := Str16 (Q + 16);
                        Addr  : constant Natural := N32 (Q + 32);
                        Sz    : constant Natural := N32 (Q + 40);
                        Off   : constant Natural := N32 (Q + 48);
                        K     : Section_Kind;
                        Zero  : constant Boolean :=
                          (U32 (Q + 64) and 16#FF#) = 1;   --  S_ZEROFILL
                        Base  : Natural;
                     begin
                        if Sect = "__text" then
                           K := Text;
                        elsif Seg = "__TEXT"
                          and then (Sect = "__const" or else Sect = "__cstring"
                                    or else Sect = "__literal4"
                                    or else Sect = "__literal8"
                                    or else Sect = "__literal16")
                        then
                           K := Const;
                        elsif Sect = "__data" or else Sect = "__bss"
                          or else Sect = "__common"
                        then
                           K := Data;
                        elsif Sect = "__const" then
                           K := Ptr_Data;
                        else
                           return False;
                        end if;
                        N_Sects := N_Sects + 1;
                        Kind_Of (N_Sects) := K;
                        --  같은 섹션 종류가 둘이면 이어 붙인다
                        while Natural (Obj.Contents (K).Length) mod 16 /= 0
                        loop
                           Obj.Contents (K).Append (0);
                        end loop;
                        Base := Natural (Obj.Contents (K).Length);
                        Addr_Of (N_Sects) := Addr - Base;
                        for I in 0 .. Sz - 1 loop
                           Obj.Contents (K).Append
                             (if Zero then 0 else Bytes (Off + I));
                        end loop;
                        Rels (N_Sects) := (K, N32 (Q + 56), N32 (Q + 60),
                                           Base);
                     end;
                  end loop;
               elsif Cmd = LC_SYMTAB then
                  declare
                     Sym_Off : constant Natural := N32 (P + 8);
                     N_Syms  : constant Natural := N32 (P + 12);
                     Str_Off : constant Natural := N32 (P + 16);
                  begin
                     for I in 0 .. N_Syms - 1 loop
                        declare
                           E    : constant Natural := Sym_Off + 16 * I;
                           SI   : Natural := Str_Off + N32 (E);
                           Name : Unbounded_String;
                           Ty   : constant Byte := Bytes (E + 4);
                           Sec  : constant Natural :=
                             Natural (Byte'(Bytes.Element (E + 5)));
                           V    : constant Natural := N32 (E + 8);
                           Sym  : Sections.Symbol;
                        begin
                           while Bytes (SI) /= 0 loop
                              Append (Name, Character'Val (Bytes (SI)));
                              SI := SI + 1;
                           end loop;
                           Sym.Name := Name;
                           Sym.Global := (Ty and N_EXT) /= 0;
                           if (Ty and 16#0E#) = N_SECT and then Sec > 0 then
                              Sym.Defined := True;
                              Sym.Section := Kind_Of (Sec);
                              Sym.Offset := V - Addr_Of (Sec);
                           end if;
                           Obj.Symbols.Append (Sym);
                           Sym_Map.Append (Obj.Symbols.Last_Index);
                        end;
                     end loop;
                  end;
               end if;
               P := P + Len;
            end;
         end loop;
      end;
      for S in 1 .. N_Sects loop
         for I in 0 .. Rels (S).N - 1 loop
            declare
               E  : constant Natural := Rels (S).Off + 8 * I;
               W  : constant Unsigned_32 := U32 (E + 4);
               Ty : constant Unsigned_32 := Shift_Right (W, 28);
               K  : Reloc_Kind;
            begin
               if (Shift_Right (W, 27) and 1) = 0 then
                  return False;   --  섹션 기준 재배치는 받지 않는다
               end if;
               case Ty is
                  when 2 => K := Branch26;
                  when 3 => K := Page21;
                  when 4 => K := Page_Off12;
                  when 0 => K := Abs64;
                  when 5 => K := Got_Page21;
                  when 6 => K := Got_Load12;
                  when others => return False;
               end case;
               Obj.Relocs.Append
                 (Relocation'(Section => Rels (S).Kind,
                              Offset => Rels (S).Base + N32 (E),
                              Kind => K,
                              Target => Sym_Map
                                (Natural (W and 16#FF_FFFF#))));
            end;
         end loop;
      end loop;
      return True;
   exception
      when others =>
         return False;
   end Parse_Object;

   procedure Merge (Into : in out Sections.Object; From : Sections.Object;
                    Unit : Positive; Ok : out Boolean)
   is
      Base : array (Section_Kind) of Natural;
      Map  : array (From.Symbols.First_Index .. From.Symbols.Last_Index)
        of Positive;
   begin
      Ok := True;
      for K in Section_Kind loop
         while Size (Into, K) mod 16 /= 0 loop
            Append (Into, K, 0);
         end loop;
         Base (K) := Size (Into, K);
         for B of From.Contents (K) loop
            Into.Contents (K).Append (B);
         end loop;
      end loop;
      for I in From.Symbols.First_Index .. From.Symbols.Last_Index loop
         declare
            S : Sections.Symbol := From.Symbols (I);
         begin
            if S.Defined and then not S.Global then
               --  지역 심볼은 단위마다 따로 (이름이 겹칠 수 있다)
               S.Name := S.Name & "$u" & Trim_Image (Unit);
               S.Offset := S.Offset + Base (S.Section);
               Into.Symbols.Append (S);
               Map (I) := Into.Symbols.Last_Index;
            else
               declare
                  J : constant Positive := Lookup (Into, To_String (S.Name));
               begin
                  if S.Defined then
                     if Into.Symbols (J).Defined then
                        Diagnostics_Duplicate (To_String (S.Name));
                        Ok := False;
                     else
                        Into.Symbols.Replace_Element
                          (J, (S.Name, True, S.Section,
                               S.Offset + Base (S.Section), True));
                     end if;
                  end if;
                  Map (I) := J;
               end;
            end if;
         end;
      end loop;
      for R of From.Relocs loop
         Into.Relocs.Append
           (Relocation'(Section => R.Section,
                        Offset  => R.Offset + Base (R.Section),
                        Kind    => R.Kind, Target => Map (R.Target)));
      end loop;
   end Merge;

end MachO;
