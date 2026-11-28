with Ada.Directories;
with Ada.Environment_Variables;
with Ada.Streams.Stream_IO;
with Ada.Text_IO;
with GNAT.OS_Lib;

package body Host_Asm is

   use Ada.Strings.Unbounded;
   use Interfaces;

   Counter : Natural := 0;

   procedure Assemble
     (Text  : String;
      Words : out Word_Vectors.Vector;
      Ok    : out Boolean;
      Why   : out Unbounded_String)
   is
      Dir  : constant String :=
        (if Ada.Environment_Variables.Exists ("TMPDIR")
         then Ada.Environment_Variables.Value ("TMPDIR") else "/tmp");
      Base : constant String :=
        Ada.Directories.Compose
          (Dir, "kadayif-instruct-" & Integer'Image (GNAT.OS_Lib.Pid_To_Integer
                                          (GNAT.OS_Lib.Current_Process_Id))
                (2 .. Integer'Image (GNAT.OS_Lib.Pid_To_Integer
                                       (GNAT.OS_Lib.Current_Process_Id))'Last)
                & "-" & Natural'Image (Counter) (2 .. Natural'Image
                                                       (Counter)'Last));
      Src  : constant String := Base & ".s";
      Obj  : constant String := Base & ".o";
      F    : Ada.Text_IO.File_Type;
      Args : GNAT.OS_Lib.Argument_List :=
        [new String'("-arch"), new String'("arm64"), new String'(Src),
         new String'("-o"), new String'(Obj)];
      Done : Boolean;
      Code : Integer;
   begin
      Counter := Counter + 1;
      Words.Clear;
      Ok := False;
      Why := Null_Unbounded_String;
      Ada.Text_IO.Create (F, Ada.Text_IO.Out_File, Src);
      Ada.Text_IO.Put_Line (F, ".text");
      Ada.Text_IO.Put_Line (F, Text);
      Ada.Text_IO.Close (F);
      declare
         Assembler : constant GNAT.OS_Lib.String_Access :=
           GNAT.OS_Lib.Locate_Exec_On_Path ("as");
         Log : constant String := Base & ".log";
      begin
         if GNAT.OS_Lib."=" (Assembler, null) then
            Why := To_Unbounded_String ("no assembler of the translation"
                                        & " machine is found");
            return;
         end if;
         GNAT.OS_Lib.Spawn (Assembler.all, Args, Log, Done, Code,
                            Err_To_Out => True);
         for A of Args loop
            GNAT.OS_Lib.Free (A);
         end loop;
         if not Done or else Code /= 0 then
            declare
               L : Ada.Text_IO.File_Type;
            begin
               Ada.Text_IO.Open (L, Ada.Text_IO.In_File, Log);
               while not Ada.Text_IO.End_Of_File (L) loop
                  declare
                     Line : constant String := Ada.Text_IO.Get_Line (L);
                     K : constant Natural :=
                       Ada.Strings.Unbounded.Index
                         (To_Unbounded_String (Line), "error: ");
                  begin
                     if Length (Why) = 0 and then K > 0 then
                        Why := To_Unbounded_String
                          (Line (K + 7 .. Line'Last));
                     end if;
                  end;
               end loop;
               Ada.Text_IO.Close (L);
            exception
               when others => null;
            end;
            if Length (Why) = 0 then
               Why := To_Unbounded_String ("the instruction text does not"
                                           & " assemble");
            end if;
            return;
         end if;
         if Ada.Directories.Exists (Log) then
            Ada.Directories.Delete_File (Log);
         end if;
      end;
      Ada.Directories.Delete_File (Src);
      --  Mach-O 64: __TEXT,__text 구역의 바이트
      declare
         use Ada.Streams;
         Size  : constant Stream_Element_Offset :=
           Stream_Element_Offset (Ada.Directories.Size (Obj));
         Bytes : Stream_Element_Array (0 .. Size - 1);
         Last  : Stream_Element_Offset;
         S     : Stream_IO.File_Type;
         function U32 (At_B : Stream_Element_Offset) return Unsigned_32 is
           (Unsigned_32 (Bytes (At_B))
            or Shift_Left (Unsigned_32 (Bytes (At_B + 1)), 8)
            or Shift_Left (Unsigned_32 (Bytes (At_B + 2)), 16)
            or Shift_Left (Unsigned_32 (Bytes (At_B + 3)), 24));
         function Name_Is (At_B : Stream_Element_Offset; N : String)
                           return Boolean is
         begin
            for I in N'Range loop
               if Character'Val (Bytes (At_B + Stream_Element_Offset
                                          (I - N'First))) /= N (I)
               then
                  return False;
               end if;
            end loop;
            return Bytes (At_B + N'Length) = 0;
         end Name_Is;
         Cmds : Natural;
         P    : Stream_Element_Offset := 32;
      begin
         Stream_IO.Open (S, Stream_IO.In_File, Obj);
         Stream_IO.Read (S, Bytes, Last);
         Stream_IO.Close (S);
         Ada.Directories.Delete_File (Obj);
         Cmds := Natural (U32 (16));
         for C in 1 .. Cmds loop
            declare
               Cmd  : constant Unsigned_32 := U32 (P);
               Len  : constant Unsigned_32 := U32 (P + 4);
            begin
               if Cmd = 16#19# then   --  LC_SEGMENT_64
                  declare
                     NS : constant Natural := Natural (U32 (P + 64));
                     Q  : Stream_Element_Offset := P + 72;
                  begin
                     for K in 1 .. NS loop
                        if Name_Is (Q, "__text") then
                           declare
                              Sz  : constant Natural := Natural (U32 (Q + 40));
                              Off : constant Natural := Natural (U32 (Q + 48));
                              NR  : constant Natural := Natural (U32 (Q + 60));
                           begin
                              if NR > 0 then
                                 Why := To_Unbounded_String
                                   ("instruction text that refers to"
                                    & " symbols");
                                 return;
                              end if;
                              for W in 0 .. Sz / 4 - 1 loop
                                 Words.Append
                                   (U32 (Stream_Element_Offset (Off + 4 * W)));
                              end loop;
                              Ok := True;
                              return;
                           end;
                        end if;
                        Q := Q + 80;
                     end loop;
                  end;
               end if;
               P := P + Stream_Element_Offset (Len);
            end;
         end loop;
         Ok := True;   --  빈 텍스트
      end;
   end Assemble;

   procedure Assemble_Object
     (Text : String;
      Obj  : String;
      Ok   : out Boolean;
      Why  : out Unbounded_String)
   is
      Src  : constant String := Obj & ".s";
      Log  : constant String := Obj & ".log";
      F    : Ada.Text_IO.File_Type;
      Args : GNAT.OS_Lib.Argument_List :=
        [new String'("-arch"), new String'("arm64"), new String'(Src),
         new String'("-o"), new String'(Obj)];
      Done : Boolean;
      Code : Integer;
      Assembler : constant GNAT.OS_Lib.String_Access :=
        GNAT.OS_Lib.Locate_Exec_On_Path ("as");
   begin
      Ok := False;
      Why := Null_Unbounded_String;
      if GNAT.OS_Lib."=" (Assembler, null) then
         Why := To_Unbounded_String ("no assembler of the translation machine"
                                     & " is found");
         return;
      end if;
      Ada.Text_IO.Create (F, Ada.Text_IO.Out_File, Src);
      Ada.Text_IO.Put_Line (F, ".text");
      Ada.Text_IO.Put_Line (F, Text);
      Ada.Text_IO.Close (F);
      GNAT.OS_Lib.Spawn (Assembler.all, Args, Log, Done, Code,
                         Err_To_Out => True);
      for A of Args loop
         GNAT.OS_Lib.Free (A);
      end loop;
      if not Done or else Code /= 0 then
         declare
            L : Ada.Text_IO.File_Type;
         begin
            Ada.Text_IO.Open (L, Ada.Text_IO.In_File, Log);
            while not Ada.Text_IO.End_Of_File (L) loop
               declare
                  Line : constant String := Ada.Text_IO.Get_Line (L);
                  K    : constant Natural :=
                    Index (To_Unbounded_String (Line), "error: ");
               begin
                  if Length (Why) = 0 and then K > 0 then
                     Why := To_Unbounded_String (Line (K + 7 .. Line'Last));
                  end if;
               end;
            end loop;
            Ada.Text_IO.Close (L);
         exception
            when others => null;
         end;
         if Length (Why) = 0 then
            Why := To_Unbounded_String ("the instruction text does not"
                                        & " assemble");
         end if;
      else
         Ok := True;
      end if;
      if Ada.Directories.Exists (Log) then
         Ada.Directories.Delete_File (Log);
      end if;
      if Ada.Directories.Exists (Src) then
         Ada.Directories.Delete_File (Src);
      end if;
   end Assemble_Object;

end Host_Asm;
