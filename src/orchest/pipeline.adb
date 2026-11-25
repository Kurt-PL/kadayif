with AArch64;
with AST;
with Ada.Directories;
with Ada.Environment_Variables;
with Ada.Streams.Stream_IO;
with Ada.Strings.Fixed;
with Ada.Strings.Unbounded;
with Ada.Text_IO;
with Evaluator;
with GNAT.OS_Lib;
with Interfaces;
with KSA;
with Libraries;
with Apple_Arm64;
with Check;
with Diagnostics;
with Emit;
with MachO;
with Parser;
with Sections;
with Source_Map;
with Strip;
with Targets;

package body Pipeline is

   use type Source_Map.Source_Id;

   function Write_File (Path, Contents : String) return Boolean is
      use Ada.Text_IO;
      F : File_Type;
   begin
      Create (F, Out_File, Path);
      Put (F, Contents);
      Close (F);
      return True;
   exception
      when others =>
         Diagnostics.Report (Diagnostics.Halt, "cannot write '" & Path & "'");
         return False;
   end Write_File;

   function Link
     (Obj : Sections.Object; Output : String; Opts : Linker.Options)
      return Boolean
   is
   begin
      --  디버깅용: KURT_KEEP_OBJECT가 가리키는 경로에 오브젝트를 남긴다
      if Ada.Environment_Variables.Exists ("KURT_KEEP_OBJECT")
        and then not MachO.Write_Object
          (Obj, Ada.Environment_Variables.Value ("KURT_KEEP_OBJECT"))
      then
         Diagnostics.Report (Diagnostics.Warning,
                             "cannot write KURT_KEEP_OBJECT");
      end if;
      return Linker.Link (Obj, Output, Targets.AArch64_Apple, Opts);
   end Link;

   --  번역 시점 평가 (§6.11): 상수로 접히지 않는 뿌리를 평가하는 도우미를
   --  만들어 이 번역 기계에서 실행하고, 그것이 쓴 셀을 뿌리마다 나눈다
   function Evaluate_Roots (Unit : AST.Node_Id) return Boolean is
      use Ada.Strings.Unbounded;
      Order : constant AST.Id_Vectors.Vector := Check.Roots;
      Dir   : constant String :=
        (if Ada.Environment_Variables.Exists ("TMPDIR")
         then Ada.Environment_Variables.Value ("TMPDIR") else "/tmp");
      Stem  : constant String :=
        Dir & "/kadayif-xlat-"
        & Ada.Strings.Fixed.Trim
            (Integer'Image (GNAT.OS_Lib.Pid_To_Integer
                              (GNAT.OS_Lib.Current_Process_Id)),
             Ada.Strings.Left);
      Exe   : constant String := Stem;
      Out_P : constant String := Stem & ".out";
      M     : AArch64.Machine := AArch64.Create (Targets.Format_MachO);
      ABI   : Apple_Arm64.Convention;
      Obj   : Sections.Object;
      OK    : Boolean;
      Opts  : Linker.Options;
      Lib   : Libraries.Library;
      Code  : Integer;
      Ran   : Boolean;
      No_Args : GNAT.OS_Lib.Argument_List (1 .. 0);

      procedure Clean is
      begin
         if Ada.Directories.Exists (Exe) then
            Ada.Directories.Delete_File (Exe);
         end if;
         if Ada.Directories.Exists (Out_P) then
            Ada.Directories.Delete_File (Out_P);
         end if;
      end Clean;
   begin
      if Diagnostics.Failures > 0 then
         return False;
      end if;
      Emit.Generate (Unit, M, ABI, Obj, OK, Helper => True);
      if not OK or else Diagnostics.Failures > 0 then
         return False;
      end if;
      M.Write_Code (Obj);
      if not Libraries.Find ("System", Libraries.String_Vectors.Empty_Vector,
                             Libraries.Dynamic, Lib)
      then
         return False;
      end if;
      Opts.Libraries.Append (Lib);
      Opts.Entry_Point := To_Unbounded_String (Emit.Helper_Entry);
      if not Linker.Link (Obj, Exe, Targets.AArch64_Apple, Opts) then
         return False;
      end if;
      GNAT.OS_Lib.Spawn (Exe, No_Args, Out_P, Ran, Code, Err_To_Out => False);
      if not Ran then
         Diagnostics.Report
           (Diagnostics.Error, "unimplemented: translation-time evaluation"
            & " that this host cannot run (§6.11)");
         Clean;
         return False;
      elsif Code = Emit.Forbidden_Exit then
         Diagnostics.Report
           (Diagnostics.Error, "a translation-time evaluation shall not"
            & " invoke a subroutine declared in an #extern namespace"
            & " without (xlat) (§10.5)");
         Clean;
         return False;
      elsif Code = Emit.Trap_Exit then
         Diagnostics.Report
           (Diagnostics.Error, "a translation-time evaluation invoked trap"
            & " (§7.10.2)");
         Clean;
         return False;
      elsif Code /= 0 then
         Diagnostics.Report
           (Diagnostics.Error, "a translation-time evaluation failed (exit"
            & " status" & Code'Image & ")");
         Clean;
         return False;
      end if;
      declare
         use Ada.Streams.Stream_IO;
         F    : File_Type;
         S    : Stream_Access;
      begin
         Open (F, In_File, Out_P);
         S := Stream (F);
         for N of Order loop
            declare
               Cells : Evaluator.Byte_Vectors.Vector;
               B     : Interfaces.Unsigned_8;
            begin
               for I in 1 .. KSA.Size (Check.Root_Type (N)) loop
                  Interfaces.Unsigned_8'Read (S, B);
                  Cells.Append (B);
               end loop;
               Check.Set_Value (N, Cells);
            end;
         end loop;
         Close (F);
      exception
         when others =>
            Diagnostics.Report
              (Diagnostics.Error, "a translation-time evaluation produced"
               & " no value");
            Clean;
            return False;
      end;
      Clean;
      return True;
   end Evaluate_Roots;

   function Translate
     (Input  : String;
      Output : String;
      Stop   : Stop_After;
      Link   : Linker.Options) return Boolean
   is
      Id   : constant Source_Map.Source_Id := Source_Map.Load (Input);
      Unit : AST.Node_Id;
   begin
      if Id = Source_Map.No_Source then
         Diagnostics.Report (Diagnostics.Halt, "cannot read '" & Input & "'");
         return False;
      end if;

      --  1단계: 소스 처리. 2단계(#add 수집)는 #add를 아직 받지 않으므로
      --  할 일이 없다.
      Unit := Parser.Parse (Strip.Run (Id));

      --  3, 4단계
      if Diagnostics.Failures = 0 then
         Check.Collect (Unit);
         Check.Analyse (Unit);
         if Diagnostics.Failures = 0 and then not Check.Roots.Is_Empty
           and then not Evaluate_Roots (Unit)
         then
            return False;
         end if;
      end if;
      if Diagnostics.Failures > 0 then
         return False;
      elsif Stop = Analysis then
         return True;
      end if;

      --  5단계
      declare
         M   : AArch64.Machine := AArch64.Create (Targets.Format_MachO);
         ABI : Apple_Arm64.Convention;
         Obj : Sections.Object;
         OK  : Boolean;
      begin
         Emit.Generate (Unit, M, ABI, Obj, OK);
         if not OK or else Diagnostics.Failures > 0 then
            return False;
         elsif Stop = Instructions then
            return Write_File (Output, Emit.Text (M, Obj));
         end if;
         M.Write_Code (Obj);
         return Pipeline.Link (Obj, Output, Link);
      end;
   end Translate;

end Pipeline;
