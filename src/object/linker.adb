with Ada.Directories;
with Diagnostics;
with MachO.Executable;

package body Linker is

   use Ada.Strings.Unbounded;
   use type Targets.Format_Kind;

   function Link
     (Obj    : Sections.Object;
      Output : String;
      Target : Targets.Target;
      Opts   : Options) return Boolean
   is
      --  싣는 순서: -l 라이브러리를 명령행 순서대로. 요청하지 않은
      --  라이브러리는 싣지 않는다 (KCSS §4.9).
      Dylibs : Libraries.Library_Vectors.Vector;

      procedure Add (Lib : Libraries.Library) is
      begin
         for L of Dylibs loop
            if L.Install_Name = Lib.Install_Name then
               return;
            end if;
         end loop;
         Dylibs.Append (Lib);
      end Add;

      function Within_Limit return Boolean is
         use type Ada.Directories.File_Size;
      begin
         if Opts.Size_Limit > 0
           and then Ada.Directories.Size (Output)
                    > Ada.Directories.File_Size (Opts.Size_Limit)
         then
            Diagnostics.Report
              (Diagnostics.Error, "the artefact takes"
               & Ada.Directories.File_Size'Image
                   (Ada.Directories.Size (Output))
               & " bytes, more than the bound of -Q size (KCSS §4.7)");
            Ada.Directories.Delete_File (Output);
            return False;
         end if;
         return True;
      end Within_Limit;
   begin
      if Target.Format /= Targets.Format_MachO then
         Diagnostics.Report
           (Diagnostics.Error, "unimplemented: linking ELF executables");
         return False;
      end if;
      for L of Opts.Libraries loop
         Add (L);
      end loop;
      return MachO.Executable.Write
        (Obj, Output,
         Entry_Name => MachO.Symbol
                         (Ada.Strings.Unbounded.To_String (Opts.Entry_Point)),
         Identifier => Ada.Directories.Simple_Name (Output),
         Dylibs     => Dylibs,
         Rpaths     => Opts.Rpaths,
         Strip      => Opts.Strip,
         Dylib      => Opts.Dylib,
         Install    => Ada.Directories.Full_Name (Output))
        and then Within_Limit;
   end Link;

end Linker;
