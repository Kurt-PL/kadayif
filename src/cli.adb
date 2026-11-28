with Strip;
with Ada.Characters.Handling;
with Ada.Command_Line;
with Ada.Containers.Vectors;
with Ada.Directories;
with Ada.Environment_Variables;
with Host_Asm;
with Ada.Strings.Fixed;
with GNAT.OS_Lib;
with Ada.Strings.Unbounded;
with Ada.Text_IO;
with Diagnostics;
with Libraries;
with Linker;
with Pipeline;

package body CLI is

   package CL renames Ada.Command_Line;
   package IO renames Ada.Text_IO;
   use Ada.Strings.Unbounded;
   use type Pipeline.Stop_After;

   Target_Name : constant String := "aarch64-apple";

   procedure Usage is
   begin
      IO.Put_Line ("usage: kadayif [options...] pathname...");
      IO.Put_Line ("  operands: file.kr, file.o, file.o.kr, file.dl");
      IO.Put_Line ("");
      IO.Put_Line ("Options marked * are not implemented yet and fail.");
      IO.Put_Line ("  -c               translate each source to file.o and"
                   & " file.o.kr");
      IO.Put_Line ("  -y               analyse only, no output");
      IO.Put_Line ("  -S               write instruction output (.s)");
      IO.Put_Line ("  -V               report version");
      IO.Put_Line ("  -a               report legal status");
      IO.Put_Line ("  -h               report usage");
      IO.Put_Line ("  -o outfile       name the output file");
      IO.Put_Line ("  -G               produce a dynamic library (file.dl)");
      IO.Put_Line ("  -g               position-independent code (always)");
      IO.Put_Line ("  -d               debugging information (symbol table)");
      IO.Put_Line ("  -s               strip local symbols");
      IO.Put_Line ("  -T target        programme machine environment: "
                   & Target_Name);
      IO.Put_Line ("  -e encoding      character data encoding: UTF-8");
      IO.Put_Line ("  -O level         optimisation level (0, 1, extended)");
      IO.Put_Line ("  -Q key=value     resource constraint: size, time");
      IO.Put_Line ("  -f name          implementation feature (none)");
      IO.Put_Line ("  -B mode          linkage mode: dynamic (default),"
                   & " static");
      IO.Put_Line ("  -L dir           library search path");
      IO.Put_Line ("  -l name          link a library (dynamic libraries"
                   & " only)");
      IO.Put_Line ("  -R dir           runtime library search path");
      IO.Put_Line ("  -i script       *linker script");
      IO.Put_Line ("  -K version       KPLSS edition: 0.1");
      IO.Put_Line ("  -w name          toggle a warning: error, all");
      IO.Put_Line ("  -v level         least severity written: warning, note,"
                   & " log");
      IO.Put_Line ("  -F name          set a flag");
      IO.Put_Line ("  -U name          unset a flag");
      IO.Put_Line ("  -P prefix=path   declare a path prefix");
   end Usage;

   procedure Version is
   begin
      IO.Put_Line ("kadayif 0.0.0-aleph-1");
      IO.Put_Line ("KPLSS editions: 0.1");
      IO.Put_Line ("KCSS: preliminary edition 1 (draft)");
   end Version;

   procedure Legal is
   begin
      IO.Put_Line ("kadayif is distributed under the ISC licence.");
      IO.Put_Line ("Full text: LICENCE in the kadayif source distribution,"
                   & " https://github.com/Kurt-PL/kadayif");
      IO.Put_Line ("It is provided ""as is"", without warranty of any kind;"
                   & " the authors are not liable for any damages.");
   end Legal;

   function Read_Text (Path : String) return String is
      use Ada.Text_IO;
      F : File_Type;
      R : Unbounded_String;
   begin
      Open (F, In_File, Path);
      while not End_Of_File (F) loop
         Append (R, Get_Line (F) & ASCII.LF);
      end loop;
      Close (F);
      return To_String (R);
   exception
      when others =>
         Diagnostics.Report (Diagnostics.Halt, "cannot read '" & Path & "'");
         return "";
   end Read_Text;

   function Temp_Name (Leaf : String) return String is
     ((if Ada.Environment_Variables.Exists ("TMPDIR")
       then Ada.Environment_Variables.Value ("TMPDIR") else "/tmp")
      & "/kadayif-" & Ada.Strings.Fixed.Trim
          (Integer'Image (GNAT.OS_Lib.Pid_To_Integer
                            (GNAT.OS_Lib.Current_Process_Id)),
           Ada.Strings.Left) & "-" & Leaf);

   procedure Run is
      Check_Only, Assembly, Reported, Compile : Boolean := False;
      Output  : Unbounded_String;
      Inputs  : Natural := 0;
      --  피연산자 (KCSS §5)와 하위 번역에 그대로 넘길 옵션
      Sources, Objects, Faces : Libraries.String_Vectors.Vector;
      Forward : Libraries.String_Vectors.Vector;
      I       : Positive := 1;
      Failed  : Boolean := False;

      --  -l name마다 그보다 앞선 -L 디렉터리 (KCSS §4.9)
      type Request is record
         Name : Unbounded_String;
         Dirs : Libraries.String_Vectors.Vector;
      end record;
      package Request_Vectors is new Ada.Containers.Vectors
        (Positive, Request);
      Lib_Dirs : Libraries.String_Vectors.Vector;
      Requests : Request_Vectors.Vector;
      Mode     : Libraries.Linkage := Libraries.Dynamic;
      Link     : Linker.Options;

      procedure Halt (Message : String) is
      begin
         Diagnostics.Report (Diagnostics.Halt, Message);
         Failed := True;
      end Halt;

      Debug, Strip_Syms : Boolean := False;

      --  -O level (KCSS §4.6): 세기 숫자, 목표 글자 f s m j(뒤에 숫자),
      --  보존 수식어 c d. 이 구현의 기준 최적화는 -O1과 -O0이 같다.
      procedure Check_Level (L : String) is
         Seen : array (Character) of Boolean := [others => False];
      begin
         if L'Length = 0 then
            Halt ("an empty optimisation level");
            return;
         end if;
         for C of L loop
            case C is
               when '0' .. '9' =>
                  null;
               when 'f' | 's' | 'm' | 'j' | 'c' | 'd' =>
                  if Seen (C) then
                     Halt ("the optimisation level '" & L & "' names '" & C
                           & "' twice");
                  end if;
                  Seen (C) := True;
               when others =>
                  Halt ("unknown optimisation level '" & L & "'");
                  return;
            end case;
         end loop;
         if Seen ('c') and then Seen ('d') then
            Halt ("the optimisation level '" & L & "' bears both c and d");
         end if;
      end Check_Level;

      --  -Q key=value (KCSS §4.7)
      procedure Resource (Q : String) is
         Eq : constant Natural := Ada.Strings.Fixed.Index (Q, "=");
      begin
         if Eq = 0 then
            Halt ("a resource constraint needs key=value");
            return;
         end if;
         declare
            Key : constant String := Q (Q'First .. Eq - 1);
            Val : constant String := Q (Eq + 1 .. Q'Last);
            D   : Natural := Val'First;
         begin
            while D <= Val'Last and then Val (D) in '0' .. '9' loop
               D := D + 1;
            end loop;
            if D = Val'First then
               Halt ("the value of -Q " & Key & " needs a number");
               return;
            end if;
            declare
               N    : constant Long_Long_Integer :=
                 Long_Long_Integer'Value (Val (Val'First .. D - 1));
               Unit : constant String := Val (D .. Val'Last);
            begin
               if Key = "size" then
                  Link.Size_Limit := N *
                    (if Unit = "" or else Unit = "B" then 1
                     elsif Unit = "kB" then 1000
                     elsif Unit = "MB" then 1000 ** 2
                     elsif Unit = "GB" then 1000 ** 3
                     elsif Unit = "kiB" or else Unit = "KiB" then 1024
                     elsif Unit = "MiB" then 1024 ** 2
                     elsif Unit = "GiB" then 1024 ** 3
                     else 0);
                  if Link.Size_Limit = 0 then
                     Halt ("unknown size unit '" & Unit & "'");
                  end if;
               elsif Key = "time" then
                  --  번역 시간의 soft bound: 이 구현은 단계마다 일을 줄일 수
                  --  없으므로 단위만 확인한다
                  if Unit not in "s" | "ms" | "us" then
                     Halt ("unknown time unit '" & Unit & "'");
                  end if;
               else
                  Halt ("unknown resource constraint '" & Key & "'; known:"
                        & " size, time");
               end if;
            end;
         end;
         Forward.Append ("-Q" & Q);
      exception
         when Constraint_Error =>
            Halt ("the value of -Q is out of range");
      end Resource;

      --  -o file 과 -ofile 을 모두 받는다
      function Operand (Arg : String) return String is
      begin
         if Arg'Length > 2 then
            return Arg (Arg'First + 2 .. Arg'Last);
         elsif I < CL.Argument_Count then
            I := I + 1;
            return CL.Argument (I);
         end if;
         Halt ("option " & Arg & " needs an operand");
         return "";
      end Operand;

      procedure Unimplemented_Option (Arg : String; Clause : String) is
      begin
         Diagnostics.Report
           (Diagnostics.Error,
            "unimplemented: option " & Arg (Arg'First .. Arg'First + 1)
            & " (KCSS " & Clause & ")");
         Failed := True;
      end Unimplemented_Option;

   begin
      while I <= CL.Argument_Count loop
         declare
            Arg : constant String := CL.Argument (I);
         begin
            if Arg'Length >= 2 and then Arg (Arg'First) = '-' then
               case Arg (Arg'First + 1) is
                  when 'y' => Check_Only := True;
                  when 'S' => Assembly := True;
                  when 'V' => Version; Reported := True;
                  when 'a' => Legal; Reported := True;
                  when 'h' => Usage; Reported := True;
                  when 'o' => Output := To_Unbounded_String (Operand (Arg));
                  when 'T' =>
                     Forward.Append ("-T" & Target_Name);
                     if Operand (Arg) /= Target_Name then
                        Halt ("unsupported target; supported: "
                              & Target_Name);
                     end if;
                  when 'K' =>
                     if Operand (Arg) /= "0.1" then
                        Halt ("unsupported KPLSS edition; supported: 0.1");
                     end if;
                  when 'c' => Compile := True;
                  when 'G' =>
                     --  동적 라이브러리 (KCSS §4.3): -g를 함께 뜻한다
                     Link.Dylib := True;
                  when 'g' =>
                     --  이 구현의 코드는 늘 위치 독립이다 (adrp, rebase)
                     Forward.Append ("-g");
                  when 'd' =>
                     --  디버깅 정보: 산출물의 심볼 표 전체 (-s를 누른다)
                     Debug := True;
                     Forward.Append ("-d");
                  when 's' =>
                     Strip_Syms := True;
                  when 'e' =>
                     declare
                        E : constant String :=
                          Ada.Characters.Handling.To_Upper (Operand (Arg));
                     begin
                        if E not in "UTF-8" | "UTF8" then
                           Halt ("unsupported encoding '" & E
                                 & "'; supported: UTF-8");
                        end if;
                        Forward.Append ("-eUTF-8");
                     end;
                  when 'O' =>
                     declare
                        L : constant String := Operand (Arg);
                     begin
                        Check_Level (L);
                        Forward.Append ("-O" & L);
                     end;
                  when 'Q' =>
                     Resource (Operand (Arg));
                  when 'f' =>
                     --  이 구현은 기능을 두지 않는다 (KCSS §4.8)
                     Halt ("unknown implementation feature '" & Operand (Arg)
                           & "'; this implementation has none");
                  when 'L' =>
                     Lib_Dirs.Append (Operand (Arg));
                  when 'l' =>
                     Requests.Append
                       (Request'(To_Unbounded_String (Operand (Arg)),
                                 Lib_Dirs));
                  when 'R' =>
                     Link.Rpaths.Append (Operand (Arg));
                  when 'B' =>
                     declare
                        Value : constant String := Operand (Arg);
                     begin
                        if Value = "static" then
                           Mode := Libraries.Static;
                        elsif Value = "dynamic" then
                           Mode := Libraries.Dynamic;
                        else
                           Halt ("unknown linkage mode '" & Value
                                 & "'; supported: static, dynamic");
                        end if;
                     end;
                  when 'i' =>
                     Unimplemented_Option (Arg, "§4.9");
                  when 'w' =>
                     declare
                        W : constant String := Operand (Arg);
                     begin
                        if W = "error" then
                           Diagnostics.Warnings_As_Errors := True;
                        elsif W = "no-error" then
                           Diagnostics.Warnings_As_Errors := False;
                        elsif W = "all" then
                           Diagnostics.Warnings_Off := False;
                        elsif W = "no-all" then
                           Diagnostics.Warnings_Off := True;
                        else
                           Halt ("unknown warning '" & W & "'; known: error,"
                                 & " all");
                        end if;
                        Forward.Append ("-w" & W);
                     end;
                  when 'v' =>
                     declare
                        V : constant String := Operand (Arg);
                     begin
                        if V = "warning" then
                           Diagnostics.Least := Diagnostics.Warning;
                        elsif V = "note" then
                           Diagnostics.Least := Diagnostics.Note;
                        elsif V = "log" then
                           Diagnostics.Least := Diagnostics.Log;
                        else
                           Halt ("unknown level '" & V & "'; known: warning,"
                                 & " note, log");
                        end if;
                        Forward.Append ("-v" & V);
                     end;
                  when 'F' | 'U' =>
                     --  환경이 주는 flag (KCSS §4.12, §10.8)
                     declare
                        Name : constant String := Operand (Arg);
                     begin
                        Strip.Environment_Flag
                          (Name, Arg (Arg'First + 1) = 'F');
                        Forward.Append (Arg (Arg'First .. Arg'First + 1)
                                        & Name);
                     end;
                  when 'P' =>
                     declare
                        Q  : constant String := Operand (Arg);
                        Eq : constant Natural :=
                          Ada.Strings.Fixed.Index (Q, "=");
                     begin
                        if Eq <= Q'First or else Eq = Q'Last then
                           Halt ("-P needs prefix=path");
                        else
                           declare
                              Path : constant String :=
                                Ada.Directories.Full_Name
                                  (Q (Eq + 1 .. Q'Last));
                           begin
                              Pipeline.Environment_Prefix
                                (Q (Q'First .. Eq - 1), Path);
                              Forward.Append
                                ("-P" & Q (Q'First .. Eq - 1) & "=" & Path);
                           end;
                        end if;
                     end;
                  when others =>
                     Halt ("unknown option " & Arg);
               end case;
            elsif Arg = "-" then
               --  표준 입력 (KCSS §5): 위치는 작업 디렉터리
               Inputs := Inputs + 1;
               Sources.Append ("-");
            else
               Inputs := Inputs + 1;
               declare
                  function Ends (S : String) return Boolean is
                    (Arg'Length > S'Length
                     and then Arg (Arg'Last - S'Length + 1 .. Arg'Last) = S);
               begin
                  if (Ends (".o.kr") or else Ends (".sl.kr")
                      or else Ends (".dl.kr"))
                    and then not Check_Only
                  then
                     --  -y 아래에서는 원천 단위 그대로 (아래 Sub가 그리
                     --  부른다)
                     Faces.Append (Arg);
                  elsif Ends (".kr") then
                     Sources.Append (Arg);
                  elsif Ends (".o") then
                     Objects.Append (Arg);
                  elsif Ends (".dl") then
                     --  그 디렉터리에서 name.dl을 찾는 -l name처럼 (§4.9)
                     Requests.Append
                       (Request'(To_Unbounded_String
                                   (Ada.Directories.Base_Name (Arg)),
                                 Libraries.String_Vectors.To_Vector
                                   (Ada.Directories.Containing_Directory
                                      (Ada.Directories.Full_Name (Arg)), 1)));
                  elsif Ends (".sl") then
                     Objects.Append (Arg);
                  elsif Ends (".s") then
                     --  instruction output (kc -S): 호스트 어셈블러로
                     declare
                        Txt : constant String := Read_Text (Arg);
                        Obj : constant String :=
                          Temp_Name (Ada.Directories.Base_Name (Arg) & ".o");
                        Ok  : Boolean;
                        Why : Unbounded_String;
                     begin
                        Host_Asm.Assemble_Object (Txt, Obj, Ok, Why);
                        if Ok then
                           Objects.Append (Obj);
                        else
                           Diagnostics.Report
                             (Diagnostics.Error, Arg & ": " & To_String (Why));
                           Failed := True;
                        end if;
                     end;
                  else
                     Halt ("unsupported operand '" & Arg & "'; see -h");
                  end if;
               end;
            end if;
         end;
         I := I + 1;
      end loop;

      if Reported and then Inputs = 0 and then not Failed then
         return;
      elsif Failed then
         CL.Set_Exit_Status (CL.Failure);
         return;
      elsif Inputs = 0 then
         Halt ("no input; see -h");
      end if;
      for R of Requests loop
         declare
            Lib : Libraries.Library;
         begin
            if Libraries.Find (To_String (R.Name), R.Dirs, Mode, Lib) then
               if Lib.Static then
                  Objects.Append (To_String (Lib.Path));
               else
                  Link.Libraries.Append (Lib);
               end if;
            else
               Failed := True;
            end if;
         end;
      end loop;
      if Failed then
         CL.Set_Exit_Status (CL.Failure);
         return;
      end if;
      Link.Objects := Objects;
      Link.Strip := Strip_Syms and then not Debug;   --  -d가 이긴다 (§4.14)
      if Link.Dylib and then Strip_Syms then
         --  KCSS §4.3이 이 문구를 요구한다
         Diagnostics.Report
           (Diagnostics.Warning, "-s ignored: you asked to strip the symbols"
            & " from a dynamic library, which would leave nothing to link"
            & " against. That was a foolish combination.");
         Link.Strip := False;
      end if;

      declare
         Stop : constant Pipeline.Stop_After :=
           (if Check_Only then Pipeline.Analysis
            elsif Assembly then Pipeline.Instructions
            elsif Compile then Pipeline.Object_File
            else Pipeline.Artefact);
         Ok   : Boolean := True;

         --  이 번역기를 다시 불러 원천 하나를 번역한다 (번역 단위마다 따로)
         function Sub (Args : Libraries.String_Vectors.Vector)
                       return Boolean is
            use GNAT.OS_Lib;
            Found : GNAT.OS_Lib.String_Access :=
              (if Ada.Strings.Fixed.Index (CL.Command_Name, "/") > 0 then null
               else Locate_Exec_On_Path (CL.Command_Name));
            Self : constant String :=
              (if Found = null then CL.Command_Name else Found.all);
            List : Argument_List
              (1 .. Natural (Forward.Length) + Natural (Args.Length));
            K    : Natural := 0;
            Good : Boolean;
         begin
            for F of Forward loop
               K := K + 1;
               List (K) := new String'(F);
            end loop;
            for A of Args loop
               K := K + 1;
               List (K) := new String'(A);
            end loop;
            Good := Spawn (Self, List) = 0;
            for X of List loop
               Free (X);
            end loop;
            Free (Found);
            return Good;
         end Sub;

         function Object_Name (Src : String) return String is
           ((if Src = "-" then "stdin" else Ada.Directories.Base_Name (Src))
            & ".o");

         function Args (A, B, C, D : String := "")
                        return Libraries.String_Vectors.Vector is
            R : Libraries.String_Vectors.Vector;
            procedure Put (X : String) is
            begin
               if X /= "" then
                  R.Append (X);
               end if;
            end Put;
         begin
            Put (A);
            Put (B);
            Put (C);
            Put (D);
            return R;
         end Args;
      begin
         --  인터페이스 원천은 원천 단위로 번역하고 링크하지 않는다 (§5)
         for F of Faces loop
            Ok := Sub (Args ("-y", F)) and then Ok;
         end loop;
         if Sources.Is_Empty
           and then (Stop /= Pipeline.Artefact or else Objects.Is_Empty)
         then
            if Faces.Is_Empty then
               Halt ("no source operand; see -h");
               Ok := False;
            end if;
         elsif Stop = Pipeline.Object_File
           or else (Natural (Sources.Length) > 1
                    and then Stop /= Pipeline.Artefact)
         then
            if Length (Output) > 0 and then Natural (Sources.Length) > 1 then
               Halt ("-o names one output, but there are several source"
                     & " operands");
               Ok := False;
            elsif Natural (Sources.Length) = 1 then
               Ok := Ok and then Pipeline.Translate
                 (Sources.First_Element,
                  (if Length (Output) > 0 then To_String (Output)
                   elsif Stop = Pipeline.Object_File
                   then Object_Name (Sources.First_Element)
                   elsif Stop = Pipeline.Instructions
                   then Ada.Directories.Base_Name (Sources.First_Element)
                        & ".s"
                   else ""),
                  Stop, Link);
            else
               for S of Sources loop
                  Ok := Sub (Args ((case Stop is
                                      when Pipeline.Analysis => "-y",
                                      when Pipeline.Instructions => "-S",
                                      when others => "-c"), S)) and then Ok;
               end loop;
            end if;
         else
            --  링크: 둘째 원천부터는 -c처럼 따로 번역한 오브젝트로. 그
            --  .o와 .o.kr은 작업 디렉터리에 남는다 (KCSS §3: 남는지는
            --  정하지 않는다). 첫 원천이 그 인터페이스를 #add할 수 있게
            --  먼저 번역한다.
            for K in 2 .. Natural (Sources.Length) loop
               Ok := Sub (Args ("-c", Sources (K))) and then Ok;
               Link.Objects.Append (Object_Name (Sources (K)));
            end loop;
            if Ok then
               Ok := Pipeline.Translate
                 ((if Sources.Is_Empty then "" else Sources.First_Element),
                  (if Length (Output) > 0 then To_String (Output)
                   else "a.out"),
                  Stop, Link);
            end if;
         end if;
         if not Ok then
            CL.Set_Exit_Status (CL.Failure);
         end if;
      end;
   end Run;

end CLI;
