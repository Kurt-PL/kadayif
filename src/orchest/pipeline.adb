with AArch64;
with AST;
with Ada.Command_Line;
with Ada.Containers.Indefinite_Ordered_Maps;
with Idents;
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
with Host_Asm;
with MachO;
with Parser;
with Sections;
with Source_Map;
with Strip;
with Targets;
with Types;
with Symbols;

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
      All_Obj : Sections.Object := Obj;
      Unit    : Positive := 1;
   begin
      for P of Opts.Objects loop
         if P'Length > 3
           and then (P (P'Last - 2 .. P'Last) = ".sl"
                     or else P (P'Last - 1 .. P'Last) = ".a")
         then
            --  정적 라이브러리: 그 구성원을 모두 (KCSS §4.9)
            declare
               Os : MachO.Object_Vectors.Vector;
               Ok : Boolean;
            begin
               if not MachO.Read_Archive (P, Os) then
                  Diagnostics.Report
                    (Diagnostics.Error, "unimplemented: the members of the"
                     & " static library '" & P & "' that this link editor"
                     & " cannot read (KCSS §4.9)");
                  return False;
               end if;
               for O of Os loop
                  Unit := Unit + 1;
                  MachO.Merge (All_Obj, O, Unit, Ok);
                  if not Ok then
                     return False;
                  end if;
               end loop;
            end;
            goto Next;
         end if;
         declare
            O  : Sections.Object;
            Ok : Boolean;
         begin
            if not MachO.Read_Object (P, O) then
               Diagnostics.Report
                 (Diagnostics.Error, "cannot read the object representation '"
                  & P & "'");
               return False;
            end if;
            Unit := Unit + 1;
            MachO.Merge (All_Obj, O, Unit, Ok);
            if not Ok then
               return False;
            end if;
         end;
         <<Next>>
      end loop;
      --  디버깅용: KURT_KEEP_OBJECT가 가리키는 경로에 오브젝트를 남긴다
      if Ada.Environment_Variables.Exists ("KURT_KEEP_OBJECT")
        and then not MachO.Write_Object
          (Obj, Ada.Environment_Variables.Value ("KURT_KEEP_OBJECT"))
      then
         Diagnostics.Report (Diagnostics.Warning,
                             "cannot write KURT_KEEP_OBJECT");
      end if;
      return Linker.Link (All_Obj, Output, Targets.AArch64_Apple, Opts);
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

   --  #add가 가져오는 원천 단위 (§10.2 2단계, §10.3, §10.4): 같은 단위는
   --  한 번만. 경로는 가져오는 단위의 디렉터리를 기준으로, 접두가 있으면
   --  같은 단위의 #path가 주는 디렉터리를 기준으로 푼다.
   package Unit_Maps is new Ada.Containers.Indefinite_Ordered_Maps
     (String, AST.Node_Id, "<", AST."=");

   package Prefix_Maps is new Ada.Containers.Indefinite_Ordered_Maps
     (String, String);
   Env_Prefixes : Prefix_Maps.Map;

   procedure Environment_Prefix (Name, Path : String) is
   begin
      if Env_Prefixes.Contains (Name) then
         Diagnostics.Report
           (Diagnostics.Error, "the prefix '" & Name & "' is declared twice"
            & " (KCSS §4.13)");
      else
         Env_Prefixes.Insert (Name, Path);
      end if;
   end Environment_Prefix;

   procedure Load_Imports
     (Unit   : AST.Node_Id;
      Dir    : String;
      Loaded : in out Unit_Maps.Map;
      Extra  : in out AST.Id_Vectors.Vector)
   is
      use AST;
      use Ada.Strings.Unbounded;
      use type Idents.Ident;
      L : constant List_Id := Nodes (Positive (Unit)).List;

      function Absolute (P : String) return Boolean is
        (P'Length > 0 and then P (P'First) = '/');

      --  같은 단위의 #path (§10.6)
      function Prefix_Dir (Name : Idents.Ident) return String is
      begin
         for I in 1 .. L.Count loop
            declare
               R : constant Node := Nodes (Positive (Item (L, I)));
            begin
               if R.Kind = N_Path_Decl and then R.Name = Name then
                  return (if Absolute (To_String (R.Text))
                          then To_String (R.Text)
                          else Dir & "/" & To_String (R.Text));
               end if;
            end;
         end loop;
         if Env_Prefixes.Contains (Idents.Image (Name)) then
            return Env_Prefixes (Idents.Image (Name));
         end if;
         return "";
      end Prefix_Dir;
   begin
      --  -P와 #path는 접두 이름공간 하나를 함께 쓴다 (KCSS §4.13)
      for I in 1 .. L.Count loop
         declare
            R : constant Node := Nodes (Positive (Item (L, I)));
         begin
            if R.Kind = N_Path_Decl
              and then Env_Prefixes.Contains (Idents.Image (R.Name))
            then
               Diagnostics.Error
                 (R.Pos, "the prefix '" & Idents.Image (R.Name) & "' is"
                  & " already declared by -P (KCSS §4.13)");
            end if;
         end;
      end loop;
      for I in 1 .. L.Count loop
         if Nodes (Positive (Item (L, I))).Kind = N_Add then
            declare
               A : constant Node := Nodes (Positive (Item (L, I)));
            begin
               for J in 1 .. A.List.Count loop
                  declare
                     E_Id : constant Node_Id := Item (A.List, J);
                     E    : Node := Nodes (Positive (E_Id));
                     Base : constant String :=
                       (if E.Name2 = Idents.No_Ident then Dir
                        else Prefix_Dir (E.Name2));
                     Text : constant String := To_String (E.Text);
                  begin
                     if Base = "" then
                        Diagnostics.Error
                          (E.Pos, "unknown prefix '"
                           & Idents.Image (E.Name2) & "'");
                     else
                        declare
                           Path : constant String :=
                             (if Absolute (Text) then Text
                              else Base & "/" & Text);
                           Full : constant String :=
                             (if Ada.Directories.Exists (Path)
                              then Ada.Directories.Full_Name (Path)
                              else Path);
                        begin
                           if Loaded.Contains (Full) then
                              E.Sym := Natural (Loaded.Element (Full));
                           else
                              declare
                                 Id : constant Source_Map.Source_Id :=
                                   Source_Map.Load (Full);
                              begin
                                 if Id = Source_Map.No_Source then
                                    Diagnostics.Error
                                      (E.Pos, "cannot read the source unit '"
                                       & Text & "'");
                                 else
                                    declare
                                       U2 : constant Node_Id :=
                                         Parser.Parse (Strip.Run (Id));
                                       L2 : constant List_Id :=
                                         Nodes (Positive (U2)).List;
                                    begin
                                       Loaded.Insert (Full, U2);
                                       E.Sym := Natural (U2);
                                       Nodes (Positive (E_Id)) := E;
                                       for K in 1 .. L2.Count loop
                                          Extra.Append (Item (L2, K));
                                       end loop;
                                       Load_Imports
                                         (U2,
                                          Ada.Directories.Containing_Directory
                                            (Full),
                                          Loaded, Extra);
                                    end;
                                 end if;
                              end;
                           end if;
                           Nodes (Positive (E_Id)) := E;
                        end;
                     end if;
                  end;
               end loop;
            end;
         end if;
      end loop;
   end Load_Imports;

   --  인터페이스 원천 (KPLSS §10.10, KCSS §6.2): pub 서브루틴은 #extern
   --  블록의 원형으로 (#symbol로 이 오브젝트의 심볼에), pub 타입과 상수는
   --  그 선언을 다시 적는다. 다시 적을 수 없는 것은 미구현으로 알린다.
   function Interface_Source
     (Unit : AST.Node_Id; Id : Source_Map.Source_Id; Stem : String;
      Ok   : out Boolean) return String
   is
      use Ada.Strings.Unbounded;
      use type AST.Node_Kind;
      use type AST.Node_Id;
      use type Types.Type_Kind;
      Txt   : constant Source_Map.Text_Access := Source_Map.Text (Id);
      Decls : Unbounded_String;
      Protos : Unbounded_String;
      L     : constant AST.List_Id := AST.Nodes (Positive (Unit)).List;

      procedure Refuse (N : AST.Node_Id; What : String) is
      begin
         Diagnostics.Unimplemented
           (AST.Nodes (Positive (N)).Pos,
            "interface sources of " & What & " (KCSS §6.2)");
         Ok := False;
      end Refuse;

      --  항목의 끝: 깊이 0의 ';', 또는 깊이 0으로 돌아오는 '}' 뒤에 with가
      --  오지 않으면 그 '}'
      function Item_End (Start : Positive) return Positive is
         Depth : Natural := 0;
         K     : Positive := Start;
      begin
         while K <= Txt'Last loop
            case Txt (K) is
               when '"' =>
                  K := K + 1;
                  while K <= Txt'Last and then Txt (K) /= '"' loop
                     if Txt (K) = '\' then
                        K := K + 1;
                     end if;
                     K := K + 1;
                  end loop;
               when '/' =>
                  if K < Txt'Last and then Txt (K + 1) = '/' then
                     while Txt (K) /= ASCII.LF loop
                        K := K + 1;
                     end loop;
                  end if;
               when '(' | '[' | '{' =>
                  Depth := Depth + 1;
               when ')' | ']' =>
                  Depth := Depth - 1;
               when '}' =>
                  Depth := Depth - 1;
                  if Depth = 0 then
                     declare
                        J : Positive := K + 1;
                     begin
                        while J <= Txt'Last
                          and then Txt (J) in ' ' | ASCII.HT | ASCII.LF
                                            | ASCII.CR
                        loop
                           J := J + 1;
                        end loop;
                        if not (J + 3 <= Txt'Last
                                and then Txt (J .. J + 3) = "with")
                        then
                           return K;
                        end if;
                     end;
                  end if;
               when ';' =>
                  if Depth = 0 then
                     return K;
                  end if;
               when others =>
                  null;
            end case;
            K := K + 1;
         end loop;
         return Txt'Last;
      end Item_End;

      function Generic_Sym (N : AST.Node_Id) return Boolean is
        (AST.Nodes (Positive (N)).Sym /= 0
         and then not Types.Get
           (Types.Type_Id (Symbols.Get
              (Symbols.Symbol_Id (AST.Nodes (Positive (N)).Sym)).Ty))
           .Generics.Is_Empty);
      --  impl의 대상이 이 단위의 pub 타입인가 (그 이름의 경로)
      function Pub_Target (T : AST.Node_Id) return Boolean is
         TR : constant AST.Node := AST.Nodes (Positive (T));
      begin
         if TR.Kind /= AST.N_Path or else TR.List.Count /= 1 then
            return TR.Kind = AST.N_Path;   --  모르면 보수적으로
         end if;
         for J in 1 .. L.Count loop
            declare
               X : constant AST.Node := AST.Nodes (Positive (AST.Item (L, J)));
            begin
               if X.Kind in AST.N_Struct | AST.N_Enum | AST.N_Contract
                          | AST.N_Type_Alias
                 and then Idents."=" (X.Name, AST.Nodes (Positive
                   (AST.Item (TR.List, 1))).Name)
               then
                  return X.Flags (AST.F_Pub);
               end if;
            end;
         end loop;
         return False;
      end Pub_Target;
   begin
      Ok := True;
      for I in 1 .. L.Count loop
         declare
            N : constant AST.Node_Id := AST.Item (L, I);
            R : constant AST.Node := AST.Nodes (Positive (N));
            P : constant Natural := R.Pos.Offset;
            Pub : constant Boolean := R.Flags (AST.F_Pub);
         begin
            if Source_Map."/=" (R.Pos.Source, Id) then
               null;   --  #add가 더한 항목
            elsif R.Kind = AST.N_Fn and then Pub then
               if Generic_Sym (N) then
                  Refuse (N, "generic subroutines");
               elsif R.D /= AST.No_Node then
                  Refuse (N, "variadic definitions");
               else
                  declare
                     S    : constant Symbols.Symbol :=
                       Symbols.Get (Symbols.Symbol_Id (R.Sym));
                     Link : constant String :=
                       (if Length (S.Link_Name) = 0
                        then "kf_" & Idents.Image (S.Name)
                        else To_String (S.Link_Name));
                     B    : constant Natural :=
                       AST.Nodes (Positive (R.B)).Pos.Offset;
                  begin
                     Append (Protos, "    #symbol """ & Link & """ pub "
                             & Ada.Strings.Fixed.Trim
                                 (Txt (P .. B - 1), Ada.Strings.Both)
                             & ";" & ASCII.LF);
                  end;
               end if;
            elsif R.Kind in AST.N_Struct | AST.N_Enum | AST.N_Contract
                          | AST.N_Type_Alias
              and then Pub
            then
               if R.Kind = AST.N_Type_Alias and then R.P /= AST.No_Node then
                  Refuse (N, "generic declarations");
               elsif R.Kind /= AST.N_Type_Alias and then R.Sym /= 0
                 and then Types.Kind (Types.Type_Id (Symbols.Get
                   (Symbols.Symbol_Id (R.Sym)).Ty)) = Types.Ty_Composite
                 and then not Types.Composites
                   (Types.Get (Types.Type_Id (Symbols.Get
                      (Symbols.Symbol_Id (R.Sym)).Ty)).Composite)
                   .Generics.Is_Empty
               then
                  Refuse (N, "generic declarations");
               else
                  Append (Decls, "pub " & Txt (P .. Item_End (P)) & ASCII.LF);
               end if;
            elsif R.Kind = AST.N_Static and then Pub then
               if R.Flags (AST.F_Const) then
                  Append (Decls, "pub " & Txt (P .. Item_End (P)) & ASCII.LF);
               else
                  declare
                     E : Positive := P;
                  begin
                     while Txt (E) /= '=' and then Txt (E) /= ';' loop
                        E := E + 1;
                     end loop;
                     Append (Protos, "    #symbol ""ks_"
                             & Idents.Image (R.Name) & """ pub "
                             & Ada.Strings.Fixed.Trim
                                 (Txt (P .. E - 1), Ada.Strings.Both)
                             & ";" & ASCII.LF);
                  end;
               end if;
            elsif R.Kind = AST.N_Extern and then Pub then
               Append (Decls, "#extern pub " & Txt (P .. Item_End (P))
                       & ASCII.LF);
            elsif R.Kind = AST.N_Protocol and then Pub then
               Refuse (N, "protocols");
            elsif R.Kind in AST.N_Module | AST.N_Use | AST.N_Add and then Pub
            then
               Refuse (N, "re-exported namespaces");
            elsif R.Kind = AST.N_Impl then
               --  pub 타입의 implantation은 그 타입을 쓰는 쪽에 필요하다
               declare
                  Has_Pub : Boolean := False;
               begin
                  for J in 1 .. R.List.Count loop
                     if AST.Nodes (Positive (AST.Item (R.List, J))).Flags
                          (AST.F_Pub)
                     then
                        Has_Pub := True;
                     end if;
                  end loop;
                  if Has_Pub or else Pub_Target (R.A) then
                     Refuse (N, "implantations for pub types");
                  end if;
               end;
            end if;
         end;
      end loop;
      return "// interface source of " & Stem & ".kr (kadayif -c, KCSS §6.2)"
        & ASCII.LF & To_String (Decls)
        & "#extern pub " & Stem & " {" & ASCII.LF & To_String (Protos)
        & "}" & ASCII.LF;
   end Interface_Source;

   --  전역 instruct 블록 (§4.14): 텍스트의 '(expr)를 검사가 접은 값으로,
   --  escape를 풀어 호스트 어셈블러로 조립하고 그 오브젝트를 합친다
   function Merge_Global_Instructs
     (Unit : AST.Node_Id; Obj : in out Sections.Object) return Boolean
   is
      use Ada.Strings.Unbounded;
      use type AST.Node_Kind;
      use type AST.Node_Id;
      L : constant AST.List_Id := AST.Nodes (Positive (Unit)).List;
      K : Natural := 0;
   begin
      for I in 1 .. L.Count loop
         declare
            N : constant AST.Node_Id := AST.Item (L, I);
            R : constant AST.Node := AST.Nodes (Positive (N));
         begin
            if R.Kind = AST.N_Instruct
              and then Idents.Image (R.Name) = "global"
            then
               declare
                  Text : constant String := To_String (R.Text);
                  Vs   : constant String :=
                    (if R.C = AST.No_Node then ""
                     else To_String (AST.Nodes (Positive (R.C)).Text));
                  Out_T : Unbounded_String;
                  J    : Natural := Text'First;
                  C    : Natural := Vs'First;
                  Ok   : Boolean;
                  Why  : Unbounded_String;
                  Dir  : constant String :=
                    (if Ada.Environment_Variables.Exists ("TMPDIR")
                     then Ada.Environment_Variables.Value ("TMPDIR")
                     else "/tmp");
                  Path : constant String :=
                    Dir & "/kadayif-global-"
                    & Ada.Strings.Fixed.Trim
                        (Integer'Image (GNAT.OS_Lib.Pid_To_Integer
                                          (GNAT.OS_Lib.Current_Process_Id)),
                         Ada.Strings.Left)
                    & "-" & Ada.Strings.Fixed.Trim (I'Image, Ada.Strings.Left)
                    & ".o";
                  O    : Sections.Object;
               begin
                  while J <= Text'Last loop
                     if Text (J) = '\' and then J < Text'Last then
                        Append (Out_T, Text (J + 1));
                        J := J + 2;
                     elsif Text (J) = ''' and then J < Text'Last
                       and then Text (J + 1) = '('
                     then
                        declare
                           Depth : Natural := 0;
                        begin
                           J := J + 1;
                           loop
                              exit when J > Text'Last;
                              if Text (J) = '(' then
                                 Depth := Depth + 1;
                              elsif Text (J) = ')' then
                                 Depth := Depth - 1;
                                 exit when Depth = 0;
                              end if;
                              J := J + 1;
                           end loop;
                           J := J + 1;
                           while C <= Vs'Last and then Vs (C) /= ',' loop
                              Append (Out_T, Vs (C));
                              C := C + 1;
                           end loop;
                           C := C + 1;
                        end;
                     else
                        Append (Out_T, Text (J));
                        J := J + 1;
                     end if;
                  end loop;
                  Host_Asm.Assemble_Object (To_String (Out_T), Path, Ok, Why);
                  if not Ok then
                     Diagnostics.Error
                       (R.Pos, "the instruction text does not follow the"
                        & " syntax of the environment: " & To_String (Why));
                     return False;
                  elsif not MachO.Read_Object (Path, O) then
                     Diagnostics.Unimplemented
                       (R.Pos, "the sections or relocations that this global"
                        & " instruct block assembles to (§4.14)");
                     return False;
                  end if;
                  if Ada.Directories.Exists (Path) then
                     Ada.Directories.Delete_File (Path);
                  end if;
                  K := K + 1;
                  MachO.Merge (Obj, O, 1000 + K, Ok);
                  if not Ok then
                     return False;
                  end if;
               end;
            end if;
         end;
      end loop;
      return True;
   end Merge_Global_Instructs;

   function Translate
     (Input  : String;
      Output : String;
      Stop   : Stop_After;
      Link   : Linker.Options) return Boolean
   is
      Id   : constant Source_Map.Source_Id :=
        (if Input = "" then Source_Map.No_Source
         elsif Input = "-" then Source_Map.Load_Standard_Input
         else Source_Map.Load (Input));
      Unit : AST.Node_Id;
   begin
      if Input = "" then
         --  원천 없이 오브젝트만 링크한다
         declare
            Empty : Sections.Object;
         begin
            return Pipeline.Link (Empty, Output, Link);
         end;
      elsif Id = Source_Map.No_Source then
         Diagnostics.Report (Diagnostics.Halt, "cannot read '" & Input & "'");
         return False;
      end if;

      --  1단계: 소스 처리. 2단계(#add 수집)는 #add를 아직 받지 않으므로
      --  할 일이 없다.
      Unit := Parser.Parse (Strip.Run (Id));

      --  2단계: #add가 가져오는 단위를 읽고 그 항목을 번역 단위에 더한다
      declare
         Loaded : Unit_Maps.Map;
         Extra  : AST.Id_Vectors.Vector;
         Full   : constant String :=
           (if Input = "-" then Source_Map.Path (Id)
            else Ada.Directories.Full_Name (Input));
      begin
         Loaded.Insert (Full, Unit);
         Load_Imports (Unit, Ada.Directories.Containing_Directory (Full),
                       Loaded, Extra);
         --  binary128·binary256을 쓰면 그 연산을 Kurt로 쓴 런타임 단위를
         --  함께 번역한다 (실행 파일 옆의 ../runtime)
         --  64비트를 넘는 정수를 쓰면 그 포화·확장 연산과 부동소수점 변환의
         --  런타임 단위도 (kwide.kr)
         for Fmt in 1 .. 3 loop
            declare
               Q : constant Idents.Ident :=
                 Idents.Intern (case Fmt is
                                   when 1 => "fe15s112",
                                   when 2 => "fe19s236",
                                   when others => "ui16");
               File : constant String :=
                 (case Fmt is
                     when 1 => "kfloat128.kr",
                     when 2 => "kfloat256.kr",
                     when others => "kwide.kr");
               Uses : Boolean := False;
            begin
               for N of AST.Nodes loop
                  if AST."=" (N.Kind, AST.N_Segment)
                    and then (Idents."=" (N.Name, Q)
                              or else (Fmt = 3
                                       and then Idents.Image (N.Name)
                                                in "si16" | "ui32" | "si32"))
                  then
                     Uses := True;
                  end if;
               end loop;
               if Uses then
                  declare
                     Exe  : constant String :=
                       Ada.Directories.Full_Name
                         (Ada.Command_Line.Command_Name);
                     Path : constant String :=
                       Ada.Directories.Compose
                         (Ada.Directories.Compose
                            (Ada.Directories.Containing_Directory
                               (Ada.Directories.Containing_Directory (Exe)),
                             "runtime"), File);
                     RId  : constant Source_Map.Source_Id :=
                       (if Ada.Directories.Exists (Path)
                        then Source_Map.Load (Path)
                        else Source_Map.No_Source);
                  begin
                     if RId = Source_Map.No_Source then
                        Diagnostics.Report
                          (Diagnostics.Error, "unimplemented: "
                           & Idents.Image (Q) & " without its runtime unit ("
                           & Path & ")");
                     else
                        declare
                           U2 : constant AST.Node_Id :=
                             Parser.Parse (Strip.Run (RId));
                           L2 : constant AST.List_Id :=
                             AST.Nodes (Positive (U2)).List;
                        begin
                           Check.Runtime_Units.Append (U2);
                           for K in 1 .. L2.Count loop
                              Extra.Append (AST.Item (L2, K));
                           end loop;
                        end;
                     end if;
                  end;
               end if;
            end;
         end loop;
         if not Extra.Is_Empty then
            declare
               R     : AST.Node := AST.Nodes (Positive (Unit));
               Items : AST.Id_Vectors.Vector;
            begin
               for I in 1 .. R.List.Count loop
                  Items.Append (AST.Item (R.List, I));
               end loop;
               Items.Append_Vector (Extra);
               R.List := AST.Make_List (Items);
               AST.Nodes (Positive (Unit)) := R;
            end;
         end if;
      end;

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
         if not Merge_Global_Instructs (Unit, Obj) then
            return False;
         end if;
         if Stop = Object_File then
            declare
               Ok   : Boolean;
               Stem : constant String :=
                 Ada.Directories.Base_Name (Output);
               Text : constant String := Interface_Source (Unit, Id, Stem, Ok);
            begin
               if not Ok then
                  return False;
               elsif not MachO.Write_Object (Obj, Output) then
                  Diagnostics.Report
                    (Diagnostics.Halt, "cannot write '" & Output & "'");
                  return False;
               end if;
               return Write_File (Output & ".kr", Text);
            end;
         end if;
         if not Pipeline.Link (Obj, Output, Link) then
            return False;
         elsif Link.Dylib then
            --  동적 라이브러리의 인터페이스 원천 (KCSS §6.2): file.dl.kr
            declare
               Ok   : Boolean;
               Text : constant String :=
                 Interface_Source (Unit, Id, Ada.Directories.Base_Name
                                               (Output), Ok);
            begin
               return Ok and then Write_File (Output & ".kr", Text);
            end;
         end if;
         return True;
      end;
   end Translate;

end Pipeline;
