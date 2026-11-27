package body Apple_Arm64 is

   use Calling;

   function Round_Up (N, A : Natural) return Natural is
     ((N + A - 1) / A * A);

   overriding procedure Lay_Out
     (C          : Convention;
      Args       : Calling.Arg_Array;
      Locs       : out Calling.Location_Array;
      Stack_Size : out Natural)
   is
      pragma Unreferenced (C);
      Next_Reg : Natural := 0;
      Next_Fp  : Natural := 0;
      Offset   : Natural := 0;
   begin
      for I in Args'Range loop
         declare
            A : Arg_Info := Args (I);
            L : Location;
         begin
            if A.Hfa > 0 and then not A.Variadic then
               --  HFA: 부동소수점 레지스터 원소마다, 모자라면 전부 스택으로
               --  (AAPCS64 C.2–C.4)
               if Next_Fp + A.Hfa <= 8 then
                  L.Kind := In_Register;
                  L.Fp := True;
                  L.Index := Next_Fp;
                  L.Count := A.Hfa;
                  Next_Fp := Next_Fp + A.Hfa;
               else
                  Next_Fp := 8;
                  Offset := Round_Up (Offset, 8);
                  L.Kind := On_Stack;
                  L.Offset := Offset;
                  Offset := Offset + Round_Up (A.Size, 8);
               end if;
               Locs (I) := L;
               goto Next;
            end if;
            --  16바이트를 넘는 집합체는 복사본의 주소로 넘긴다
            if A.Aggregate and then A.Size > 16 then
               L.By_Reference := True;
               A := (Size => 8, Variadic => A.Variadic, Aggregate => False,
                     Float => False, Hfa => 0, Align16 => False);
            end if;

            if A.Variadic then
               Offset := Round_Up (Offset, 8);
               L.Kind := On_Stack;
               L.Offset := Offset;
               Offset := Offset + Round_Up (Natural'Max (A.Size, 1), 8);
            elsif A.Aggregate then
               --  레지스터 n개, 모자라면 전부 스택으로 (AAPCS64 C.12–C.13).
               --  Apple은 16셀 정렬 값을 짝수 레지스터에 맞추지 않는다
               --  (AAPCS64 C.10과 다르다; clang이 __int128을 x1:x2로 넘긴다)
               L.Count := (A.Size + 7) / 8;
               if Next_Reg + L.Count <= 8 then
                  L.Kind := In_Register;
                  L.Index := Next_Reg;
                  Next_Reg := Next_Reg + L.Count;
               else
                  Next_Reg := 8;
                  Offset := Round_Up (Offset, 8);
                  L.Kind := On_Stack;
                  L.Offset := Offset;
                  Offset := Offset + 8 * L.Count;
               end if;
            elsif A.Float then
               --  v0–v7, 모자라면 스택 (AAPCS64 C.1–C.6)
               if Next_Fp < 8 then
                  L.Kind := In_Register;
                  L.Fp := True;
                  L.Index := Next_Fp;
                  Next_Fp := Next_Fp + 1;
               else
                  Offset := Round_Up (Offset, Natural'Max (A.Size, 1));
                  L.Kind := On_Stack;
                  L.Offset := Offset;
                  Offset := Offset + A.Size;
               end if;
            elsif Next_Reg < 8 then
               L.Kind := In_Register;
               L.Index := Next_Reg;
               Next_Reg := Next_Reg + 1;
            else
               Offset := Round_Up (Offset, Natural'Max (A.Size, 1));
               L.Kind := On_Stack;
               L.Offset := Offset;
               Offset := Offset + A.Size;
            end if;
            Locs (I) := L;
         end;
         <<Next>>
      end loop;
      Stack_Size := Round_Up (Offset, 16);
   end Lay_Out;

   overriding procedure Return_Location
     (C         : Convention;
      Size      : Natural;
      Aggregate : Boolean;
      Registers : out Natural;
      Indirect  : out Boolean)
   is
      pragma Unreferenced (C);
   begin
      Indirect := Aggregate and then Size > 16;
      Registers := (if Indirect then 0
                    elsif Aggregate then (Size + 7) / 8
                    elsif Size = 0 then 0 else 1);
   end Return_Location;

end Apple_Arm64;
