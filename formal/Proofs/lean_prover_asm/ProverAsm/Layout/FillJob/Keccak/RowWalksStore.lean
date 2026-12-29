module

public import ProverAsm.Layout.FillJob.Keccak.RowCuts
public import ProverAsm.Layout.FillJob.Keccak.RowStore
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the column stores

One walk from each of these cuts of `Keccak.RowCuts`. Each ends at cuts, at the calls of `clmul`, `memcpy` (through
the GOT) and `OnceLock::initialize`, or at the panics' calls.

Then each walk passes its check of `Keccak.RowStore`.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wrC3 := run code jt cuts rC3.i rC3.S
sym_walk wrS0 := run code jt cuts rS0.i rS0.S
sym_walk wrS1 := run code jt cuts rS1.i rS1.S
sym_walk wrS2 := run code jt cuts rS2.i rS2.S
sym_walk wrS3 := run code jt cuts rS3.i rS3.S
sym_walk wrS4 := run code jt cuts rS4.i rS4.S
sym_walk wrS5 := run code jt cuts rS5.i rS5.S
sym_walk wrS6 := run code jt cuts rS6.i rS6.S
sym_walk wrS7 := run code jt cuts rS7.i rS7.S
sym_walk wrS8 := run code jt cuts rS8.i rS8.S
sym_walk wrS9 := run code jt cuts rS9.i rS9.S
sym_walk wrS10 := run code jt cuts rS10.i rS10.S
sym_walk wrS11 := run code jt cuts rS11.i rS11.S
sym_walk wrS12 := run code jt cuts rS12.i rS12.S
sym_walk wrS13 := run code jt cuts rS13.i rS13.S
sym_walk wrS14 := run code jt cuts rS14.i rS14.S
sym_walk wrS15 := run code jt cuts rS15.i rS15.S
sym_walk wrS16 := run code jt cuts rS16.i rS16.S
sym_walk wrS17 := run code jt cuts rS17.i rS17.S
sym_walk wrS18 := run code jt cuts rS18.i rS18.S
sym_walk wrS19 := run code jt cuts rS19.i rS19.S
sym_walk wrS20 := run code jt cuts rS20.i rS20.S
sym_walk wrS21 := run code jt cuts rS21.i rS21.S
sym_walk wrS22 := run code jt cuts rS22.i rS22.S
sym_walk wrS23 := run code jt cuts rS23.i rS23.S
sym_walk wrS24 := run code jt cuts rS24.i rS24.S
sym_walk wrS25 := run code jt cuts rS25.i rS25.S
sym_walk wrS26 := run code jt cuts rS26.i rS26.S
sym_walk wrS27 := run code jt cuts rS27.i rS27.S
sym_walk wrS28 := run code jt cuts rS28.i rS28.S
sym_walk wrS29 := run code jt cuts rS29.i rS29.S
sym_walk wrS30 := run code jt cuts rS30.i rS30.S
sym_walk wrS31 := run code jt cuts rS31.i rS31.S
sym_walk wrS32 := run code jt cuts rS32.i rS32.S
sym_walk wrS33 := run code jt cuts rS33.i rS33.S

/-! ## The walks pass their checks, here because the kernel reads their states only in this module -/

theorem st_C3 : StChk rC3 rS0 c3T [] 0 [.var 1056] := ⟨_, wrC3, by decide +kernel⟩
theorem st_S0 : StChk rS0 rS1 [] (colL 1) 1 (stVs 1) := ⟨_, wrS0, by decide +kernel⟩
theorem st_S1 : StChk rS1 rS2 [] (colL 5) 5 (stVs 5) := ⟨_, wrS1, by decide +kernel⟩
theorem st_S2 : StChk rS2 rS3 [] (colL 9) 9 (stVs 9) := ⟨_, wrS2, by decide +kernel⟩
theorem st_S3 : StChk rS3 rS4 [] (colL 13) 13 (stVs 13) := ⟨_, wrS3, by decide +kernel⟩
theorem st_S4 : StChk rS4 rS5 [] (colL 17) 17 (stVs 17) := ⟨_, wrS4, by decide +kernel⟩
theorem st_S5 : StChk rS5 rS6 [] (colL 21) 21 (stVs 21) := ⟨_, wrS5, by decide +kernel⟩
theorem st_S6 : StChk rS6 rS7 [] (colL 25) 25 (stVs 25) := ⟨_, wrS6, by decide +kernel⟩
theorem st_S7 : StChk rS7 rS8 [] (colL 29) 29 (stVs 29) := ⟨_, wrS7, by decide +kernel⟩
theorem st_S8 : StChk rS8 rS9 [] (colL 33) 33 (stVs 33) := ⟨_, wrS8, by decide +kernel⟩
theorem st_S9 : StChk rS9 rS10 [] (colL 37) 37 (stVs 37) := ⟨_, wrS9, by decide +kernel⟩
theorem st_S10 : StChk rS10 rS11 [] (colL 41) 41 (stVs 41) := ⟨_, wrS10, by decide +kernel⟩
theorem st_S11 : StChk rS11 rS12 [] (colL 45) 45 (stVs 45) := ⟨_, wrS11, by decide +kernel⟩
theorem st_S12 : StChk rS12 rS13 [] (colL 49) 49 (stVs 49) := ⟨_, wrS12, by decide +kernel⟩
theorem st_S13 : StChk rS13 rS14 [] (colL 53) 53 (stVs 53) := ⟨_, wrS13, by decide +kernel⟩
theorem st_S14 : StChk rS14 rS15 [] (colL 57) 57 (stVs 57) := ⟨_, wrS14, by decide +kernel⟩
theorem st_S15 : StChk rS15 rS16 [] (colL 61) 61 (stVs 61) := ⟨_, wrS15, by decide +kernel⟩
theorem st_S16 : StChk rS16 rS17 [] (colL 65) 65 (stVs 65) := ⟨_, wrS16, by decide +kernel⟩
theorem st_S17 : StChk rS17 rS18 [] (colL 69) 69 (stVs 69) := ⟨_, wrS17, by decide +kernel⟩
theorem st_S18 : StChk rS18 rS19 [] (colL 73) 73 (stVs 73) := ⟨_, wrS18, by decide +kernel⟩
theorem st_S19 : StChk rS19 rS20 [] (colL 77) 77 (stVs 77) := ⟨_, wrS19, by decide +kernel⟩
theorem st_S20 : StChk rS20 rS21 [] (colL 81) 81 (stVs 81) := ⟨_, wrS20, by decide +kernel⟩
theorem st_S21 : StChk rS21 rS22 [] (colL 85) 85 (stVs 85) := ⟨_, wrS21, by decide +kernel⟩
theorem st_S22 : StChk rS22 rS23 [] (colL 89) 89 (stVs 89) := ⟨_, wrS22, by decide +kernel⟩
theorem st_S23 : StChk rS23 rS24 [] (colL 93) 93 (stVs 93) := ⟨_, wrS23, by decide +kernel⟩
theorem st_S24 : StChk rS24 rS25 [] (colL 97) 97 (stVs 97) := ⟨_, wrS24, by decide +kernel⟩
theorem st_S25 : StChk rS25 rS26 [] (colL 101) 101 (stVs 101) := ⟨_, wrS25, by decide +kernel⟩
theorem st_S26 : StChk rS26 rS27 [] (colL 105) 105 (stVs 105) := ⟨_, wrS26, by decide +kernel⟩
theorem st_S27 : StChk rS27 rS28 [] (colL 109) 109 (stVs 109) := ⟨_, wrS27, by decide +kernel⟩
theorem st_S28 : StChk rS28 rS29 [] (colL 113) 113 (stVs 113) := ⟨_, wrS28, by decide +kernel⟩
theorem st_S29 : StChk rS29 rS30 [] (colL 117) 117 (stVs 117) := ⟨_, wrS29, by decide +kernel⟩
theorem st_S30 : StChk rS30 rS31 [] (colL 121) 121 (stVs 121) := ⟨_, wrS30, by decide +kernel⟩
theorem st_S31 : StChk rS31 rS32 [] (colL 125) 125 (stVs 125) := ⟨_, wrS31, by decide +kernel⟩
theorem st_S32 : StChk rS32 rS33 [] (colL 129) 129 (stVs 129) := ⟨_, wrS32, by decide +kernel⟩
theorem st_S33 : LastChk rS33 := ⟨_, wrS33, by decide +kernel⟩

end

end ProverAsm.Layout.FillJob.Keccak
