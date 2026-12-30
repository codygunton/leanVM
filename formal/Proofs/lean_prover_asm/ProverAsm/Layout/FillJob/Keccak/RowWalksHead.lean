module

public import ProverAsm.Layout.FillJob.Keccak.RowHead
public import ProverAsm.Layout.FillJob.Keccak.RowSeg
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the head and the row's 13 `g_at`s

One walk from each of these cuts of `Keccak.RowCuts`. Each ends at cuts, at the calls of `clmul`, `memcpy` (through
the GOT) and `OnceLock::initialize`, or at the panics' calls.

Then the head's edges and lookup 11's, each a leaf at a cut (`edge_A_B_j`, `j` the leaf's state), under the ghosts
`kσ`
gives, in the fast form (`edgeOk2_of_edgeOkF`), and the checks of lookup `i`'s walks, `i < 11` (`hd_G`, `hd_M`,
`hd_Z`),
and of `clmul`'s calls (`hd_T`).
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wcW := run code jt cuts cW.i cW.S
sym_walk wrO := run code jt cuts rO.i rO.S
sym_walk wrG0 := run code jt cuts rG0.i rG0.S
sym_walk wrT0 := run code jt cuts rT0.i rT0.S
sym_walk wrM0 := run code jt cuts rM0.i rM0.S
sym_walk wrZ0 := run code jt cuts rZ0.i rZ0.S
sym_walk wrG1 := run code jt cuts rG1.i rG1.S
sym_walk wrT1 := run code jt cuts rT1.i rT1.S
sym_walk wrM1 := run code jt cuts rM1.i rM1.S
sym_walk wrZ1 := run code jt cuts rZ1.i rZ1.S
sym_walk wrG2 := run code jt cuts rG2.i rG2.S
sym_walk wrT2 := run code jt cuts rT2.i rT2.S
sym_walk wrM2 := run code jt cuts rM2.i rM2.S
sym_walk wrZ2 := run code jt cuts rZ2.i rZ2.S
sym_walk wrG3 := run code jt cuts rG3.i rG3.S
sym_walk wrT3 := run code jt cuts rT3.i rT3.S
sym_walk wrM3 := run code jt cuts rM3.i rM3.S
sym_walk wrZ3 := run code jt cuts rZ3.i rZ3.S
sym_walk wrG4 := run code jt cuts rG4.i rG4.S
sym_walk wrT4 := run code jt cuts rT4.i rT4.S
sym_walk wrM4 := run code jt cuts rM4.i rM4.S
sym_walk wrZ4 := run code jt cuts rZ4.i rZ4.S
sym_walk wrG5 := run code jt cuts rG5.i rG5.S
sym_walk wrT5 := run code jt cuts rT5.i rT5.S
sym_walk wrM5 := run code jt cuts rM5.i rM5.S
sym_walk wrZ5 := run code jt cuts rZ5.i rZ5.S
sym_walk wrG6 := run code jt cuts rG6.i rG6.S
sym_walk wrT6 := run code jt cuts rT6.i rT6.S
sym_walk wrM6 := run code jt cuts rM6.i rM6.S
sym_walk wrZ6 := run code jt cuts rZ6.i rZ6.S
sym_walk wrG7 := run code jt cuts rG7.i rG7.S
sym_walk wrT7 := run code jt cuts rT7.i rT7.S
sym_walk wrM7 := run code jt cuts rM7.i rM7.S
sym_walk wrZ7 := run code jt cuts rZ7.i rZ7.S
sym_walk wrG8 := run code jt cuts rG8.i rG8.S
sym_walk wrT8 := run code jt cuts rT8.i rT8.S
sym_walk wrM8 := run code jt cuts rM8.i rM8.S
sym_walk wrZ8 := run code jt cuts rZ8.i rZ8.S
sym_walk wrG9 := run code jt cuts rG9.i rG9.S
sym_walk wrT9 := run code jt cuts rT9.i rT9.S
sym_walk wrM9 := run code jt cuts rM9.i rM9.S
sym_walk wrZ9 := run code jt cuts rZ9.i rZ9.S
sym_walk wrG10 := run code jt cuts rG10.i rG10.S
sym_walk wrT10 := run code jt cuts rT10.i rT10.S
sym_walk wrM10 := run code jt cuts rM10.i rM10.S
sym_walk wrZ10 := run code jt cuts rZ10.i rZ10.S
sym_walk wrG11 := run code jt cuts rG11.i rG11.S
sym_walk wrT11 := run code jt cuts rT11.i rT11.S
sym_walk wrM11 := run code jt cuts rM11.i rM11.S
sym_walk wrZ11 := run code jt cuts rZ11.i rZ11.S
sym_walk wrG12 := run code jt cuts rG12.i rG12.S
sym_walk wrT12 := run code jt cuts rT12.i rT12.S
sym_walk wrM12 := run code jt cuts rM12.i rM12.S
sym_walk wrZ12 := run code jt cuts rZ12.i rZ12.S

/-! ## The walks pass their checks -/

theorem sg_G11 : SegChk rG11 rWin [] (headT 11) winT0 (Ph.G.res (.gw 11)) noK okT := .nil wrG11 (by decide +kernel)
theorem sg_M11 : SegChk rM11 rWin [] (headT 11) winT0 (Ph.M.res (.gw 11)) noK okT := .nil wrM11 (by decide +kernel)
theorem sg_Z11 : SegChk rZ11 rWin [] (headT 11) winT0 (Ph.Z.res (.gw 11)) noK okT := .nil wrZ11 (by decide +kernel)
theorem hd_T12 : CmChk rT12 rM12 (lastT2 ++ ioT) := ⟨_, wrT12, by decide +kernel⟩
theorem cp_G12 : CpChk rG12 rC3 [] (lastT ++ ioT) c3T (Ph.G.res (.gw 12)) zK okT 1936 2944 61 1242 :=
  .nil wrG12 (by decide +kernel)
theorem cp_M12 : CpChk rM12 rC3 [] (lastT2 ++ ioT) c3T (Ph.M.res (.gw 12)) zK okT 1936 2944 61 1242 :=
  .nil wrM12 (by decide +kernel)
theorem cp_Z12 : CpChk rZ12 rC3 [] (lastT2 ++ ioT) c3T (Ph.Z.res (.gw 12)) zK okT 1936 2944 61 1242 :=
  .nil wrZ12 (by decide +kernel)
theorem hd_cW : HdChk := ⟨_, wcW, by decide +kernel⟩
theorem hd_O : OpenChk := ⟨_, wrO, by decide +kernel⟩
theorem hd_G0 : HeadChk rG0 0 .G := ⟨_, wrG0, by decide +kernel⟩
theorem hd_M0 : HeadChk rM0 0 .M := ⟨_, wrM0, by decide +kernel⟩
theorem hd_Z0 : HeadChk rZ0 0 .Z := ⟨_, wrZ0, by decide +kernel⟩
theorem hd_G1 : HeadChk rG1 1 .G := ⟨_, wrG1, by decide +kernel⟩
theorem hd_M1 : HeadChk rM1 1 .M := ⟨_, wrM1, by decide +kernel⟩
theorem hd_Z1 : HeadChk rZ1 1 .Z := ⟨_, wrZ1, by decide +kernel⟩
theorem hd_G2 : HeadChk rG2 2 .G := ⟨_, wrG2, by decide +kernel⟩
theorem hd_M2 : HeadChk rM2 2 .M := ⟨_, wrM2, by decide +kernel⟩
theorem hd_Z2 : HeadChk rZ2 2 .Z := ⟨_, wrZ2, by decide +kernel⟩
theorem hd_G3 : HeadChk rG3 3 .G := ⟨_, wrG3, by decide +kernel⟩
theorem hd_M3 : HeadChk rM3 3 .M := ⟨_, wrM3, by decide +kernel⟩
theorem hd_Z3 : HeadChk rZ3 3 .Z := ⟨_, wrZ3, by decide +kernel⟩
theorem hd_G4 : HeadChk rG4 4 .G := ⟨_, wrG4, by decide +kernel⟩
theorem hd_M4 : HeadChk rM4 4 .M := ⟨_, wrM4, by decide +kernel⟩
theorem hd_Z4 : HeadChk rZ4 4 .Z := ⟨_, wrZ4, by decide +kernel⟩
theorem hd_G5 : HeadChk rG5 5 .G := ⟨_, wrG5, by decide +kernel⟩
theorem hd_M5 : HeadChk rM5 5 .M := ⟨_, wrM5, by decide +kernel⟩
theorem hd_Z5 : HeadChk rZ5 5 .Z := ⟨_, wrZ5, by decide +kernel⟩
theorem hd_G6 : HeadChk rG6 6 .G := ⟨_, wrG6, by decide +kernel⟩
theorem hd_M6 : HeadChk rM6 6 .M := ⟨_, wrM6, by decide +kernel⟩
theorem hd_Z6 : HeadChk rZ6 6 .Z := ⟨_, wrZ6, by decide +kernel⟩
theorem hd_G7 : HeadChk rG7 7 .G := ⟨_, wrG7, by decide +kernel⟩
theorem hd_M7 : HeadChk rM7 7 .M := ⟨_, wrM7, by decide +kernel⟩
theorem hd_Z7 : HeadChk rZ7 7 .Z := ⟨_, wrZ7, by decide +kernel⟩
theorem hd_G8 : HeadChk rG8 8 .G := ⟨_, wrG8, by decide +kernel⟩
theorem hd_M8 : HeadChk rM8 8 .M := ⟨_, wrM8, by decide +kernel⟩
theorem hd_Z8 : HeadChk rZ8 8 .Z := ⟨_, wrZ8, by decide +kernel⟩
theorem hd_G9 : HeadChk rG9 9 .G := ⟨_, wrG9, by decide +kernel⟩
theorem hd_M9 : HeadChk rM9 9 .M := ⟨_, wrM9, by decide +kernel⟩
theorem hd_Z9 : HeadChk rZ9 9 .Z := ⟨_, wrZ9, by decide +kernel⟩
theorem hd_G10 : HeadChk rG10 10 .G := ⟨_, wrG10, by decide +kernel⟩
theorem hd_M10 : HeadChk rM10 10 .M := ⟨_, wrM10, by decide +kernel⟩
theorem hd_Z10 : HeadChk rZ10 10 .Z := ⟨_, wrZ10, by decide +kernel⟩
theorem hd_T0 : CmChk rT0 rM0 (headT 0) := ⟨_, wrT0, by decide +kernel⟩
theorem hd_T1 : CmChk rT1 rM1 (headT 1) := ⟨_, wrT1, by decide +kernel⟩
theorem hd_T2 : CmChk rT2 rM2 (headT 2) := ⟨_, wrT2, by decide +kernel⟩
theorem hd_T3 : CmChk rT3 rM3 (headT 3) := ⟨_, wrT3, by decide +kernel⟩
theorem hd_T4 : CmChk rT4 rM4 (headT 4) := ⟨_, wrT4, by decide +kernel⟩
theorem hd_T5 : CmChk rT5 rM5 (headT 5) := ⟨_, wrT5, by decide +kernel⟩
theorem hd_T6 : CmChk rT6 rM6 (headT 6) := ⟨_, wrT6, by decide +kernel⟩
theorem hd_T7 : CmChk rT7 rM7 (headT 7) := ⟨_, wrT7, by decide +kernel⟩
theorem hd_T8 : CmChk rT8 rM8 (headT 8) := ⟨_, wrT8, by decide +kernel⟩
theorem hd_T9 : CmChk rT9 rM9 (headT 9) := ⟨_, wrT9, by decide +kernel⟩
theorem hd_T10 : CmChk rT10 rM10 (headT 10) := ⟨_, wrT10, by decide +kernel⟩
theorem hd_T11 : CmChk rT11 rM11 (headT 11) := ⟨_, wrT11, by decide +kernel⟩

end

end ProverAsm.Layout.FillJob.Keccak
