module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's cells: the walks

One walk from each cut (`Cuts.lean`), and its live leaves' checks, decided here
(`decide +kernel`): `wE` from the entry, `wN1` after the first `next`, `wM1` after `malloc(16)`,
`wP1` from the cells' block, `wL<j>` after `next` with `j` cells, `wF` before `free` of the cells'
block, `wC<n>` with all `n`, `wR<n>` after `malloc(16 n)`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wE := run code jt [6826] entry.i entry.S
sym_walk wN1 := run code jt [10534, 7535] n1.i n1.S
sym_walk wM1 := run code jt [10701, p1.i] mret1.i mret1.S
sym_walk wP1 := run code jt [] p1.i p1.S
sym_walk wL1 := run code jt [7535, 6813, 10546] (loopCut 1).i (loopCut 1).S
sym_walk wL2 := run code jt [7535, 6813, 10546] (loopCut 2).i (loopCut 2).S
sym_walk wL3 := run code jt [7535, 6813, 10546] (loopCut 3).i (loopCut 3).S
sym_walk wF := run code jt [] frCut.i frCut.S
sym_walk wC2 := run code jt [9713] (c2 2).i (c2 2).S
sym_walk wC3 := run code jt [9713] (c2 3).i (c2 3).S
sym_walk wR2 := run code jt [10709, 7823] (mret2 2).i (mret2 2).S
sym_walk wR3 := run code jt [10709, 7823] (mret2 3).i (mret2 3).S

public section

theorem chk_e : chkE wE.S1 = true := by decide +kernel
theorem chk_n1 : chkN1 wN1.S2 = true := by decide +kernel
theorem chk_m1 : chkM1 wM1.S0 = true := by decide +kernel
theorem chk_p1 : chkP1 wP1.S0 = true := by decide +kernel
theorem chk_l1e : chkLe 1 wL1.S0 = true := by decide +kernel
theorem chk_l1n : chkLn 1 wL1.S1 = true := by decide +kernel
theorem chk_l2e : chkLe 2 wL2.S0 = true := by decide +kernel
theorem chk_l2c : chkLc 2 wL2.S0 = true := by decide +kernel
theorem chk_l2n : chkLn 2 wL2.S1 = true := by decide +kernel
theorem chk_l3e : chkLe 3 wL3.S0 = true := by decide +kernel
theorem chk_l3c : chkLc 3 wL3.S0 = true := by decide +kernel
theorem chk_f : chkF wF.S0 = true := by decide +kernel
theorem chk_c2 : chkC 2 wC2.S1 = true := by decide +kernel
theorem chk_c3 : chkC 3 wC3.S1 = true := by decide +kernel
theorem chk_r2 : chkR 2 wR2.S0 = true := by decide +kernel
theorem chk_r3 : chkR 3 wR3.S0 = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells
