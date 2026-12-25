module

public import ProverAsm.Bus.X64.Table.F.CutsG
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Bus.X64.Table.WalkOk
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Table.F.CutsG
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# `table_sumcheck::prove`, phase `F`: the walks of the prologue and of `lin`'s collect

One walk from each cut of `F/Cuts` (the tables' head once per table, `thS`).
-/

namespace ProverAsm.Bus.X64.Table.F

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.TableSumcheckProve

set_option Elab.async false

@[expose] public section

sym_walk wFr := run code jumpTargets stops fr.i fr.S
sym_walk wPm := run code jumpTargets stops pm.i pm.S
sym_walk wTh0 := run code jumpTargets stops th.i (thS 0)
sym_walk wTh1 := run code jumpTargets stops th.i (thS 1)
sym_walk wTh2 := run code jumpTargets stops th.i (thS 2)
sym_walk wTh3 := run code jumpTargets stops th.i (thS 3)
sym_walk wTh4 := run code jumpTargets stops th.i (thS 4)
sym_walk wTh5 := run code jumpTargets stops th.i (thS 5)
sym_walk wH1 := run code jumpTargets stops h1.i h1.S
sym_walk wB1 := run code jumpTargets stops b1.i b1.S
sym_walk wP1 := run code jumpTargets stops p1.i p1.S
sym_walk wK1 := run code jumpTargets stops k1.i k1.S
sym_walk wH2 := run code jumpTargets stops h2.i h2.S
sym_walk wB2 := run code jumpTargets stops b2.i b2.S
sym_walk wR2 := run code jumpTargets stops r2.i r2.S
sym_walk wS2 := run code jumpTargets stops s2.i s2.S

/-! ## The leaves -/

theorem okFr : walkOk calleeF stops fr [pm] (run code jumpTargets stops fr.i fr.S) = true := by
  rw [wFr]; decide +kernel
theorem okPm : walkOk calleeF stops pm [th] (run code jumpTargets stops pm.i pm.S) = true := by
  rw [wPm]; decide +kernel
/-- The first table's edge: its input at the inputs' base, which `σOf` reads as the inputs' region's
ghost (4) where the word at 320 holds the pointer. -/
def σTh0 : List (Nat × Sym) := (33, .ptr 1 0) :: (σOf [] th h1 wTh0.S0).filter (·.1 != 33)

theorem okTh0 : edgeOk2 σTh0 th h1 (pOf σTh0 [] th h1) wTh0.S0 (limOf wTh0.S0) = true := by decide +kernel
theorem okTh1 : walkOk calleeF stops th [h1] (run code jumpTargets stops th.i (thS 1)) = true := by
  rw [wTh1]; decide +kernel
theorem okTh2 : walkOk calleeF stops th [h1] (run code jumpTargets stops th.i (thS 2)) = true := by
  rw [wTh2]; decide +kernel
theorem okTh3 : walkOk calleeF stops th [h1] (run code jumpTargets stops th.i (thS 3)) = true := by
  rw [wTh3]; decide +kernel
theorem okTh4 : walkOk calleeF stops th [h1] (run code jumpTargets stops th.i (thS 4)) = true := by
  rw [wTh4]; decide +kernel
theorem okTh5 : walkOk calleeF stops th [h1] (run code jumpTargets stops th.i (thS 5)) = true := by
  rw [wTh5]; decide +kernel
theorem okH1 : walkOk calleeF stops h1 [ez, eh, b1] (run code jumpTargets stops h1.i h1.S) = true := by
  rw [wH1]; decide +kernel
theorem okB1 : walkOk calleeF stops b1 [h1, p1] (run code jumpTargets stops b1.i b1.S) = true := by
  rw [wB1]; decide +kernel
theorem okP1 : walkOk calleeF stops p1 [k1] (run code jumpTargets stops p1.i p1.S) = true := by
  rw [wP1]; decide +kernel
theorem okK1 : walkOk calleeF stops k1 [h2] (run code jumpTargets stops k1.i k1.S) = true := by
  rw [wK1]; decide +kernel
theorem okH2 : walkOk calleeF stops h2 [ez, eh, b2] (run code jumpTargets stops h2.i h2.S) = true := by
  rw [wH2]; decide +kernel
theorem okB2 : walkOk calleeF stops b2 [h2, s2, r2] (run code jumpTargets stops b2.i b2.S) = true := by
  rw [wB2]; decide +kernel
theorem okR2 : walkOk calleeF stops r2 [s2] (run code jumpTargets stops r2.i r2.S) = true := by
  rw [wR2]; decide +kernel
theorem okS2 : walkOk calleeF stops s2 [h2] (run code jumpTargets stops s2.i s2.S) = true := by
  rw [wS2]; decide +kernel

end

end ProverAsm.Bus.X64.Table.F
