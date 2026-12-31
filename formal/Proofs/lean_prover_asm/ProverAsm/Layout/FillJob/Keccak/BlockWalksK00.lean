module

public import ProverAsm.Layout.FillJob.Keccak.BlockWalksKDefs
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the walks of the groups 0 to 3

One walk from each group's cuts `cGr q`, `cM1 q` and `cA q`, their edges (`edge_A_B_j`) and the checks of their leaves
(`Keccak.BlockWalksKDefs`), in the module of the walks, so the kernel reads the walks' states from this module.

Part 1 of 2 of `ProverAsm.Layout.FillJob.Keccak.BlockWalksK0`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.BlockWalksK0` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf svKeep svIs)

set_option Elab.async false

@[expose] public section

sym_walk wGr0 := run code jt cuts (cGr 0).i (cGr 0).S
sym_walk wM1_0 := run code jt cuts (cM1 0).i (cM1 0).S
sym_walk wA0 := run code jt cuts (cA 0).i (cA 0).S
sym_walk wGr1 := run code jt cuts (cGr 1).i (cGr 1).S
sym_walk wM1_1 := run code jt cuts (cM1 1).i (cM1 1).S
sym_walk wA1 := run code jt cuts (cA 1).i (cA 1).S
theorem edge_cM1_0_cP0_0 : edgeOk2 (kσ (cM1 0) (cP 0) wM1_0.S0) (cM1 0) (cP 0) (pOf edgeCap (cM1 0)
    (cP 0)) wM1_0.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_cM1_1_cP1_0 : edgeOk2 (kσ (cM1 1) (cP 1) wM1_1.S0) (cM1 1) (cP 1) (pOf edgeCap (cM1 1)
    (cP 1)) wM1_1.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem chk_cGr0 : ∀ lv, run code jt cuts (cGr 0).i (cGr 0).S = some lv → GrOk 0 lv = true := by
  intro lv h
  rw [wGr0] at h
  cases h
  decide +kernel
theorem chk_cGr1 : ∀ lv, run code jt cuts (cGr 1).i (cGr 1).S = some lv → GrOk 1 lv = true := by
  intro lv h
  rw [wGr1] at h
  cases h
  decide +kernel
theorem chk_cM10 : ∀ lv, run code jt cuts (cM1 0).i (cM1 0).S = some lv → M1Ok 0 lv = true := by
  intro lv h
  rw [wM1_0] at h
  cases h
  decide +kernel
theorem chk_cA0 : ∀ lv, run code jt cuts (cA 0).i (cA 0).S = some lv → AOk 0 lv = true := by
  intro lv h
  rw [wA0] at h
  cases h
  exact chkA_of_F (by decide +kernel)
theorem chk_cM11 : ∀ lv, run code jt cuts (cM1 1).i (cM1 1).S = some lv → M1Ok 1 lv = true := by
  intro lv h
  rw [wM1_1] at h
  cases h
  decide +kernel
theorem chk_cA1 : ∀ lv, run code jt cuts (cA 1).i (cA 1).S = some lv → AOk 1 lv = true := by
  intro lv h
  rw [wA1] at h
  cases h
  exact chkA_of_F (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
