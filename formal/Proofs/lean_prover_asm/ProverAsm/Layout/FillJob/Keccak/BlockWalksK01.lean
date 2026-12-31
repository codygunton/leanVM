module

public import ProverAsm.Layout.FillJob.Keccak.BlockWalksKDefs
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the walks of the groups 0 to 3

One walk from each group's cuts `cGr q`, `cM1 q` and `cA q`, their edges (`edge_A_B_j`) and the checks of their leaves
(`Keccak.BlockWalksKDefs`), in the module of the walks, so the kernel reads the walks' states from this module.

Part 2 of 2 of `ProverAsm.Layout.FillJob.Keccak.BlockWalksK0`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.BlockWalksK0` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf svKeep svIs)

set_option Elab.async false

@[expose] public section

sym_walk wGr2 := run code jt cuts (cGr 2).i (cGr 2).S
sym_walk wM1_2 := run code jt cuts (cM1 2).i (cM1 2).S
sym_walk wA2 := run code jt cuts (cA 2).i (cA 2).S
sym_walk wGr3 := run code jt cuts (cGr 3).i (cGr 3).S
sym_walk wM1_3 := run code jt cuts (cM1 3).i (cM1 3).S
sym_walk wA3 := run code jt cuts (cA 3).i (cA 3).S
theorem edge_cM1_2_cP2_0 : edgeOk2 (kσ (cM1 2) (cP 2) wM1_2.S0) (cM1 2) (cP 2) (pOf edgeCap (cM1 2)
    (cP 2)) wM1_2.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_cM1_3_cP3_0 : edgeOk2 (kσ (cM1 3) (cP 3) wM1_3.S0) (cM1 3) (cP 3) (pOf edgeCap (cM1 3)
    (cP 3)) wM1_3.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem chk_cGr2 : ∀ lv, run code jt cuts (cGr 2).i (cGr 2).S = some lv → GrOk 2 lv = true := by
  intro lv h
  rw [wGr2] at h
  cases h
  decide +kernel
theorem chk_cGr3 : ∀ lv, run code jt cuts (cGr 3).i (cGr 3).S = some lv → GrOk 3 lv = true := by
  intro lv h
  rw [wGr3] at h
  cases h
  decide +kernel
theorem chk_cM12 : ∀ lv, run code jt cuts (cM1 2).i (cM1 2).S = some lv → M1Ok 2 lv = true := by
  intro lv h
  rw [wM1_2] at h
  cases h
  decide +kernel
theorem chk_cA2 : ∀ lv, run code jt cuts (cA 2).i (cA 2).S = some lv → AOk 2 lv = true := by
  intro lv h
  rw [wA2] at h
  cases h
  exact chkA_of_F (by decide +kernel)
theorem chk_cM13 : ∀ lv, run code jt cuts (cM1 3).i (cM1 3).S = some lv → M1Ok 3 lv = true := by
  intro lv h
  rw [wM1_3] at h
  cases h
  decide +kernel
theorem chk_cA3 : ∀ lv, run code jt cuts (cA 3).i (cA 3).S = some lv → AOk 3 lv = true := by
  intro lv h
  rw [wA3] at h
  cases h
  exact chkA_of_F (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
