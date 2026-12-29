module

public import ProverAsm.Layout.FillJob.Keccak.BlockWalksKDefs
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the walks of the groups 4 to 7

One walk from each group's cuts `cGr q`, `cM1 q` and `cA q`, their edges (`edge_A_B_j`) and the checks of their leaves
(`Keccak.BlockWalksKDefs`), in the module of the walks, so the kernel reads the walks' states from this module.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf svKeep svIs)

set_option Elab.async false

@[expose] public section

sym_walk wGr4 := run code jt cuts (cGr 4).i (cGr 4).S
sym_walk wM1_4 := run code jt cuts (cM1 4).i (cM1 4).S
sym_walk wA4 := run code jt cuts (cA 4).i (cA 4).S
sym_walk wGr5 := run code jt cuts (cGr 5).i (cGr 5).S
sym_walk wM1_5 := run code jt cuts (cM1 5).i (cM1 5).S
sym_walk wA5 := run code jt cuts (cA 5).i (cA 5).S
sym_walk wGr6 := run code jt cuts (cGr 6).i (cGr 6).S
sym_walk wM1_6 := run code jt cuts (cM1 6).i (cM1 6).S
sym_walk wA6 := run code jt cuts (cA 6).i (cA 6).S
sym_walk wGr7 := run code jt cuts (cGr 7).i (cGr 7).S
sym_walk wM1_7 := run code jt cuts (cM1 7).i (cM1 7).S
sym_walk wA7 := run code jt cuts (cA 7).i (cA 7).S

theorem edge_cM1_4_cP4_0 : edgeOk2 (kσ (cM1 4) (cP 4) wM1_4.S0) (cM1 4) (cP 4) (pOf edgeCap (cM1 4)
    (cP 4)) wM1_4.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_cM1_5_cP5_0 : edgeOk2 (kσ (cM1 5) (cP 5) wM1_5.S0) (cM1 5) (cP 5) (pOf edgeCap (cM1 5)
    (cP 5)) wM1_5.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_cM1_6_cP6_0 : edgeOk2 (kσ (cM1 6) (cP 6) wM1_6.S0) (cM1 6) (cP 6) (pOf edgeCap (cM1 6)
    (cP 6)) wM1_6.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_cM1_7_cP7_0 : edgeOk2 (kσ (cM1 7) (cP 7) wM1_7.S0) (cM1 7) (cP 7) (pOf edgeCap (cM1 7)
    (cP 7)) wM1_7.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

theorem chk_cGr4 : ∀ lv, run code jt cuts (cGr 4).i (cGr 4).S = some lv → GrOk 4 lv = true := by
  intro lv h
  rw [wGr4] at h
  cases h
  decide +kernel
theorem chk_cGr5 : ∀ lv, run code jt cuts (cGr 5).i (cGr 5).S = some lv → GrOk 5 lv = true := by
  intro lv h
  rw [wGr5] at h
  cases h
  decide +kernel
theorem chk_cGr6 : ∀ lv, run code jt cuts (cGr 6).i (cGr 6).S = some lv → GrOk 6 lv = true := by
  intro lv h
  rw [wGr6] at h
  cases h
  decide +kernel
theorem chk_cGr7 : ∀ lv, run code jt cuts (cGr 7).i (cGr 7).S = some lv → GrOk 7 lv = true := by
  intro lv h
  rw [wGr7] at h
  cases h
  decide +kernel
theorem chk_cM14 : ∀ lv, run code jt cuts (cM1 4).i (cM1 4).S = some lv → M1Ok 4 lv = true := by
  intro lv h
  rw [wM1_4] at h
  cases h
  decide +kernel
theorem chk_cA4 : ∀ lv, run code jt cuts (cA 4).i (cA 4).S = some lv → AOk 4 lv = true := by
  intro lv h
  rw [wA4] at h
  cases h
  exact chkA_of_F (by decide +kernel)
theorem chk_cM15 : ∀ lv, run code jt cuts (cM1 5).i (cM1 5).S = some lv → M1Ok 5 lv = true := by
  intro lv h
  rw [wM1_5] at h
  cases h
  decide +kernel
theorem chk_cA5 : ∀ lv, run code jt cuts (cA 5).i (cA 5).S = some lv → AOk 5 lv = true := by
  intro lv h
  rw [wA5] at h
  cases h
  exact chkA_of_F (by decide +kernel)
theorem chk_cM16 : ∀ lv, run code jt cuts (cM1 6).i (cM1 6).S = some lv → M1Ok 6 lv = true := by
  intro lv h
  rw [wM1_6] at h
  cases h
  decide +kernel
theorem chk_cA6 : ∀ lv, run code jt cuts (cA 6).i (cA 6).S = some lv → AOk 6 lv = true := by
  intro lv h
  rw [wA6] at h
  cases h
  exact chkA_of_F (by decide +kernel)
theorem chk_cM17 : ∀ lv, run code jt cuts (cM1 7).i (cM1 7).S = some lv → M1Ok 7 lv = true := by
  intro lv h
  rw [wM1_7] at h
  cases h
  decide +kernel
theorem chk_cA7 : ∀ lv, run code jt cuts (cA 7).i (cA 7).S = some lv → AOk 7 lv = true := by
  intro lv h
  rw [wA7] at h
  cases h
  exact chkA_of_F (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
