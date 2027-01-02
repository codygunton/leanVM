module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.FoldCuts
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Kit
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.FoldCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer

/-!
# The position rounds of `prove_layer`: the walks of the fold of a pair of table entries (x86-64)

`foldTabs`: the terms of each cut's words, and at the end those of the new entry.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.KeccakGkr.RowsSums

set_option Elab.async false

sym_walk_shared w9096 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c9096P.i c9096P.S
sym_walk_shared w9108 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c9108.i c9108.S
sym_walk_shared w9122 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c9122.i c9122.S
sym_walk_shared w9155 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c9155.i c9155.S
sym_walk_shared w9169 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c9169.i c9169.S
sym_walk_shared w9195 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c9195.i c9195.S
sym_walk_shared w9219 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c9219.i c9219.S
sym_walk_shared w9243 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c9243.i c9243.S
sym_walk_shared w9263 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c9263.i c9263.S
sym_walk_shared w9299 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c9299.i c9299.S

public section

@[expose] section

/-- The edges of the code. -/
noncomputable def foldSteps : List TabStep := [
  (nm9108, mkσ c9108 w9096.S0, gs9108),
  (nm9122, mkσ c9122 w9108.S0, gs9122),
  (nm9155, mkσ c9155 w9122.S0, gs9155),
  (nm9169, mkσ c9169 w9155.S0, gs9169),
  (nm9195, mkσ c9195 w9169.S0, gs9195),
  (nm9219, mkσ c9219 w9195.S0, gs9219),
  (nm9243, mkσ c9243 w9219.S0, gs9243),
  (nm9263, mkσ c9263 w9243.S0, gs9263),
  (nm9299, mkσ c9299 w9263.S0, gs9299)]

noncomputable def e9096 : Tab := tabAt D foldSteps [] 0
noncomputable def e9108 : Tab := tabAt D foldSteps [] 1
noncomputable def e9122 : Tab := tabAt D foldSteps [] 2
noncomputable def e9155 : Tab := tabAt D foldSteps [] 3
noncomputable def e9169 : Tab := tabAt D foldSteps [] 4
noncomputable def e9195 : Tab := tabAt D foldSteps [] 5
noncomputable def e9219 : Tab := tabAt D foldSteps [] 6
noncomputable def e9243 : Tab := tabAt D foldSteps [] 7
noncomputable def e9263 : Tab := tabAt D foldSteps [] 8
noncomputable def e9299 : Tab := tabAt D foldSteps [] 9

/-- The terms of the new entry's words. -/
def outT (i : Nat) : List Term := (0, .v i) :: redT [9] [24 + i / 3] (i % 3)

/-- The new entry's ghosts have them. -/
def outOk (e : Tab) : Bool := (List.range 12).all fun i ↦ match look e (gr i) with
  | some l => sameT D l (outT i)
  | none => false

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Fold
