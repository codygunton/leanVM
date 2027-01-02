module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.PairCuts
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Kit
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.PairCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer

/-!
# The position rounds of `prove_layer`: the walks of a pair of table entries (x86-64)

`pairTabs`: the terms of each cut's words, and at the end those of the four sums.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Pair

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.KeccakGkr.RowsSums

set_option Elab.async false

sym_walk_shared w8408 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8408P.i c8408P.S
sym_walk_shared w8459 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8459.i c8459.S
sym_walk_shared w8486 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8486.i c8486.S
sym_walk_shared w8512 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8512.i c8512.S
sym_walk_shared w8536 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8536.i c8536.S
sym_walk_shared w8559 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8559.i c8559.S
sym_walk_shared w8582 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8582.i c8582.S
sym_walk_shared w8598 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8598.i c8598.S
sym_walk_shared w8621 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8621.i c8621.S
sym_walk_shared w8659 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8659.i c8659.S
sym_walk_shared w8699 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8699.i c8699.S
sym_walk_shared w8746 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8746.i c8746.S
sym_walk_shared w8773 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8773.i c8773.S
sym_walk_shared w8804 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8804.i c8804.S
sym_walk_shared w8845 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8845.i c8845.S
sym_walk_shared w8867 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8867.i c8867.S
sym_walk_shared w8901 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8901.i c8901.S
sym_walk_shared w8956 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8956.i c8956.S

public section

@[expose] section

/-- The edges of a pair's code. -/
noncomputable def pairSteps : List TabStep := [
  (nm8459, mkσ c8459 w8408.S0, gs8459),
  (nm8486, mkσ c8486 w8459.S0, gs8486),
  (nm8512, mkσ c8512 w8486.S0, gs8512),
  (nm8536, mkσ c8536 w8512.S0, gs8536),
  (nm8559, mkσ c8559 w8536.S0, gs8559),
  (nm8582, mkσ c8582 w8559.S0, gs8582),
  (nm8598, mkσ c8598 w8582.S0, gs8598),
  (nm8621, mkσ c8621 w8598.S0, gs8621),
  (nm8659, mkσ c8659 w8621.S0, gs8659),
  (nm8699, mkσ c8699 w8659.S0, gs8699),
  (nm8746, mkσ c8746 w8699.S0, gs8746),
  (nm8773, mkσ c8773 w8746.S0, gs8773),
  (nm8804, mkσ c8804 w8773.S0, gs8804),
  (nm8845, mkσ c8845 w8804.S0, gs8845),
  (nm8867, mkσ c8867 w8845.S0, gs8867),
  (nm8901, mkσ c8901 w8867.S0, gs8901),
  (nm8956, mkσ c8956 w8901.S0, gs8956)]

noncomputable def e8408 : Tab := tabAt D pairSteps [] 0
noncomputable def e8459 : Tab := tabAt D pairSteps [] 1
noncomputable def e8486 : Tab := tabAt D pairSteps [] 2
noncomputable def e8512 : Tab := tabAt D pairSteps [] 3
noncomputable def e8536 : Tab := tabAt D pairSteps [] 4
noncomputable def e8559 : Tab := tabAt D pairSteps [] 5
noncomputable def e8582 : Tab := tabAt D pairSteps [] 6
noncomputable def e8598 : Tab := tabAt D pairSteps [] 7
noncomputable def e8621 : Tab := tabAt D pairSteps [] 8
noncomputable def e8659 : Tab := tabAt D pairSteps [] 9
noncomputable def e8699 : Tab := tabAt D pairSteps [] 10
noncomputable def e8746 : Tab := tabAt D pairSteps [] 11
noncomputable def e8773 : Tab := tabAt D pairSteps [] 12
noncomputable def e8804 : Tab := tabAt D pairSteps [] 13
noncomputable def e8845 : Tab := tabAt D pairSteps [] 14
noncomputable def e8867 : Tab := tabAt D pairSteps [] 15
noncomputable def e8901 : Tab := tabAt D pairSteps [] 16
noncomputable def e8956 : Tab := tabAt D pairSteps [] 17

/-- The ghosts of the loop's head, and of its end, after a pair. -/
noncomputable def σN : List (Nat × Sym) := mkσG 54 c8408 w8956.S0
noncomputable def σE : List (Nat × Sym) := (55, .bin .add .W64 (.lit 192) (.var 55)) :: mkσG 54 c9020 w8956.S0

/-- The terms of the sums after a pair. -/
def sumT (i : Nat) : List Term :=
  (0, .v (60 + i)) :: match i / 3 with
  | 0 => redT [0] [24] (i % 3)
  | 1 => redT [0] [25] (i % 3) ++ redT [31] [24] (i % 3)
  | 2 => redT [0] [26] (i % 3) ++ redT [31] [25] (i % 3)
  | _ => redT [31] [26] (i % 3)

/-- The sums' words under the ghosts `σ`, with the terms `e`, are `sumT`. -/
def sumsOk (σ : List (Nat × Sym)) (e : Tab) : Bool :=
  (List.range 12).all fun i ↦ match nf (look e) (sv σ (160 + i)) with
    | some l => sameT D l (sumT i)
    | none => false

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Pair
