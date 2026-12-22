module

public import ProverAsm.Whir.X64.Ring.LoopCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.Ring.LoopCuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked

/-!
# The coordinate weights' walks and their setup edges

The walks from the loops' cuts (`LoopCuts`), and the checks of the edges from the challenges' copy (`cA`) to the
tables' loads (`cL`), the tables placed by their labels' aliases, and from there to the first weight's head (`hO`,
`w = 0`), `.LCPI648_1`'s words loaded into XMM1.
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked

set_option Elab.async false

@[expose] public section

sym_walk wA := run code jtL cutsL cA.i cA.S
sym_walk wL := run code jtL cutsL cL.i cL.S

/-- The tables' ghosts at `cL`: their labels. -/
def σL : List (Nat × Sym) := [(110, .label tabA), (111, .label tabB)]

/-- `w = 0` and `.LCPI648_1`'s words at `hO`. -/
def σO : List (Nat × Sym) := [(112, .lit 0), (113, .load 7 0 8), (114, .load 7 8 8)]

/-- **To the tables' loads**: no write, the tables new. -/
theorem wA_ok : edgeOk2 σL cA cL 6 wA.S0 [] = true ∧ cA.dirty.all (covered σL [] cA cL) = true ∧
    writesWithin wA.S0 [] = true := by
  decide +kernel

/-- **To the first weight's head**: no write, `w = 0`. -/
theorem wL_ok : edgeOk2 σO cL hO 8 wL.S0 [] = true ∧ cL.dirty.all (covered σO [] cL hO) = true ∧
    writesWithin wL.S0 [] = true := by
  decide +kernel

end

end ProverAsm.Whir.X64.Ring
