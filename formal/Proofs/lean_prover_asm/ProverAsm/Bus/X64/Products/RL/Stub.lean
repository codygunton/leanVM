module

public import ProverAsm.Bus.X64.Products.CH.Cuts
public import ProverAsm.Bus.X64.Products.RL.Cuts
public import ProverAsm.Bus.X64.Products.Ghosts
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.Ghosts
public meta import ProverAsm.Bus.X64.Products.CH.Cuts
public meta import ProverAsm.Bus.X64.Products.RL.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `RL`'s stub in `CH` (`.LBB384_1034`), its walks and its edges

The point extended by the round point out of line (`RL.rv1034`, `rt1034`, `mc1034`, directives
8643 to 8662): a walk from each cut (`RL.stubStops`), and the edges from `mc1034` back to `CH`'s
`ch368` (RBX the round point's block, R12 the point's length) and `ch369` (R12).
-/

namespace ProverAsm.Bus.X64.Products.RL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

/-- The ranges the stub's leaves write: the local area, its return slot, `ps`. -/
def stubLims : List (Nat × Nat × Nat) := [(8, 0, 3072), (9, 0, 8), (own 0, 0, 288), (own 1, 0, 48)]

sym_walk wkRv1034 := run code jumpTargets stubStops rv1034.i rv1034.S
sym_walk wkRt1034 := run code jumpTargets stubStops rt1034.i rt1034.S
sym_walk wkMc1034 := run code jumpTargets stubStops mc1034.i mc1034.S

/-- Back at `CH`'s `.LBB384_368`: the round point's block to free. -/
theorem okMcCh368 :
    edgeOk2 (srcσ wkMc1034.S0 [(150, .reg .rbx), (151, .reg .r12)]) mc1034 ch368 24 wkMc1034.S0
      stubLims = true := by
  heavy_decide

/-- Back at `CH`'s `.LBB384_369`: no block to free. -/
theorem okMcCh369 :
    edgeOk2 (srcσ wkMc1034.S1 [(151, .reg .r12)]) mc1034 ch369 24 wkMc1034.S1 stubLims = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Products.RL
