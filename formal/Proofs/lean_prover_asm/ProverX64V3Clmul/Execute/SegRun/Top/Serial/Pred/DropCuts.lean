module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Base
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Base
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): the drop of the prediction (1545 to 1589), its templates and walks

At `DropPred` (1545) the prediction's three `Vec`s are at `R + 328` (iteration 2's cursors), `R + 360` (their steps)
and `R + 384` (the arguments); each is freed when its capacity is not `0`; then `continue 'loops` (1589).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

@[expose] public section

/-- The three `Vec`s' capacities and pointers (207, 208; 211, 212; 214, 215), `frame1`'s flag (205) and pointer (206). -/
def dropW : List Write :=
  [⟨0, 336, 8, .var 207⟩, ⟨0, 344, 8, .var 208⟩, ⟨0, 368, 8, .var 211⟩, ⟨0, 376, 8, .var 212⟩,
    ⟨0, 392, 8, .var 214⟩, ⟨0, 400, 8, .var 215⟩, ⟨0, 15, 1, .var 205⟩, ⟨0, 56, 8, .var 206⟩]

/-- The drop (1545), after each `free` (1551, 1563, 1573), and where the arguments' test starts (1564); R12 `frame1`'s
pointer from 1563 on. -/
def dr0 : Cut2 := sc 1545 [] dropW (ret := 1551)
def dr1 : Cut2 := sc 1551 [] dropW (ret := 1563)
def dr2 : Cut2 := sc 1563 [(.r12, .var 206)] dropW
def dr2b : Cut2 := sc 1564 [(.r12, .var 206)] dropW (ret := 1573)
def dr3 : Cut2 := sc 1573 [(.r12, .var 206)] dropW

/-- `continue 'loops` (1589). -/
def dr4 : Cut2 := sc 1589 [(.r12, .var 206)] dropW

/-- The drop's cuts. -/
def dropStops : List Nat := [1545, 1551, 1563, 1564, 1573, 1589]

end

set_option Elab.async false

sym_walk wDr0 := run code jt dropStops dr0.i dr0.S
sym_walk wDr1 := run code jt dropStops dr1.i dr1.S
sym_walk wDr2 := run code jt dropStops dr2.i dr2.S
sym_walk wDr2b := run code jt dropStops dr2b.i dr2b.S
sym_walk wDr3 := run code jt dropStops dr3.i dr3.S

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
