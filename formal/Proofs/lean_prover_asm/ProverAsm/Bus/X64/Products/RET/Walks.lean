module

public import ProverAsm.Bus.X64.Products.R.Walks
public import ProverAsm.Bus.X64.Products.BL.Edge
public meta import ProverAsm.Bus.X64.Products.R.Walks

/-!
# `gkr::prove_products_with`: `RET`'s walks and their edges

From `res` the result stored and `drop_glue` of the layers called (back at `RET.dg`), then the
three clones' `free`s (each skipped for a capacity of `0`: `RET.dg → RET.f1 → RET.f2 → RET.f3`),
then the return (`exitOk`: RSP and the callee-saved registers restored, the return address the
entry's, ghost 16).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

namespace RET

@[expose] public section

/-- The ranges `RET`'s leaves write: the local area, its return slot, the result (own region 0). -/
def lims : List (Nat × Nat × Nat) := [(8, 0, 3072), (9, 0, 8), (own 0, 0, 96)]

end

sym_walk wkRes := run code jumpTargets stops res.i res.S
sym_walk wkDg := run code jumpTargets stops dg.i dg.S
sym_walk wkF1 := run code jumpTargets stops f1.i f1.S
sym_walk wkF2 := run code jumpTargets stops f2.i f2.S
sym_walk wkF3 := run code jumpTargets stops f3.i f3.S

public section

/-- `drop_glue` of the layers, from `res`. -/
theorem callResDg : callOk2 [] [] [] res dg 25 wkRes.S0 lims [] [] = true := by decide +kernel

/-- A clone's `free`, or none for a capacity of `0`. -/
theorem callDgF1 : callOk2 [] [] [] dg f1 25 wkDg.S1 lims [] [] = true := by decide +kernel
theorem okDgF1 : edgeOk2 [] dg f1 25 wkDg.S0 lims = true := by decide +kernel
theorem callF1F2 : callOk2 [] [] [] f1 f2 25 wkF1.S1 lims [] [] = true := by decide +kernel
theorem okF1F2 : edgeOk2 [] f1 f2 25 wkF1.S0 lims = true := by decide +kernel
theorem callF2F3 : callOk2 [] [] [] f2 f3 25 wkF2.S1 lims [] [] = true := by decide +kernel
theorem okF2F3 : edgeOk2 [] f2 f3 25 wkF2.S0 lims = true := by decide +kernel

/-- `res`'s leaf: the call of the layers' drop glue (RDI their `Vec`s at 2624), the writes in the
stack and the result, its words the point's capacity and pointer (ghosts 150, 151), its length (the word
at 80) and the values (the words from 2944). -/
theorem resCall : wkRes.S0.reg .rsp = some (.ptr 8 (-8)) ∧ wkRes.S0.reg .rdi = some (.ptr 8 2624) ∧
    writesWithin wkRes.S0 lims = true ∧
    (∀ t < 8, findWrite (own 0) t wkRes.S0.mem = some (.var 150, t)) ∧
    (∀ t < 8, findWrite (own 0) (8 + t) wkRes.S0.mem = some (.var 151, t)) ∧
    (∀ t < 8, findWrite (own 0) (16 + t) wkRes.S0.mem = some (.load 8 80 8, t)) ∧
    ∀ q < 9, ∀ t < 8, findWrite (own 0) (24 + 8 * q + t) wkRes.S0.mem = some (.load 8 (2944 + 8 * q) 8, t) := by
  decide +kernel

/-- `res`'s leaf leaves the layers' `Vec`s at 2624 unwritten (`R.wCp`, the glue's argument). -/
theorem resCp : ∀ q < 9, ∀ t < 8, findWrite 8 (2624 + 8 * q + t) wkRes.S0.mem = none := by decide +kernel

/-- The clones' leaves: the writes in the stack (a call's its return address); the call's RDI the
clone's block (ghosts 28, 38, 39). -/
theorem freeLeaves : writesWithin wkDg.S0 R.stk = true ∧ writesWithin wkDg.S1 R.stk = true ∧ wkDg.S1.reg .rsp = some (.ptr 8 (-8)) ∧
    wkDg.S1.reg .rdi = some (.var 28) ∧
    writesWithin wkF1.S0 R.stk = true ∧ writesWithin wkF1.S1 R.stk = true ∧ wkF1.S1.reg .rsp = some (.ptr 8 (-8)) ∧
    wkF1.S1.reg .rdi = some (.var 38) ∧
    writesWithin wkF2.S0 R.stk = true ∧ writesWithin wkF2.S1 R.stk = true ∧ wkF2.S1.reg .rsp = some (.ptr 8 (-8)) ∧
    wkF2.S1.reg .rdi = some (.var 39) ∧
    writesWithin wkF3.S0 R.stk = true := by
  decide +kernel

/-- The return writes no `IN_TASK` byte: it stays `0`, as at the entry. -/
theorem f3Task : findWrite 24 0 wkF3.S0.mem = none := by decide +kernel

/-- Each walk's calls return to its cut's return address. -/
theorem rets : BL.retsOk res (run code jumpTargets stops res.i res.S) = true ∧
    BL.retsOk dg (run code jumpTargets stops dg.i dg.S) = true ∧
    BL.retsOk f1 (run code jumpTargets stops f1.i f1.S) = true ∧
    BL.retsOk f2 (run code jumpTargets stops f2.i f2.S) = true ∧
    BL.retsOk f3 (run code jumpTargets stops f3.i f3.S) = true := by
  rw [wkRes, wkDg, wkF1, wkF2, wkF3]; decide +kernel

/-- **The return.** -/
theorem exitF3 : exitOk 48 f3.toCut wkF3.S0 (.var 16) [(8, 0, 3072), (9, 0, 8), (0, 0, 48)] = true := by
  decide +kernel

end

end RET

end ProverAsm.Bus.X64.Products
