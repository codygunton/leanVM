module

public import ProverX64V3Clmul.Shim.Start.Cuts

/-!
# The cut `h694`: after `Program::new`'s return

Directive 694 of `start`, the first after the call of `Program::new` (693): the witness's `Vec` at `16(%rsp)` and the public input's words are in the frame. `cutsR` lists the cuts of the walk from 694 (`Return/Walk.lean`).
-/

namespace ProverX64V3Clmul.Shim.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The `16`-aligned frame words the copies before `Program::new` moved with `vmovdqa`. -/
def alignB : List (Sym × Nat) := [alignFactAt 0 24 16, alignFactAt 0 72 16, alignFactAt 0 408 16]

/-- After `Program::new` (directive `694`): the witness's `Vec` at `16(%rsp)`, the public input's words. -/
def h694 : Cut2 :=
  mk 694 [] [slotW 16 (.var 52), slotW 24 (.var 53), slotW 32 (.var 54), slotW 208 (.var 101),
    slotW 216 (.var 102), slotW 224 (.var 103), slotW 232 (.var 104), slotW 64 (.var 105),
    slotW 72 (.var 106)] (bounds := alignB) (ret := 743)

/-- The cuts of the return walk. -/
def cutsR : List Nat := [694, 743]

end

end ProverX64V3Clmul.Shim.Start
