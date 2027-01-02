module

public import ProverAsm.Whir.Open.RingTerms.Walks
public meta import ProverAsm.Whir.Open.RingTerms.Walks
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked

/-!
# The arguments of the recursive prover: the walks (x86-64)

Directives 3542 to 3574.

- `uA`: the basis goes to 480: the table's `Vec` and the header of the terms.
- `uB`: the lanes' factors are freed, where they have a block.
- `uC`: the registers and the one argument on the stack.
-/

namespace ProverAsm.Whir.Open.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open.RingTerms
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)

set_option Elab.async false

@[expose] public section

/-- **3542**: the header of the terms is at 5248; the table's words are at 160, 80 and 48. -/
def uA : Cut2 := tmpl 3542 []
  [fw 5248 (.var 18), fw 5256 (.var 19), fw 5264 (.var 20), fw 5272 (.var 21), fw 5280 (.var 22), fw 5288 (.var 23), fw 5296 (.var 24), fw 5304 (.var 25), fw 5312 (.var 26), fw 5320 (.var 27), fw 5328 (.var 28), fw 5336 (.var 29), fw 5344 (.var 30), fw 5352 (.var 31), fw 5360 (.var 32),
    fw 5368 (.var 33), fw 5376 (.var 34), fw 160 (.var 35), fw 80 (.var 36), fw 48 (.var 37)]

/-- **3559**: the `Vec` of the lanes' factors has its capacity at 11864. Region 1 is the GOT slot of `free`. -/
def uB : Cut2 := tmpl 3559 [] [fw 11864 (.var 19), fw 11872 (.var 20), ⟨1, 0, 8, .label "free"⟩] [(18, 8)] 3564 [(gotLabel "free", 1)] [1]

/-- **3564**: the arguments are in the frame. -/
def uC : Cut2 := tmpl 3564 [(.rbp, .var 18), (.r15, .var 19)] [fw 280 (.var 20), fw 336 (.var 21), fw 256 (.var 22)]

sym_walk zA := run code [] [3559] uA.i uA.S
sym_walk zB := run code [(3560, 3564)] [3564] uB.i uB.S
sym_walk zC := run code [] [3574] uC.i uC.S

end

end ProverAsm.Whir.Open.Args
