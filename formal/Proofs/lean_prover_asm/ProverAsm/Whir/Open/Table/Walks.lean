module

public import ProverAsm.Whir.Open.RingTerms.Walks
public meta import ProverAsm.Whir.Open.RingTerms.Walks
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked

/-!
# The table of the basis: the walks before its loops (x86-64)

Directives 3438 to 3658.

- `xA`: the sizes, and the call of `malloc`. `xB`: the block is there or refused; the call of `memset`. `xC`: the last element, and the test of the sizes, up to the division. `xD`: after it, up to the first row.
-/

namespace ProverAsm.Whir.Open.Table

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open.RingTerms
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)

set_option Elab.async false

@[expose] public section

/-- The jumps of this stretch. -/
def jt : List (Nat × Nat) := [(3453, 3476), (3480, 3490), (3486, 3494), (3489, 3456), (3460, 4490), (3498, 3513), (3512, 3518), (3517, 3522), (3524, 4260), (3528, 3533), (3532, 3537), (3541, 3614), (3616, 4267), (3644, 3658)]

def cuts : List Nat := [3454, 3487, 3490, 3513, 3536, 3542, 3658, 4260, 4267]

/-- **3438**: the claims' count is at 5288. Region 1 is the GOT slot of `malloc`. -/
def xA : Cut2 := tmpl 3438 [(.rdx, .lit 1), (.rbp, .var 19), (.r15, .var 20)] [fw 192 (.lit 6), fw 5288 (.var 21), ⟨1, 0, 8, .label "malloc"⟩] [(18, 8)] 3483 [(gotLabel "malloc", 1)] [1]

/-- **3483**: the block for the table is there or refused. Region 1 is the GOT slot of `memset`. -/
def xB : Cut2 := tmpl 3483 [(.rax, .var 19), (.rbx, .var 20), (.r12, .lit 1)] [fw 24 (.var 21), ⟨1, 0, 8, .label "memset"⟩] [(18, 8)] 3507 [(gotLabel "memset", 1)] [1]
/-- **3487**: it was refused. -/
def xR : Cut2 := tmpl 3487 [] [fw 24 (.var 18)] [] 3460

/-- **3507**: all elements but the last, region 1, are 0. -/
def xC : Cut2 := { tmpl 3507 [(.rbx, .var 19), (.r12, .var 20), (.r14, .var 21)] [fw 56 (.lit 1), fw 48 (.var 22), fw 96 (.var 23)] [(18, 24)] with
  aliases := [(.bin .add .W64 (.lit 18446744073709551592) (.bin .add .W64 (.var 19) (.var 20)), 1, 0)] }

/-- **3537**: after the division. The header of the lanes' factors is at 11872, the rings' at 5328. -/
def xD : Cut2 := tmpl 3537 [(.rdx, .lit 0), (.rbx, .var 18), (.r9, .var 19), (.r12, .lit 1), (.r14, .var 20)]
  [fw 18064 (.var 21), fw 11872 (.var 22), fw 11880 (.var 23), fw 5328 (.var 24), fw 5336 (.lit 1), fw 216 (.lit 1), fw 80 (.var 25)]

sym_walk qA := run code jt cuts xA.i xA.S
sym_walk qB := run code jt cuts xB.i xB.S
sym_walk qR := run code jt (cuts.filter (· ≠ 3487)) xR.i xR.S
sym_walk qC := run code jt cuts xC.i xC.S
sym_walk qD := run code jt cuts xD.i xD.S

end

end ProverAsm.Whir.Open.Table
