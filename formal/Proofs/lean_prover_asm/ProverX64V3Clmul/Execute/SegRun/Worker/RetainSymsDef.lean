module

public import Elf.X64.Sym.Exec

/-!
# Part of `RetainSyms` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Worker.RetainSyms`:
`step79S`, `grpMaskS`, `notGrpS`, `mergeGrpS`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- **The top bits of the 16 bytes at region `r`** (`VPMOVMSKB` of a group's load): the walks'
`movmskB 16` of its two lanes. -/
def grpMaskS (r : Nat) : Sym := movmskB 16 [.load r 0 8, .load r 8 8]

/-- `group0`'s mask (to `headA`, `headB`): `NOT r32` of the top bits. -/
def notGrpS (r : Nat) : Sym := .un .not .W32 (grpMaskS r)

/-- `groupA`'s and `groupB`'s mask: the top bits with their low 16 complemented
(`XOR r16, -1`). -/
def mergeGrpS (r : Nat) : Sym :=
  .bin .merge .W16 (grpMaskS r) (.bin .xor .W16 (grpMaskS r) (.lit 18446744073709551615))

/-- Ghost 79 from the mask `x` (`headA`/`groupA` to `bucketA`, and B's): `-tzcnt - 4 tzcnt`. -/
def step79S (x : Sym) : Sym :=
  .bin .add .W64 (.un .neg .W64 (.un .ctz .W32 x))
    (.bin .mul .W64 (.un .neg .W64 (.un .ctz .W32 x)) (.lit 4))

end

end ProverX64V3Clmul.Execute.SegRun.Worker
