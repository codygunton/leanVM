module

public import Elf.X64.Sym.Walk
public import Bridge.Elf.X64.Spec.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.MemSpread

/-!
# Part of `States` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.States`:
`onesL`, `grpL`, `zeroOf`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- A vector of all ones (`vpcmpeqd x, x, x`). -/
def onesL : List Sym := mkLanes 2 fun _ ↦ .lit 18446744073709551615

/-- The group of 16 control bytes in region `r`. -/
def grpL (r : Nat) : List Sym := [.load r 0 8, .load r 8 8]

/-- A mask of 16 tested on 32 bits. -/
def zeroOf (M : Sym) : SBool := .cmp .eq .W32 (.bin .and .W32 M M) (.lit 0)

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
