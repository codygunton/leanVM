module

public import ProverAsm.Runtime.ClaimAlloc
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.PlanCalleesDef
public import ProverAsm.Runtime.HashTable
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceDrowGrowOne

/-!
# Part of `PlanCallees` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.ExecOnce.PlanJob.PlanCallees`:
`strPools`, `FnPre`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Runtime.HashTable (ctrlDeleted)

@[expose] public section

/-- The constant pool of the names' `reserve_rehash`. -/
def strPools : List (Label × List UInt8) := [(".LCPI273_0", List.replicate 16 ctrlDeleted)]

section
variable [Kraken.Labels]

/-- **The entry `m` of a function that a claim calls**, with `S` bytes of stack, the bytes `R` that it reads, the bytes
`W` that it
also writes, and the blocks `cs` that it may free or move: `R` and `W` are data memory off the stack, `W` off `R` and
off the GOT slots; the blocks are data memory off all of these, and apart (`HeldOk`). -/
structure FnPre (S : Nat) (R W : BitVec 64 → Prop) (cs : List Region) (m : MachineData) : Prop where
  stack : StackOk m S
  align : (rspOf m).toNat % 16 = 8
  df : m.df = false
  got : HeapSeen m S
  own : ∀ q, R q ∨ W q → (m.dmem.get? q).isSome ∧ ¬ scratchRet m S q
  sep : ∀ q, W q → ¬ R q ∧ GotApart q 1
  held : HeldOk S R W m cs

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
