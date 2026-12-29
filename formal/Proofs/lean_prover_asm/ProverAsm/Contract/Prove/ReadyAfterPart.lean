module

public import Bridge.ProverAsm.Statement.Runtime.Tls
public import ProverAsm.Heavy

/-!
# Part of `ReadyAfter` (x86-64)

Declarations of `ProverAsm.Contract.Prove.ReadyAfter`:
`InLines`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- A byte of the scratches' lines. -/
def InLines (lines : Nat → BitVec 64 × Nat) (T : Nat) (q : BitVec 64) : Prop := ∃ i < T, InRange (lineBlock (lines i)).1
    (lineBlock (lines i)).2 q

end

end ProverAsm.Contract.Prove.EntryImage
