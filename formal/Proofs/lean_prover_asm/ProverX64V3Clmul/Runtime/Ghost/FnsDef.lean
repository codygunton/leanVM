module

public import ProverX64V3Clmul.Runtime.Ghost.CfgDef

/-!
# Part of `Fns` (x86-64)

Declarations of `ProverX64V3Clmul.Runtime.Ghost.Fns`:
`Thaw`, `CallW`, `call`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- What a call at `m` with `S` bytes of stack may write: the runtime's bytes, its stack, `X`, bytes not mapped. -/
def CallW (σ : RtState) (S : Nat) (m : MachineData) (X : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  σ.own q ∨ scratch m S q ∨ X q ∨ (m.dmem.get? q).isNone

/-- **Nothing that a call at `m` may write becomes frozen** while the call writes only that. -/
def Thaw (E : RunCfg) (σ : RtState) (S : Nat) (m : MachineData) (X : BitVec 64 → Prop) : Prop :=
  ∀ d, SameOutside m.dmem d (CallW σ S m X) → ∀ q, CallW σ S m X q → ¬ E.Frozen d q

end

public section

variable [Host] {E : RunCfg}

omit [Host] in
/-- **The premise of a callee's call**, which writes no more than its caller may. -/
theorem Thaw.call {σ σ1 : RtState} {S S1 : Nat} {m m1 : MachineData} {X X1 : BitVec 64 → Prop} (h : Thaw E σ S m X)
    (hs : SameOutside m.dmem m1.dmem (CallW σ S m X)) (hsub : ∀ q, CallW σ1 S1 m1 X1 q → CallW σ S m X q) : Thaw E σ1 S1 m1 X1 :=
  fun d hd q hq ↦ h d (fun p hp ↦ (hd p fun h ↦ hp (hsub p h)).trans (hs p hp)) q (hsub q hq)

end

end ProverAsm.Runtime
