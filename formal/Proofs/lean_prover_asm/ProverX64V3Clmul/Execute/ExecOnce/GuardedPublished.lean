module

public import ProverAsm.Contract.Prove.GuardedRun
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePackets
import ProverAsm.Heavy

/-!
# The published run of a call of `leanvm_prover_prove`, up to the first exit or stop (x86-64)

**`prove_published_guarded`**: each theorem that ends in `PublishedEnd` gives a run with no `EarlyExit` before that end, or the first `EarlyExit`.

**Open: exactly the second end.** Nothing here excludes it.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.Orch (Callees)

@[expose] public section

/-- **The exits of a call of Prove** at `b`, with `cpu::prove` at `kp`: Prove's return; the return of `cpu::prove`'s call to Prove (`AtSlots.ret`); and 67 of `cpu::prove`, after
`prove_execution` has returned. -/
def callExits [Host] (b : ProverX64V3Clmul.Shim.Ctx) (kp : Nat) : List Int64 := [retOf b.m0, Host.addrOf (b.k + 75), Host.addrOf (kp + 67)]

end

public section

/-- **The run to `PublishedEnd` with the guard.** `h` is the conclusion of `prove_published` and of its other forms. The end is reached with no state before it at one of `callExits` or
at a stop: the call has not returned. **Or an `EarlyExit` came first**: this second end is exactly the open property, and nothing here excludes it. The ends `final`, `startup`, `claim`
and `setup` of `PublishedEnd` are exits or stops themselves. -/
theorem prove_published_guarded_on [CallShape] [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off cd S : Nat} {Hm : DataMem → BitVec 64 → Prop} {Block : Type}
    {ex : LeanVM.Semantics.Execution x.prog} {Rp : ProverAsm.Model.End.ReplayFacts x.prog x.input ex} {C₀ : Callees (EntryTypes RunTrace Block)} (kp : Nat) (h : Eventually (step1 Host.exe) (PublishedEnd C₀ b tb cell off cd S Hm x Rp) ⟨b.m0, Host.addrOf b.k⟩) :
    Eventually (Guarded (callExits b kp)) (fun st ↦ PublishedEnd C₀ b tb cell off cd S Hm x Rp st ∨ EarlyExit (callExits b kp) st) ⟨b.m0, Host.addrOf b.k⟩ := eventually_guarded _ h

/-- **`prove_published_guarded_on` for the C entry's program** (`shimRepr`). -/
theorem prove_published_guarded [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off cd S : Nat} {Hm : DataMem → BitVec 64 → Prop} {Block : Type}
    {ex : LeanVM.Semantics.Execution x.prog} {Rp : ProverAsm.Model.End.ReplayFacts x.prog x.input ex} {C₀ : Callees (EntryTypes RunTrace Block)} (kp : Nat) (h : Eventually (step1 Host.exe) (PublishedEnd C₀ b tb cell off cd S Hm x Rp) ⟨b.m0, Host.addrOf b.k⟩) :
    Eventually (Guarded (callExits b kp)) (fun st ↦ PublishedEnd C₀ b tb cell off cd S Hm x Rp st ∨ EarlyExit (callExits b kp) st) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_published_guarded_on kp h

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_published_guarded
