module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Fn
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Fn
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.GrowOneFn
public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Spec
import ProverAsm.Heavy

/-!
# `Plan::new`'s closure (x86-64): its contract from the code alone

`closureFn`: `ClosFn` from the placed functions: the closure, its iterator's `next`, the names' `grow_one` with `finish_grow`, and the names'
`reserve_rehash` with `alloc_zeroed`'s shim.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **The code of `Plan::new`'s claims**, placed. -/
structure PlanCode [Host] (kc kn kg kf kr ka : Nat) : Prop where
  clos : Placed ProverX64V3Clmul.Execute.ExecutePlanClosure0.code kc
  closAt : Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanClosure0.entryLabel = Host.addrOf kc
  next : Placed ProverX64V3Clmul.Execute.ExecutePlanNext.code kn
  nextAt : Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanNext.entryLabel = Host.addrOf kn
  grow : Placed ProverX64V3Clmul.Execute.TraceDrowGrowOne.code kg
  finish : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf
  rehash : Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure0.code kr
  alloc : Placed ProverX64V3Clmul.Std.AllocGlobal.code ka

/-- **The closure's contract in a claim**: 656 bytes of stack more than the allocator. Its only stop is a failed allocation. -/
theorem closureFn [Host] {kc kn kg kf kr ka : Nat} (hc : PlanCode kc kn kg kf kr ka) {rt : Runtime} {S : Nat} (hS : rt.budget + 656 ≤ S) {tb : BitVec 64}
    {stop : MachineState → Prop} (hstp : ∀ st, Runtime.AllocAbort st → stop st) : ClosFn rt S tb stop := by
  obtain ⟨S, rfl⟩ : ∃ S', S = S' + 144 + 320 := ⟨S - 464, by omega⟩
  exact Closure.clos_fn (S := S + 144) (by omega) hc.closAt hc.clos hstp (Next.next_fn (by omega) hc.nextAt hc.next
    (growOneFn hc.grow hc.finish (by omega) hstp) (StrRehash.strRehashFn hc.rehash hc.alloc (by omega) hstp))

/-- The closure's contract in a claim of a dispatch. -/
theorem closureFns [H : Host] {kc kn kg kf kr ka : Nat} (hc : PlanCode kc kn kg kf kr ka) {rt : Runtime} {S : Nat} (hS : rt.budget + 656 ≤ S) {tb : BitVec 64}
    {stop : MachineState → Prop} (hstp : ∀ st, Runtime.AllocAbort st → stop st) : ClosFns rt S tb stop :=
  ⟨hstp, fun short ↦ by
    have h := @closureFn (Host.because short) kc kn kg kf kr ka
    have hc' : @PlanCode (Host.because short) kc kn kg kf kr ka := @PlanCode.mk (Host.because short) _ _ _ _ _ _ hc.clos hc.closAt hc.next hc.nextAt hc.grow hc.finish hc.rehash hc.alloc
    exact h hc' hS fun _ ↦ .inl⟩

end

#guard_axioms closureFns
#guard_axioms closureFn

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
