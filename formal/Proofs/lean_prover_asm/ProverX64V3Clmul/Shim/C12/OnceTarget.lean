import ProverAsm.Runtime.X64.OnceCall

/-!
# C12.14: the fixed text of `Once::call`'s two contracts

`onceCall_spec` and `onceCallState_spec` are the statements of `OnceWalk`'s theorems of these names, with their arguments
in the text: where the pinned `Once::call` is placed, it meets `OnceCallSpec`, and `OnceCallStateSpec` for a closure that
writes the word. Each is the landed statement by definition (`…_eq`), so the landed theorem proves it (`…_holds`).
-/

namespace Deployment.C12.Target

open NativeRustcX64 ProverAsm.Runtime

/-- C12.14: `Once::call`'s contract, for each runtime and each stack for the closure. -/
def onceCall_spec : Prop :=
  ∀ {rt : Runtime} {S : Nat} [Host] {k : Nat}, Placed ProverX64V3Clmul.Isa.OnceCall.code k → OnceCallSpec rt S

/-- C12.14: the contract for a closure that writes the `Once` word. -/
def onceCallState_spec : Prop :=
  ∀ {rt : Runtime} {S : Nat} [Host] {k : Nat}, Placed ProverX64V3Clmul.Isa.OnceCall.code k → OnceCallStateSpec rt S

theorem onceCall_spec_eq : Deployment.C12.Target.onceCall_spec = type_of% @OnceWalk.onceCall_spec := rfl

theorem onceCallState_spec_eq : Deployment.C12.Target.onceCallState_spec = type_of% @OnceWalk.onceCallState_spec := rfl

theorem onceCall_spec_holds : Deployment.C12.Target.onceCall_spec := @OnceWalk.onceCall_spec

theorem onceCallState_spec_holds : Deployment.C12.Target.onceCallState_spec := @OnceWalk.onceCallState_spec

#guard_axioms onceCall_spec_eq
#guard_axioms onceCallState_spec_eq
#guard_axioms onceCall_spec_holds
#guard_axioms onceCallState_spec_holds

end Deployment.C12.Target
