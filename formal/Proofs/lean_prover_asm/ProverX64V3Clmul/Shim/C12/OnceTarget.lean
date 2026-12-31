import ProverAsm.Runtime.X64.OnceCall

/-!
# C12.14: the statements of `Once::call`'s two contracts, written out

`onceCall_spec` and `onceCallState_spec` are the statements of `OnceWalk`'s theorems of these names, with their arguments
in the text: where the pinned `Once::call` is placed, it meets `OnceCallSpec`, and `OnceCallStateSpec` for a closure that
writes the word. Each is the landed statement by definition (`…_eq`), so the landed theorem proves it (`…_holds`).
-/

namespace Deployment.C12.Target

open NativeRustcX64 ProverAsm.Runtime

/-- **C12.14: `Once::call`'s contract, for each runtime and each stack for the closure.** The text was not fixed in advance: it repeats the landed statement.

The row says: "Existing conditional OnceWalk body"

The statement covers this. The contract C12.14 asks more, which is not here: the mapped word, the errno and GOT facts, the stack and the callback of
the real callers. -/
def onceCall_spec : Prop :=
  ∀ {rt : Runtime} {S : Nat} [Host] {k : Nat}, Placed ProverX64V3Clmul.Isa.OnceCall.code k → OnceCallSpec rt S

/-- **C12.14: the contract for a closure that writes the `Once` word.** The text was not fixed in advance: it repeats the landed statement.

The row says: "Existing callback-aware OnceWalk body"

The statement covers this. It says nothing of a real caller or of two threads in the call at once. -/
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
