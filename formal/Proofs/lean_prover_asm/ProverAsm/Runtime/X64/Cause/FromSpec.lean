module

public import ProverAsm.Runtime.X64.Cause.Library
public import ProverAsm.Runtime.LibcWitness.WrongLibrary
import ProverAsm.Heavy

/-!
# What the contracts of today say of the library's answers

`Answers` is a contract on the answers of the library, `Spec` one on the runs from the call. **`answers_of_spec`**: the first follows from the second where

- each answer is a return of its call (`hret`): an abstract library has no states inside a call;
- the contract holds also in the program with data at the call's return address (`h`): the library does not run the caller's code on its way;
- the call does not return to an entry of the library.

So `AllocAnswers` adds to the contracts of the allocator these facts, and nothing on what a block is.
-/

namespace ProverAsm.Runtime.Cause

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverX64V3Clmul.DispKit (BackFrom)

public section

/-- **A contract on the runs is one on the answers**, for a call that returns outside the library, if each answer is a return. -/
theorem answers_of_spec {K : Host} {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (he : (@Host.library K).entry entry) (hret : ∀ m t, (@Host.library K).ans ⟨m, entry⟩ t → BackFrom m t)
    (h : ∀ a, ¬ (@Host.library K).entry a → @Spec (K.mask (@AtBad K (· = a))) entry P Q) : @Answers K entry (fun m ↦ P m ∧ ¬ (@Host.library K).entry (retOf m)) Q := fun m hm hb t ht ↦ by
  have hr := hret m t ht
  refine ⟨hr.1, hr.2, @spec_ans (K.mask (@AtBad K (· = retOf m))) entry P Q (h _ hm.2) m hm.1 hb he (fun e ↦ hm.2 (e ▸ he)) t ht fun R hR ↦ ?_⟩
  have hs := hR (((@Host.library K).fs _ _ ht).trans hb)
  exact second_still (K := K) (B := (· = retOf m)) hr.1 (hs.resolve_left fun h ↦ hm.2 (hr.1 ▸ h.1)).2

end

end ProverAsm.Runtime.Cause

#guard_axioms ProverAsm.Runtime.Cause.answers_of_spec
