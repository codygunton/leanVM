module

public import ProverX64V3Clmul.Runtime.SetupStopDef
import ProverAsm.Heavy

/-!
# A guard at each step needs the return address to be off the code that runs

A run that may not step from its return address does not start, if that address is the entry itself. No precondition of `cpu::prove` says where the return address points.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)

public section

/-- **A guarded run from the entry `a` does not exist**, where the return address is `a`: its end has a stop entry's pc or the pc `b`, and `a` is none of these. -/
theorem not_guarded_of_ret [Host] {exits : List Int64} {post : MachineState → Prop} {m : MachineData} {a b : Int64} (hr : retOf m = a) (hx : retOf m ∈ exits)
    (hpost : ∀ st, post st → AtStop st ∨ AtAllocFailure st ∨ st.pc = b) (hs : ¬ AtStop ⟨m, a⟩) (hf : ¬ AtAllocFailure ⟨m, a⟩) (hb : a ≠ b) :
    ¬ Eventually (fun st next ↦ st.pc ∉ exits ∧ ¬ AtStop st ∧ ¬ AtAllocFailure st ∧ step1 Host.exe st next) post ⟨m, a⟩ := by
  intro h
  cases h with
  | done _ hp => exact (hpost _ hp).elim hs (Or.elim · hf hb)
  | step _ _ hst _ => exact hst.1 (hr ▸ hx)

end

#guard_axioms not_guarded_of_ret

end ProverAsm.Contract.Prove
