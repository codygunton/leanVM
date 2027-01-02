module

public import ProverX64V3Clmul.Runtime.Common
import ProverAsm.Heavy

/-!
# The two parts of `drain`'s contract (x86-64)

`DrainSpecMachine` says that each run from the dispatch's opening comes to a state where the site's wait is over and the job's `Post` holds, or to a stop of a claim; and that `Post` holds the first time that the wait is over. **`drain_today`**: the second part gives the first. `drain_of_first`: so it gives the contract's whole conclusion. `drain_post`: the
second part with a weaker `Post`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

variable [Host] {o : MachineState} {out : Int64} {I W A C C' : MachineState → Prop}

/-- **Each run comes to the wait's end with `Post`, or to a stop.** -/
theorem drain_today (h : step1 Host.exe o (Eventually (fun s P ↦ ¬ (s.pc = out ∧ I s ∧ W s) ∧ step1 Host.exe s P) fun st ↦ A st ∨ (st.pc = out ∧ I st ∧ W st) ∧ C st)) :
    Eventually (step1 Host.exe) (fun st ↦ A st ∨ st.pc = out ∧ I st ∧ W st ∧ C st) o :=
  .step _ _ h fun _ h ↦ by
    induction h with
    | done _ h => exact .done _ (h.imp_right fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩)
    | step _ mid hs _ ih => exact .step _ mid hs.2 ih

/-- The whole conclusion, from its second part. -/
theorem drain_of_first (h : step1 Host.exe o (Eventually (fun s P ↦ ¬ (s.pc = out ∧ I s ∧ W s) ∧ step1 Host.exe s P) fun st ↦ A st ∨ (st.pc = out ∧ I st ∧ W st) ∧ C st)) :
    Eventually (step1 Host.exe) (fun st ↦ A st ∨ st.pc = out ∧ I st ∧ W st ∧ C st) o ∧
      step1 Host.exe o (Eventually (fun s P ↦ ¬ (s.pc = out ∧ I s ∧ W s) ∧ step1 Host.exe s P) fun st ↦ A st ∨ (st.pc = out ∧ I st ∧ W st) ∧ C st) := ⟨drain_today h, h⟩

/-- **The first end with a weaker `Post`.** -/
theorem drain_post {Over : MachineState → Prop} (hC : ∀ st, C st → C' st) (h : step1 Host.exe o (Eventually (fun s P ↦ ¬ Over s ∧ step1 Host.exe s P) fun st ↦ A st ∨ Over st ∧ C st)) :
    step1 Host.exe o (Eventually (fun s P ↦ ¬ Over s ∧ step1 Host.exe s P) fun st ↦ A st ∨ Over st ∧ C' st) :=
  fun hb ↦ stepOn_mono (fun _ h ↦ eventually_weaken _ _ _ _ (fun _ h ↦ h.imp_right (·.imp_right (hC _))) h) (h hb)

end

end ProverAsm.Runtime

#guard_axioms ProverAsm.Runtime.drain_today
#guard_axioms ProverAsm.Runtime.drain_post
