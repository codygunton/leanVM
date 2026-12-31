module

public import ProverAsm.Runtime.LibcWitness.Pinned.Host
public import ProverAsm.Runtime.LibcWitness.Threads.Spec
import ProverAsm.Runtime.RegsIn
import ProverAsm.Heavy

/-!
# A worker's start routine that is refused at once (x86-64)

A worker's start routine has no text in the package. Here a jump stands for it (`jumpTo`), to std's report of a thread-local key that could not be used (`keyFailLabel`).

- `start_jumps`: a start routine that jumps to `t` meets `WorkerStartSpec`, for each set with the states at `t`. The routine never gets to a wait;
- `start_refused`: with the ends `StartRefused`.

**What this shows**: the premise about this pinned code can be met beside the pinned code that is in the package. **It proves
nothing of the pinned `thread_start`.**
-/

namespace ProverAsm.Runtime.LibcWitness.Threads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64

set_option Elab.async false

public section

variable [Host] {rt : Runtime} {S Sw off k : Nat}

/-- A thread whose code jumps to `t`, in the thread's own steps. -/
theorem thread_jumps {X : Type} {E : MachineState → Prop} {K : PthreadKeys} {tb : BitVec 64} {H : Hand X}
    {I : OneThread X → OneThread X → Prop} {End : OneThread X → Prop} {l t : Label} (hp : NativeRustcX64.Placed (jumpTo l t) k)
    (hE : ∀ st : MachineState, st.pc = Kraken.label! t → E st) {c : OneThread X} (hpc : c.st.pc = Kraken.label! l) :
    ThreadRun E rt K tb H I End c := by
  refine .step _ (fun _ ↦ False) ⟨⟨fun _ ↦ False, fun _ ↦ False⟩, fun _ h ↦ h.elim id id |>.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim, ?_⟩
    fun _ h ↦ h.elim
  have hx : exec (jumpTo l t) (init []) = some (init [], .jump t) := rfl
  refine Eventually.of_imp (fun s P hs ↦ .inl (.inl (step1Acc_iff.mp hs)))
    (exec_atIn (Rd := fun _ ↦ False) (Wr := fun _ ↦ False) (env := Env.ofMachine c.st.data []) hp.1 hx (Env.wf_nil _).toWFRo
      (fun r b n h ↦ by simp [Env.ofMachine] at h) (fun _ h ↦ nomatch h) (hpc.trans (hp.label (j := 0) rfl)) (match_nil _)
      fun st _ hpc ↦ .done _ (.inl (hE _ hpc)))

/-- **A stand-in for a worker's start routine**: it ends at `t`, however the others run. -/
theorem start_jumps {E : MachineState → Prop} {K : PthreadKeys} {t : Label} (hp : NativeRustcX64.Placed (jumpTo threadStartLabel t) k)
    (hE : ∀ st : MachineState, st.pc = Kraken.label! t → E st) : WorkerStartSpec E rt K S Sw off :=
  fun _ _ _ _ _ _ _ _ _ ↦ ⟨thread_jumps hp hE rfl, thread_jumps hp hE rfl⟩

/-- **A start that is refused at once** ends at a named end. -/
theorem start_refused {K : PthreadKeys} (hp : NativeRustcX64.Placed (jumpTo threadStartLabel keyFailLabel) k) : WorkerStartSpec StartRefused rt K S Sw off :=
  start_jumps hp fun _ h ↦ .inl h

end

#guard_axioms start_jumps
#guard_axioms start_refused

end ProverAsm.Runtime.LibcWitness.Threads
