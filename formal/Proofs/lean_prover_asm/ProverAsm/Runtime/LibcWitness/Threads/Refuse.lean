module

public import ProverAsm.Runtime.LibcWitness.Pinned.Host
public import ProverAsm.Runtime.LibcWitness.Threads.Spec
public import ProverAsm.Runtime.X64.PoolInit.TurnPool
public meta import ProverAsm.Runtime.X64.PoolInit.TurnAttrWalks
import ProverAsm.Runtime.RegsIn
import ProverAsm.Runtime.X64.PoolInit.TurnAttr
import ProverAsm.Runtime.X64.StopSite
import ProverAsm.Heavy

/-!
# After a refusal the pool's setup stops, on a host with stand-ins (x86-64)

Two pinned functions that the setup needs, the report of used up thread ids and a worker's start routine, have no text in the package. On
this host each of them is a jump to `abort` (`stopAt`):

- `start_stops`: `WorkerStartSpec`, for each set with the states at `abort`. The routine never gets to a wait;
- `ids_stop`: `IdExhaustedStops`;
- `create_fails`, `refused_twice`: `CreateFails` and `RefusedTwice` for a library that refuses a thread's attributes (`noAttrs`). No thread is
  asked for, so none is refused.

**What this shows**: the premises about pinned code that is not in the package can be met beside the pinned code that is. **It proves
nothing of the pinned functions behind these labels**, nor of the code after a refused thread, which `PoolInit/RefusedRun.lean` follows.
-/

namespace ProverAsm.Runtime.LibcWitness.Threads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64
open ProverAsm.Runtime.X64.PoolInit
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

set_option Elab.async false

@[expose] public section

end

public section

variable [Host] {rt : Runtime} {S Sw off k : Nat}

/-- **A function that jumps to `abort` gets there.** -/
theorem stopAt_run {l : Label} (hp : NativeRustcX64.Placed (stopAt l) k) {st : MachineState} (hpc : st.pc = Kraken.label! l) :
    Eventually (step1 Host.exe) AtStop st := by
  obtain ⟨m, pc⟩ := st
  obtain rfl : pc = _ := hpc
  exact (stopAt_spec hp (P := fun _ ↦ True) (Q := fun _ _ ↦ False) m trivial).mono fun _ h ↦ h.elim (fun h ↦ h.2.2.elim) id

/-- A thread whose code jumps to `abort`, in the thread's own steps. -/
theorem thread_stops {X : Type} {E : MachineState → Prop} {K : PthreadKeys} {tb : BitVec 64} {H : Hand X}
    {I : OneThread X → OneThread X → Prop} {End : OneThread X → Prop} {l : Label} (hp : NativeRustcX64.Placed (stopAt l) k)
    (hE : ∀ st : MachineState, st.pc = Kraken.label! "abort" → E st) {c : OneThread X} (hpc : c.st.pc = Kraken.label! l) :
    ThreadRun E rt K tb H I End c := by
  refine .step _ (fun _ ↦ False) ⟨⟨fun _ ↦ False, fun _ ↦ False⟩, fun _ h ↦ h.elim id id |>.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim, ?_⟩
    fun _ h ↦ h.elim
  have hx : exec (stopAt l) (init []) = some (init [], .jump "abort") := rfl
  refine Eventually.of_imp (fun s P hs ↦ .inl (.inl (step1Acc_iff.mp hs)))
    (exec_atIn (Rd := fun _ ↦ False) (Wr := fun _ ↦ False) (env := Env.ofMachine c.st.data []) hp.1 hx (Env.wf_nil _).toWFRo
      (fun r b n h ↦ by simp [Env.ofMachine] at h) (fun _ h ↦ nomatch h) (hpc.trans (hp.label (j := 0) rfl)) (match_nil _)
      fun st _ hpc ↦ .done _ (.inl (hE _ hpc)))

/-- **A stand-in for a worker's start routine**: it ends at `abort`, however the others run. -/
theorem start_stops {E : MachineState → Prop} {K : PthreadKeys} (hp : NativeRustcX64.Placed (stopAt threadStartLabel) k)
    (hE : ∀ st : MachineState, st.pc = Kraken.label! "abort" → E st) : WorkerStartSpec E rt K S Sw off :=
  fun _ _ _ _ _ _ _ _ _ ↦ ⟨thread_stops hp hE rfl, thread_stops hp hE rfl⟩

theorem ids_stop (hp : NativeRustcX64.Placed (stopAt idExhaustedLabel) k) : IdExhaustedStops AtStop :=
  fun _ hpc _ _ _ ↦ stopAt_run hp hpc

section
variable {Sc T : Nat} {σ : RtState} {c P tb p wp : BitVec 64} {m : MachineData}

/-- **With a library that refuses attributes no thread is asked for**: the two premises about the code after a refused thread hold, as no state
has initialized attributes. -/
theorem create_fails : CreateFails k rt Sc σ c P tb off T m p wp noAttrs AtStop :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI ↦ hI.elim

theorem refused_twice : RefusedTwice k rt Sc σ c P tb off T m p wp noAttrs AtStop :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI ↦ hI.elim

end

end

#guard_axioms start_stops
#guard_axioms ids_stop
#guard_axioms create_fails
#guard_axioms refused_twice

end ProverAsm.Runtime.LibcWitness.Threads
