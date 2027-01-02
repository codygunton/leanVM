module

public import ProverX64V3Clmul.Runtime.FewThreads
import ProverAsm.Runtime.X64.OnceCall
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# `POOL`'s setup, where a refused thread has its refused call (x86-64)

`TurnRefused` names a refusal of the C library by the address where the code has seen it. Here the stop for a refused thread has a refused call too:

- **`ThreadRefused k s0 st`**: the setup's closure is where it reports that no thread was made (`675`), and a possible run from `s0` to `st` makes a call of `pthread_create` that returns an error; or it is where the
  rounded stack size was refused (`700`), and such a run makes the second call of `pthread_attr_setstacksize`, with the size rounded up to pages, and it returns an error;
- `OtherRefused`: the other refusals (the assertions on the `pthread_attr_*` calls, the used up thread ids) still have the address only;
- **`poolInitIn_cause`**: `POOL`'s setup on the possible runs from `s0`, with these ends (`CauseEnd`) and few threads (`FewThreads`).

The error is what the contract of the C library's function says: EAX is not `0`. It is not said which error, why the system refused, or that no later call succeeded. `PoolTrace.lean` has the call in one given execution.

**Open**: the premises of `poolInitIn_few`.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

variable [Host]

/-- **A possible run from `s0` to `st` makes a call of `l` that returns to `e`, and it returns an error.** It is not said that each run to `st` does. -/
def RunRefused (s0 : MachineState) (l : Label) (e : Int64) (st : MachineState) : Prop := ∃ c, Runs Host.exe s0 c ∧ RefusedFrom l e c st

/-- **No thread was made, and a possible run from `s0` has the call that the C library refused.** `k`: the setup's closure. -/
def ThreadRefused (k : Nat) (s0 st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 675) ∧ RunRefused s0 "pthread_create" (Host.addrOf (k + 491)) st) ∨
    (st.pc = Host.addrOf (k + 700) ∧ RunRefused s0 "pthread_attr_setstacksize" (Host.addrOf (k + 482)) st)

/-- **The refusals that are not a refused thread**, by their address: an assertion on `pthread_attr_init`, `pthread_attr_setstacksize` or `pthread_attr_destroy`, or the thread ids are used up. -/
def OtherRefused (k : Nat) (st : MachineState) : Prop := (∃ j ∈ [646, 657, 694], st.pc = Host.addrOf (k + j)) ∨ st.pc = Kraken.label! idExhaustedLabel

/-- **The named ends of the setup on the possible runs from `s0`**: a failed allocation, a refused thread with its cause, another refusal, an end of a worker's start, in `W`, or no memory for a destructor's record. -/
def CauseEnd (k : Nat) (W : MachineState → Prop) (s0 st : MachineState) : Prop := AllocAbort st ∨ ThreadRefused k s0 st ∨ OtherRefused k st ∨ W st ∨ DtorEnd s0 st

end

public section

variable [Host] {k : Nat} {s0 st : MachineState} {W : MachineState → Prop}

/-- They are ends of `FewEnd`, which has the address only. -/
theorem CauseEnd.few (h : CauseEnd k W s0 st) : FewEnd k W st := by
  rcases h with h | (⟨h, -⟩ | ⟨h, -⟩) | (⟨j, hj, h⟩ | h) | h
  · exact .inl h
  · exact .inr (.inl (.inl ⟨675, by simp, h⟩))
  · exact .inr (.inl (.inl ⟨700, by simp, h⟩))
  · refine .inr (.inl (.inl ⟨j, ?_, h⟩))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    omega
  · exact .inr (.inl (.inr h))
  · exact .inr (.inr (h.imp_right (·.stop)))

/-- A call at a state that is not an end or unmet is one of a possible run from `s0`. -/
theorem runRefused_of {E : MachineState → Prop} {l : Label} {e : Int64} (h : CallRefused (OrUnmet E s0) l e st) : RunRefused s0 l e st := by
  obtain ⟨c, h0, h1⟩ := h
  exact ⟨c, Classical.byContradiction fun hn ↦ h0 (.inr hn), h1⟩

/-- **The ends of `__cxa_thread_atexit_impl`'s calls on the possible runs from `s0`.** -/
theorem dtorsIn_runs {E : MachineState → Prop} (hE : ∀ st, DtorEnd s0 st → E st) : DtorsIn (OrUnmet E s0) := fun c h1 h2 ↦
  (Classical.em (Runs Host.exe s0 c)).imp (fun hr st h ↦ .inl (hE st ⟨c, ProverAsm.Runtime.Runs.reaches hr, h1, h2, h⟩)) .inr

variable {rt : Runtime} {tb : BitVec 64} {off Sc S0 k0 k1 : Nat} {A : Attrs} {K : PthreadKeys} {Sw lib : Nat}

/-- **One turn of the thread loop on the possible runs from `s0`**, with the cause of a refused thread. -/
theorem spawnTurn_cause (hp : LoopPlaced k) (H : SpawnExternal rt Sc S0 off A K Sw lib W) (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc)
    (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (hln : CxaThreadAtexitLinked) : SpawnTurnOr rt Sc off k tb (OrUnmet (CauseEnd k W s0) s0) :=
  spawnTurn_by hp H (fun _ h ↦ .inl (.inl (allocAbort_of_stop h))) (fun _ h ↦ .inl (.inr (.inr (.inr (.inl h))))) (dtorsIn_runs fun _ h ↦ .inr (.inr (.inr (.inr h))))
    { ids := fun _ h _ _ _ ↦ .done _ (.inl (.inr (.inr (.inl (.inr h)))))
      sites := fun j hj _ h _ ↦ .done _ (.inl (.inr (.inr (.inl (.inl ⟨j, hj, h⟩)))))
      thread := fun _ _ _ _ _ _ _ _ _ ↦
        ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ hc ↦ .done _ (.inl (.inr (.inl (.inr ⟨h, runRefused_of hc⟩)))),
          fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ hc ↦ .done _ (.inl (.inr (.inl (.inl ⟨h, runRefused_of hc⟩))))⟩ } hS hS' hmal hre hmc hcxa hln

/-- **`POOL`'s setup on the possible runs from `s0`, with few threads**: it returns, or it is at an end of `CauseEnd`. So for a stop at a refused thread a possible run from `s0` makes the call that the C library refuses. The premises are
those of `poolInitIn_few`. -/
theorem poolInitIn_cause (hfew : FewThreads s0) (hb : initStack Sc ≤ rt.budget) (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hp : LoopPlaced k) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal rt Sc S0 off A K Sw lib W)
    (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hpos : PosixMemalignSpec rt Sc) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") : PoolInitIn (OrUnmet (CauseEnd k W s0) s0) rt rt.budget tb off := by
  refine PoolInitIn.up (S := initStack Sc) (fun σ T m hm ↦ ?_) hb
  by_cases hr : Runs Host.exe s0 ⟨m, Kraken.label! poolInitLabel⟩
  swap
  · exact .done _ (.inr (.inr hr))
  have hT := hfew m T hr hm.2.2.2.2.1
  obtain rfl : σ.tls 0 = tb := hm.2.1
  exact poolInit_or hp0 hp.closure (OnceWalk.onceCallOr_of_placed hp1) (hmal.up (S' := Sc) (by omega)) hpos htls hplt
    { alloc := fun st h ↦ .inl (.inl (allocAbort_of_stop h)), empty := fun h ↦ absurd h hP, cap := fun h ↦ absurd h (Nat.not_le.mpr hT) }
    (fun hT2 ↦ spawnTurn_cause hp H hS hS' hmal hre hmc hcxa (hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT2).1) σ m hm

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.CauseEnd.few
#guard_axioms ProverX64V3Clmul.DispKit.spawnTurn_cause
#guard_axioms ProverX64V3Clmul.DispKit.poolInitIn_cause
