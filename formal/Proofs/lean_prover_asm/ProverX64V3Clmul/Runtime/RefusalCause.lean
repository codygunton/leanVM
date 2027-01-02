module

public import ProverX64V3Clmul.Runtime.ThreadRefused
public import ProverAsm.Runtime.X64.PoolInit.WorkerEnds
import ProverAsm.Runtime.X64.OnceCall
import ProverAsm.Heavy

/-!
# `POOL`'s setup, each refusal with its refused call (x86-64)

`CauseEnd` ties a refused thread to the call that failed. Its other refusals (`OtherRefused`) and the ends of a new thread's start have an address only. Here:

- **`AttrRefused k s0 st`**: std's assertion on `pthread_attr_init` (`646`), on the first `pthread_attr_setstacksize` (`657`) or on `pthread_attr_destroy` (`694`), and a possible run from `s0` to `st` makes that call, and it returns a code
  other than `0`; at `657` also other than `EINVAL`;
- **`IdsUsedUp k st`** (`TurnId.lean`): the closure calls `ThreadId::new::exhausted`, and std's counter of the thread ids holds `2 ^ 64 - 1`;
- **`StartRefusedBy`**: a new thread's start is at the function that reports a failed `pthread_setspecific`, or at the one that prints a failed `pthread_key_create`, with a code other than `0` in EAX. `StartKnownSpec` is the
  contract of the start routine with this set of ends, and `SpawnKnown` are the setup's premises with it. They stand beside `WorkerStartSpec StartRefused` and `SpawnExternal`, which stay the premises of the landed theorems; `StartKnownSpec.start` gives the first;
- `KnownEnd k W s0`: a failed allocation, a refused thread, or one of the first two, each with its cause, an end of a start in `W`, or no memory for a destructor's record; `KnownEnd.cause` gives `CauseEnd`;
- **`poolInitIn_known`**: `POOL`'s setup on the possible runs from `s0`, with these ends; `poolInitIn_known_start`: from `SpawnKnown`, with `StartRefusedBy` for `W`.

Not said: that each run to the stop makes the call (`PoolTrace.lean` has this for a given execution), which error a code is, why the system refused, or that no later call from the same place succeeded.

**Open**: the premises of `poolInitIn_cause`. `StartKnownSpec` asks more of the start routine than `WorkerStartSpec StartRefused`: that EAX is not `0` at such an end. In the pinned text the last call before both entries is the refused
one, and the instructions between keep EAX; no proof of it is given. That the code in EAX is the answer of a call of the new thread is said nowhere.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

variable [Host]

/-- **A possible run from `s0` to `st` makes a call of `l` that returns to `e`, and the code that it returns meets `C`.** -/
def RunGave (s0 : MachineState) (C : BitVec 32 → Prop) (l : Label) (e : Int64) (st : MachineState) : Prop := ∃ c, Runs Host.exe s0 c ∧ GaveFrom C l e c st

/-- **An assertion of std on the new thread's attributes failed**, and a possible run from `s0` to the state has the C library's call before it, which does not return `0`. `k`: the setup's closure. -/
def AttrRefused (k : Nat) (s0 st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 646) ∧ RunGave s0 (· ≠ 0#32) "pthread_attr_init" (Host.addrOf (k + 443)) st) ∨
    (st.pc = Host.addrOf (k + 657) ∧ RunGave s0 (fun v ↦ v ≠ 0#32 ∧ v ≠ 22#32) "pthread_attr_setstacksize" (Host.addrOf (k + 469)) st) ∨
    (st.pc = Host.addrOf (k + 694) ∧ RunGave s0 (· ≠ 0#32) "pthread_attr_destroy" (Host.addrOf (k + 496)) st)

/-- **A new thread's start was refused**, with the code: `StartRefused` where EAX is not `0`, or the C library ended the process. -/
def StartRefusedBy (st : MachineState) : Prop := StartRefused st ∧ ((reg st.data .rax).setWidth 32 ≠ 0#32 ∨ LibAbort st)

/-- **The pinned start routine meets its effect, and a refused start has a code other than `0`**: `WorkerStartSpec` for the ends `StartRefusedBy`. A premise about pinned code, stronger than `WorkerStartSpec StartRefused`. -/
def StartKnownSpec (rt : Runtime) (K : PthreadKeys) (S Sw off : Nat) : Prop := WorkerStartSpec StartRefusedBy rt K S Sw off

/-- **`SpawnExternal` with `StartKnownSpec`** for the start routine; `create` is the C library's contract for the same ends. -/
structure SpawnKnown (rt : Runtime) (Sc S0 off : Nat) (A : Attrs) (K : PthreadKeys) (Sw lib : Nat) : Prop where
  libc : SpawnLibc rt A Sc
  create : PthreadCreateSpec StartRefusedBy rt K A Sc Sw lib off (Kraken.label! threadStartLabel)
  getenv : ProverAsm.Runtime.X64.EnvLookup.Closure.GetenvUnsetSpec minStackKey rt S0
  stack : StackLeft rt Sc Sw lib
  start : StartKnownSpec rt K Sc Sw off

/-- **The named ends of the setup on the possible runs from `s0`, each refusal with its cause**; an end of a new thread's start is in `W`; `DtorEnd`: no memory for a destructor's record. -/
def KnownEnd (k : Nat) (W : MachineState → Prop) (s0 st : MachineState) : Prop :=
  AllocAbort st ∨ ThreadRefused k s0 st ∨ AttrRefused k s0 st ∨ IdsUsedUp k st ∨ W st ∨ DtorEnd s0 st

end

public section

variable [Host] {k : Nat} {s0 st : MachineState} {W W' : MachineState → Prop}

theorem AttrRefused.other (h : AttrRefused k s0 st) : OtherRefused k st := by
  rcases h with h | h | h <;> exact .inl ⟨_, by simp, h.1⟩

theorem KnownEnd.mono (hW : ∀ st, W st → W' st) (h : KnownEnd k W s0 st) : KnownEnd k W' s0 st := h.imp_right (.imp_right (.imp_right (.imp_right (.imp_left (hW st)))))

/-- They are ends of `CauseEnd`. -/
theorem KnownEnd.cause (h : KnownEnd k W s0 st) : CauseEnd k W s0 st := by
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h.other))
  · exact .inr (.inr (.inl (.inr h.1)))
  · exact .inr (.inr (.inr h))

/-- A call at a state that is not an end or unmet is one of a possible run from `s0`. -/
theorem runGave_of {E : MachineState → Prop} {C : BitVec 32 → Prop} {l : Label} {e : Int64} (h : CallGave (OrUnmet E s0) C l e st) : RunGave s0 C l e st := by
  obtain ⟨c, h0, h1⟩ := h
  exact ⟨c, Classical.byContradiction fun hn ↦ h0 (.inr hn), h1⟩

theorem attrRefused_of {E : MachineState → Prop} {j : Nat} (hpc : st.pc = Host.addrOf (k + j)) (h : AssertCause k (OrUnmet E s0) j st) : AttrRefused k s0 st := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact .inl ⟨hpc, runGave_of h⟩
  · exact .inr (.inl ⟨hpc, runGave_of h⟩)
  · exact .inr (.inr ⟨hpc, runGave_of h⟩)

variable {rt : Runtime} {tb : BitVec 64} {off Sc S0 k0 k1 : Nat} {A : Attrs} {K : PthreadKeys} {Sw lib : Nat}

theorem StartKnownSpec.start {S : Nat} (h : StartKnownSpec rt K S Sw off) : WorkerStartSpec StartRefused rt K S Sw off := WorkerStartSpec.mono (fun _ h ↦ h.1) h

theorem SpawnKnown.external (h : SpawnKnown rt Sc S0 off A K Sw lib) : SpawnExternal rt Sc S0 off A K Sw lib StartRefusedBy := ⟨h.libc, h.create, h.getenv, h.stack, h.start⟩

/-- **One turn of the thread loop on the possible runs from `s0`**, each refusal with its cause. -/
theorem spawnTurn_ends (hp : LoopPlaced k) (H : SpawnExternal rt Sc S0 off A K Sw lib W) (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc)
    (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (hln : CxaThreadAtexitLinked) : SpawnTurnOr rt Sc off k tb (OrUnmet (KnownEnd k W s0) s0) :=
  spawnTurn_known hp H (fun _ h ↦ .inl (.inl (allocAbort_of_stop h))) (fun _ h ↦ .inl (.inr (.inr (.inr (.inr (.inl h)))))) (dtorsIn_runs fun _ h ↦ .inr (.inr (.inr (.inr (.inr h)))))
    { ids := fun _ h _ _ _ ↦ .done _ (.inl (.inr (.inr (.inr (.inl h)))))
      sites := fun _ _ _ h _ hc ↦ .done _ (.inl (.inr (.inr (.inl (attrRefused_of h hc)))))
      thread := fun _ _ _ _ _ _ _ _ _ ↦
        ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ hc ↦ .done _ (.inl (.inr (.inl (.inr ⟨h, runRefused_of hc⟩)))),
          fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ hc ↦ .done _ (.inl (.inr (.inl (.inl ⟨h, runRefused_of hc⟩))))⟩ } hS hS' hmal hre hmc hcxa hln

/-- **`POOL`'s setup on the possible runs from `s0`, with few threads**: it returns, or it is at an end of `KnownEnd`. The premises are those of `poolInitIn_cause`. -/
theorem poolInitIn_known (hfew : FewThreads s0) (hb : initStack Sc ≤ rt.budget) (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hp : LoopPlaced k) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal rt Sc S0 off A K Sw lib W)
    (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hpos : PosixMemalignSpec rt Sc) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") : PoolInitIn (OrUnmet (KnownEnd k W s0) s0) rt rt.budget tb off := by
  refine PoolInitIn.up (S := initStack Sc) (fun σ T m hm ↦ ?_) hb
  by_cases hr : Runs Host.exe s0 ⟨m, Kraken.label! poolInitLabel⟩
  swap
  · exact .done _ (.inr (.inr hr))
  have hT := hfew m T hr hm.2.2.2.2.1
  obtain rfl : σ.tls 0 = tb := hm.2.1
  exact poolInit_or hp0 hp.closure (OnceWalk.onceCallOr_of_placed hp1) (hmal.up (S' := Sc) (by omega)) hpos htls hplt
    { alloc := fun st h ↦ .inl (.inl (allocAbort_of_stop h)), empty := fun h ↦ absurd h hP, cap := fun h ↦ absurd h (Nat.not_le.mpr hT) }
    (fun hT2 ↦ spawnTurn_ends hp H hS hS' hmal hre hmc hcxa (hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT2).1) σ m hm

/-- **The same with the code of a refused start**, if the pinned start routine meets `StartKnownSpec` (a premise in `H`). -/
theorem poolInitIn_known_start (hfew : FewThreads s0) (hb : initStack Sc ≤ rt.budget) (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hp : LoopPlaced k) (hP : addrOf poolLabel ≠ 0) (H : SpawnKnown rt Sc S0 off A K Sw lib)
    (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hpos : PosixMemalignSpec rt Sc) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") : PoolInitIn (OrUnmet (KnownEnd k StartRefusedBy s0) s0) rt rt.budget tb off :=
  poolInitIn_known hfew hb hp0 hp1 hp hP H.external hS hS' hmal hre hpos hmc hcxa htls hplt

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.KnownEnd.cause
#guard_axioms ProverX64V3Clmul.DispKit.poolInitIn_known
#guard_axioms ProverX64V3Clmul.DispKit.poolInitIn_known_start
