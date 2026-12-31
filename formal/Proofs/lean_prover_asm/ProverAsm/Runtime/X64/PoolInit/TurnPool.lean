module

public import ProverAsm.Runtime.X64.EnvLookup.Closure
public import ProverAsm.Runtime.X64.PoolInit.External
public import ProverAsm.Runtime.X64.PoolInit.Init
public import ProverAsm.Runtime.X64.PoolInit.TurnImage
public import ProverAsm.Runtime.X64.PoolInit.TurnTail
public import ProverAsm.Runtime.X64.Spawn.Callees
import ProverAsm.Runtime.Mono
import ProverAsm.Runtime.X64.PoolInit.TurnWorkerImage
import ProverAsm.Runtime.X64.StopSite
import ProverAsm.Runtime.X64.Spawn.Getenv

/-!
# The pool's setup, its thread loop included (x86-64)

`spawnTurn_by`, `spawnTurn_or`: one turn of the thread loop, which goes on or ends in `E`, from placed code, contracts of `Contracts` and the
premises `SpawnExternal`. Two sets `E`:

- `spawnTurn_then`: the turn with what follows it, for any `E`, from the gates of the calls that may fail (`TurnGates`);
- `spawnTurn_named`, `E = TurnEnd`: **every end has a name**. A failed allocation; a refusal by the C library (`TurnRefused`); an end
  of a worker's own start. No capacity overflow of the turn's own code is among them.
- `poolInitSpec_of_external`, `E = AtStop`: `PoolInitSpec` of the pinned setup at every thread count. Here a refusal has to go on to a
  stop entry: premises about pinned code, for all but the three assertions (`sites_stop`).

**Open**: the premises.

- `SpawnExternal`: `libc` and `create`, contracts of the C library (`External.lean`); `getenv`, the variable `RUST_MIN_STACK` is not
  set; `stack`, the library leaves a new thread enough of the default 2 MiB; `worker`, a worker's start meets its effect, which is
  about pinned code.
- `RefusalStops`: after a refusal the closure, or the function that reports used up thread ids, cleans up, prints a message and
  reaches a stop entry.

Not said: that these premises hold together. No model of them is given.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn
open ProverX64V3Clmul.DispKit (gate_of_callback)

@[expose] public section

/-- **What the thread loop takes besides placed code and `Contracts`**: a call of the library has `S0` bytes of stack, a job `Sw`;
`lib` is what the library keeps of a new thread's stack; a worker's start may end in `E`. -/
structure SpawnExternal [Host] (rt : Runtime) (Sc S0 off : Nat) (A : Attrs) (K : PthreadKeys) (Sw lib : Nat)
    (E : MachineState → Prop) : Prop where
  libc : SpawnLibc rt A Sc
  create : PthreadCreateSpec E rt K A Sc Sw lib off (Kraken.label! threadStartLabel)
  getenv : EnvLookup.Closure.GetenvUnsetSpec minStackKey rt S0
  stack : StackLeft rt Sc Sw lib
  worker : WorkerStartSpec E rt K Sc Sw off

/-- **The library refused**, at the state where the code has seen it: the closure at `k` is at an assertion that the result of
`pthread_attr_init` (`646`), of `pthread_attr_setstacksize` (`657`, an error other than `EINVAL`) or of `pthread_attr_destroy`
(`694`) is `0`; no thread was made (`675`); the rounded stack size was refused too (`700`); or the thread ids are used up. -/
def TurnRefused [Host] (k : Nat) (st : MachineState) : Prop :=
  (∃ j ∈ [646, 657, 675, 694, 700], st.pc = Host.addrOf (k + j)) ∨ st.pc = Kraken.label! idExhaustedLabel

/-- **The named ends of a turn**: a failed allocation, a refusal, or an end of a worker's start, in `W`. -/
def TurnEnd [Host] (k : Nat) (W : MachineState → Prop) (st : MachineState) : Prop :=
  AllocStop st ∨ TurnRefused k st ∨ W st

/-- **After a refusal the run reaches `E`**, from the states in which a turn can meet it. -/
structure RefusalStops [Host] (rt : Runtime) (Sc off k : Nat) (tb : BitVec 64) (A : Attrs) (E : MachineState → Prop) : Prop where
  ids : IdExhaustedStops E
  sites : ∀ j ∈ [646, 657, 694], RefusalSite k E j
  thread : ∀ σ c P T m p wp, ClosurePre rt Sc σ c P T m → SpawnReady Sc σ c P tb m →
    RefusedTwice k rt Sc σ c P tb off T m p wp A E ∧ CreateFails k rt Sc σ c P tb off T m p wp A E

/-- **`RefusalStops` where a refused thread's call is known**: a possible run to the state made the call of `pthread_create`, or the second one of `pthread_attr_setstacksize`, and it returned an error. -/
structure RefusalStopsBy [Host] (rt : Runtime) (Sc off k : Nat) (tb : BitVec 64) (A : Attrs) (E : MachineState → Prop) : Prop where
  ids : IdExhaustedStops E
  sites : ∀ j ∈ [646, 657, 694], RefusalSite k E j
  thread : ∀ σ c P T m p wp, ClosurePre rt Sc σ c P T m → SpawnReady Sc σ c P tb m →
    RefusedTwiceBy k rt Sc σ c P tb off T m p wp A E ∧ CreateFailsBy k rt Sc σ c P tb off T m p wp A E

/-- **`RefusalStopsBy` with the cause of the other refusals too**: the call behind each assertion, and the counter of the thread ids at its end. -/
structure RefusalStopsKnown [Host] (rt : Runtime) (Sc off k : Nat) (tb : BitVec 64) (A : Attrs) (E : MachineState → Prop) : Prop where
  ids : IdExhaustedAt k E
  sites : ∀ j ∈ [646, 657, 694], RefusalSiteBy k E j
  thread : ∀ σ c P T m p wp, ClosurePre rt Sc σ c P T m → SpawnReady Sc σ c P tb m →
    RefusedTwiceBy k rt Sc σ c P tb off T m p wp A E ∧ CreateFailsBy k rt Sc σ c P tb off T m p wp A E

/-- **The code of the thread loop and of the functions that it calls**: the closure's at `k`. -/
structure LoopPlaced [Host] (k : Nat) : Prop where
  closure : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k
  spawn : SpawnPlaced
  fmt : Fmt.FmtPlaced
  getenv : ∃ g, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Getenv0.code g

end

public section

variable [Host] {rt : Runtime} {Sc S0 k : Nat} {σ : RtState} {c P tb p wp : BitVec 64} {off T : Nat} {m : MachineData}
  {A : Attrs} {K : PthreadKeys} {Sw lib : Nat} {E W : MachineState → Prop}

/-- **`pthread_create`'s call in a turn.** -/
theorem create_call (hcr : PthreadCreateSpec E rt K A Sc Sw lib off (Kraken.label! threadStartLabel))
    (hw : WorkerStartSpec E rt K Sc Sw off) (hst : StackLeft rt Sc Sw lib) (h : ClosurePre rt Sc σ c P T m)
    (hs : SpawnReady Sc σ c P tb m) : CreateCall k rt Sc σ c P tb off T m p wp A E := by
  intro i tbs t s f pk nm e l n σ1 R st hi1 hiT a
  obtain ⟨h0, h1⟩ := hst
  have hB : startStack rt ≤ threadStack Sc Sw := by
    unfold startStack threadStack
    omega
  have hn : threadStack Sc Sw ≤ usableStack lib n := by
    have h2 := a.asked
    unfold usableStack
    unfold spawnDefaultStack at h2
    omega
  exact create_at hcr hw hB h hs (worker_facts h hs) hi1 hiT hn a

/-- **One turn of the thread loop with what follows it, at one entry of the closure**: a failed allocation, an end of a worker's start (`W`)
and the used up ids are in `E`, and each call that may fail has its gate. -/
theorem spawnTurn_then_at (hp : LoopPlaced k) (H : SpawnExternal rt Sc S0 off A K Sw lib W) (hA : ∀ st, AllocStop st → E st)
    (hW : ∀ st, W st → E st) (hI : IdExhaustedAt k E) (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hG : TurnGates k rt Sc σ c P tb off T m p wp A E) (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc)
    (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (hln : CxaThreadAtexitLinked) : SpawnTurnThenAt rt Sc off k tb E σ c P T m p wp := by
  have hf := spawnFns hp.spawn hp.fmt hS hS' hmal hre hmc hcxa
  obtain ⟨g, hg⟩ := hp.getenv
  exact spawnTurn_of_at
    { placed := hp.closure, ids := hI, alloc := hA, stack := by omega
      format := hf.name, getenv := getenv0_unset hg H.getenv (by omega), new := hf.new, reg := hf.register
      drop := hf.drop, malloc := hmal.up (by omega), libc := H.libc, cxa := hln }
    h hs ⟨fun i tbs t s f pk nm e l n σ1 R st h1 h2 a ↦
      (create_call H.create H.worker H.stack h hs i tbs t s f pk nm e l n σ1 R st h1 h2 a).mono fun _ h' ↦ h'.imp_left (hW _), hG⟩

/-- **One turn of the thread loop with what follows it**, at every entry of the closure. -/
theorem spawnTurn_then (hp : LoopPlaced k) (H : SpawnExternal rt Sc S0 off A K Sw lib W) (hA : ∀ st, AllocStop st → E st)
    (hW : ∀ st, W st → E st) (hI : IdExhaustedAt k E)
    (hG : ∀ σ c P T m p wp, ClosurePre rt Sc σ c P T m → SpawnReady Sc σ c P tb m → TurnGates k rt Sc σ c P tb off T m p wp A E) (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc)
    (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (hln : CxaThreadAtexitLinked) : SpawnTurnThen rt Sc off k tb E := fun σ c P T m p wp h hs ↦
  spawnTurn_then_at hp H hA hW hI h hs (hG σ c P T m p wp h hs) hS hS' hmal hre hmc hcxa hln

/-- The gates for a larger set of ends, from what leads each refusal to `E`. -/
theorem turnGates_of_known {E' : MachineState → Prop} (hE : ∀ st, E st → E' st) (hsite : ∀ j ∈ [646, 657, 694], RefusalSiteBy k E j)
    (hthr : RefusedTwiceBy k rt Sc σ c P tb off T m p wp A E ∧ CreateFailsBy k rt Sc σ c P tb off T m p wp A E) :
    TurnGates k rt Sc σ c P tb off T m p wp A E' where
  init := gate_of_callback fun st ⟨h1, h2⟩ c r h0 hc he h3 h4 hC r1 r2 ↦
    (hsite 646 (by simp) st h1 h2 (.inl ⟨rfl, c, fun h' ↦ h0 (hE _ h'), hc, he, r, ⟨h3.trans he.symm, h4, hC⟩, r1, r2⟩)).mono hE
  size := gate_of_callback fun st ⟨h1, h2⟩ c r h0 hc he h3 h4 hC r1 r2 ↦
    (hsite 657 (by simp) st h1 h2 (.inr (.inl ⟨rfl, c, fun h' ↦ h0 (hE _ h'), hc, he, r, ⟨h3.trans he.symm, h4, hC⟩, r1, r2⟩))).mono hE
  again := gate_of_callback fun st ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, a1, a2, a3, a4, a5⟩ c r h0 hc he h3 h4 hC r1 r2 ↦
    (hthr.1 _ _ _ _ _ _ _ _ _ _ _ _ _ st a1 a2 a3 a4 a5 ⟨c, fun h' ↦ h0 (hE _ h'), hc, he, r, ⟨h3.trans he.symm, h4, hC⟩, r1, r2⟩).mono hE
  destroy := gate_of_callback fun st ⟨h1, h2⟩ c r h0 hc he h3 h4 hC r1 r2 ↦
    (hsite 694 (by simp) st h1 h2 (.inr (.inr ⟨rfl, c, fun h' ↦ h0 (hE _ h'), hc, he, r, ⟨h3.trans he.symm, h4, hC⟩, r1, r2⟩))).mono hE
  gate := gate_of_callback fun st ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, a1, a2, a3, a4, a5⟩ c r h0 hc he h3 h4 hC r1 r2 ↦
    (hthr.2 _ _ _ _ _ _ _ _ _ _ _ _ _ st a1 a2 a3 a4 a5 ⟨c, fun h' ↦ h0 (hE _ h'), hc, he, r, ⟨h3.trans he.symm, h4, hC⟩, r1, r2⟩).mono hE

/-- **One turn of the thread loop at one entry of the closure, its ends in `E`**: a failed allocation and an end of a worker's start (`W`) are
in `E`, and a refusal leads there; for each refusal a possible run to the state made the call that failed, and for the used up ids the
counter is known. -/
theorem spawnTurn_known_at (hp : LoopPlaced k) (H : SpawnExternal rt Sc S0 off A K Sw lib W) (hA : ∀ st, AllocStop st → E st)
    (hW : ∀ st, W st → E st) (hI : IdExhaustedAt k E) (hsite : ∀ j ∈ [646, 657, 694], RefusalSiteBy k E j)
    (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hthr : RefusedTwiceBy k rt Sc σ c P tb off T m p wp A E ∧ CreateFailsBy k rt Sc σ c P tb off T m p wp A E) (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc)
    (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (hln : CxaThreadAtexitLinked) : SpawnTurnAt rt Sc off k tb E σ c P T m p wp := by
  intro i h1 h2 σ1 tbs st hpc hi
  exact spawnTurn_then_at (E := fun st' ↦ (st'.pc = Host.addrOf (k + 123) ∧ ∃ σ2 tbs', SpawnInv rt Sc σ c P tb off T m p wp (i + 1) σ2 tbs' st'.data) ∨ E st') hp H
    (fun _ h ↦ .inr (hA _ h)) (fun _ h ↦ .inr (hW _ h)) (fun st a1 a2 a3 a4 ↦ (hI st a1 a2 a3 a4).mono fun _ h ↦ .inr h) h hs
    (turnGates_of_known (fun _ h ↦ .inr h) hsite hthr) hS hS' hmal hre hmc hcxa hln i h1 h2 σ1 tbs st hpc hi fun _ h ↦ .done _ (.inl h)

/-- **One turn of the thread loop, its ends in `E`**: a failed allocation and an end of a worker's start (`W`) are in `E`, and a
refusal leads there; for each refusal a possible run to the state made the call that failed, and for the used up ids the counter is known. -/
theorem spawnTurn_known (hp : LoopPlaced k) (H : SpawnExternal rt Sc S0 off A K Sw lib W) (hA : ∀ st, AllocStop st → E st)
    (hW : ∀ st, W st → E st) (hR : RefusalStopsKnown rt Sc off k tb A E) (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc)
    (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (hln : CxaThreadAtexitLinked) : SpawnTurnOr rt Sc off k tb E := fun σ c P T m p wp h hs ↦
  spawnTurn_known_at hp H hA hW hR.ids hR.sites h hs (hR.thread σ c P T m p wp h hs) hS hS' hmal hre hmc hcxa hln

/-- **The same where only a refused thread's call is asked.** -/
theorem spawnTurn_by (hp : LoopPlaced k) (H : SpawnExternal rt Sc S0 off A K Sw lib W) (hA : ∀ st, AllocStop st → E st)
    (hW : ∀ st, W st → E st) (hR : RefusalStopsBy rt Sc off k tb A E) (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc)
    (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (hln : CxaThreadAtexitLinked) : SpawnTurnOr rt Sc off k tb E :=
  spawnTurn_known hp H hA hW ⟨hR.ids.at, fun j hj st h1 h2 _ ↦ hR.sites j hj st h1 h2, hR.thread⟩ hS hS' hmal hre hmc hcxa hln

/-- **One turn of the thread loop, its ends in `E`**: a failed allocation and an end of a worker's start (`W`) are in `E`, and a
refusal leads there. -/
theorem spawnTurn_or (hp : LoopPlaced k) (H : SpawnExternal rt Sc S0 off A K Sw lib W) (hA : ∀ st, AllocStop st → E st)
    (hW : ∀ st, W st → E st) (hR : RefusalStops rt Sc off k tb A E) (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc)
    (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (hln : CxaThreadAtexitLinked) : SpawnTurnOr rt Sc off k tb E :=
  spawnTurn_by hp H hA hW
    { ids := hR.ids, sites := hR.sites
      thread := fun σ c P T m p wp h hs ↦ ⟨fun i tbs t s f pk nm e l v x σ1 R st a1 a2 a3 a4 a5 _ ↦ (hR.thread σ c P T m p wp h hs).1 i tbs t s f pk nm e l v x σ1 R st a1 a2 a3 a4 a5,
        fun i tbs t s f pk nm e l v x σ1 R st a1 a2 a3 a4 a5 _ ↦ (hR.thread σ c P T m p wp h hs).2 i tbs t s f pk nm e l v x σ1 R st a1 a2 a3 a4 a5⟩ } hS hS' hmal hre hmc hcxa hln

/-- **One turn of the thread loop with named ends only**: no premise about what follows a refusal. -/
theorem spawnTurn_named (hp : LoopPlaced k) (H : SpawnExternal rt Sc S0 off A K Sw lib W) (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc)
    (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (hln : CxaThreadAtexitLinked) : SpawnTurnOr rt Sc off k tb (TurnEnd k W) :=
  spawnTurn_or hp H (fun _ ↦ .inl) (fun _ h ↦ .inr (.inr h))
    { ids := fun _ h _ _ _ ↦ .done _ (.inr (.inl (.inr h)))
      sites := fun j hj _ h _ ↦ .done _ (.inr (.inl (.inl ⟨j, by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega, h⟩)))
      thread := fun _ _ _ _ _ _ _ _ _ ↦
        ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ ↦ .done _ (.inr (.inl (.inl ⟨700, by simp, h⟩))),
          fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ ↦ .done _ (.inr (.inl (.inl ⟨675, by simp, h⟩)))⟩ } hS hS' hmal hre hmc
    hcxa hln

/-- **The three assertions stop**: each calls `core::panicking::assert_failed`. So `RefusalStops.sites` holds with stop entries. -/
theorem sites_stop (hp : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k) :
    ∀ j ∈ [646, 657, 694], RefusalSite k AtStop j := by
  intro j hj st hpc h8
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact StopSite.stop_call_to (d' := 651) hp s646 hpc h8 fun lf hlf ↦ by
      obtain rfl := List.mem_singleton.mp hlf
      exact ⟨_, rfl, fun _ h _ ↦ ⟨_, by simp [stopEntries], h⟩⟩
  · exact StopSite.stop_call_to (d' := 663) hp s657 hpc h8 fun lf hlf ↦ by
      obtain rfl := List.mem_singleton.mp hlf
      exact ⟨_, rfl, fun _ h _ ↦ ⟨_, by simp [stopEntries], h⟩⟩
  · exact StopSite.stop_call_to (d' := 699) hp s694 hpc h8 fun lf hlf ↦ by
      obtain rfl := List.mem_singleton.mp hlf
      exact ⟨_, rfl, fun _ h _ ↦ ⟨_, by simp [stopEntries], h⟩⟩

/-- **`PoolInitSpec` of the pinned setup at every thread count**, from placed code, the contracts of `Contracts` and the premises
`SpawnExternal` and `hR`: the used up thread ids, a refused thread and a stack size refused twice lead to a stop entry. -/
theorem poolInitSpec_of_external {k0 : Nat} (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp : LoopPlaced k) (H : SpawnExternal rt Sc S0 off A K Sw lib AtStop)
    (hR : IdExhaustedStops AtStop ∧ ∀ σ c P T m p wp, ClosurePre rt Sc σ c P T m → SpawnReady Sc σ c P tb m →
      RefusedTwice k rt Sc σ c P tb off T m p wp A AtStop ∧ CreateFails k rt Sc σ c P tb off T m p wp A AtStop) (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc)
    (honce : OnceCallSpec rt (Sc + 736)) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hpos : PosixMemalignSpec rt Sc)
    (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0) (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") :
    PoolInitSpec rt (initStack Sc) tb off := by
  intro σ T m h
  obtain rfl : σ.tls 0 = tb := h.2.1
  have hmal' := hmal.up (S' := Sc) (by omega)
  have hT : 1 ≤ T := (Entry.of_pre h).topo.elim fun _ h ↦ h.elim fun _ h ↦ h.2.2.2.2
  have key : PoolInitSpecAt rt (initStack Sc) (σ.tls 0) off T := by
    rcases Nat.lt_or_ge T 2 with hT2 | hT2
    · obtain rfl : T = 1 := by omega
      exact poolInit_one hp0 hp.closure honce hmal' hpos
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -⟩ := h
      exact poolInit_many hp0 hp.closure honce hmal' hpos htls hplt
        (spawnTurn_or hp H (fun _ ↦ AllocStop.atStop) (fun _ h ↦ h) ⟨hR.1, sites_stop hp.closure, hR.2⟩ hS hS' hmal hre hmc hcxa
          (h15 hT2).1) hT2
  exact (key σ m h).mono fun _ h' ↦ h'.imp_left fun ⟨a, b, c⟩ ↦ ⟨a, b, c.1⟩

end

#guard_axioms spawnTurn_then_at
#guard_axioms spawnTurn_known_at
#guard_axioms spawnTurn_known
#guard_axioms spawnTurn_by
#guard_axioms spawnTurn_named
#guard_axioms poolInitSpec_of_external

end ProverAsm.Runtime.X64.PoolInit
