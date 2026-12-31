module

public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain
public import ProverAsm.Runtime.LibcWitness.Pinned.TopoStop
public import ProverAsm.Runtime.LibcWitness.Threads.Refuse
public import ProverAsm.Runtime.X64.PoolInit.Library
import ProverAsm.Runtime.LibcWitness.Pinned.Drain
import ProverAsm.Heavy

/-!
# The premises of a cold setup hold together, on a host whose library makes no thread (x86-64)

`ColdPlaced`: the pinned code of the two setups, of `Once::call`, of `drain` and of all that the thread loop calls; the witness's C library
with a `pthread_create` that refuses (`Threads/Code.lean`); and a jump to `abort` at three labels whose functions are not in the package: a
worker's start routine, the report of used up thread ids, the drop of a start block.

`cold_contracts`: on each such host, for a library budget `Sl` and `lib` bytes kept of a thread's stack within 2 MiB, there are
budgets for which all of this holds at once:

- `SpawnExternal` and the two premises about the code after a refusal;
- `RuntimeContracts` at the runtime's own budget `B`, **the contract of `POOL`'s setup being that of the pinned code**, not empty;
- the setup with its named ends (`PoolInitIn (PoolEnd k AtStop)`) at `B`;
- the end theorem's bound `B + 51888 ≤ Sw`.

**What it shows**: these premises do not contradict each other, nor the placed code. **What it does not show**: a cold start that succeeds.
With two threads or more this setup never returns, as no thread is made; with `TOPOLOGY` fresh its setup stops too. The three functions
are stand-ins, the library is not glibc, and `drain` is run by one thread. So it may not supply `RuntimeContracts` for a real process.
-/

namespace ProverAsm.Runtime.LibcWitness.Threads

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Runtime.LibcWitness.TopoStop (codeI codeC codeP codeO)

@[expose] public section

/-- **The code of the host.** `N`: the labels of the library's stand-ins for pinned functions, which are not called here. -/
structure ColdPlaced [Host] (k : Nat) : Prop where
  setup : SetupPlaced k
  drain : ∃ i, NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelDrain.code i
  topo : (∃ i, NativeRustcX64.Placed codeI i) ∧ (∃ i, NativeRustcX64.Placed codeC i) ∧ (∃ i, NativeRustcX64.Placed codeP i) ∧
    ∃ i, NativeRustcX64.Placed codeO i
  libc : ∃ N i, NativeRustcX64.Placed (libcOf N) i ∧ (libcOf N).all noZmmsDf = true
  memcpy : ∃ i, NativeRustcX64.Placed Common.Memcpy.code i
  memset : ∃ i, NativeRustcX64.Placed Common.Memset.code i
  getenv : ∃ i, NativeRustcX64.Placed getenvCode i
  opens : TopoStop.OpenStops
  affinity : ∃ i, NativeRustcX64.Placed (stopAt "sched_getaffinity") i
  threads : (∃ i, NativeRustcX64.Placed attrInitCode i) ∧ (∃ i, NativeRustcX64.Placed attrStackCode i) ∧
    (∃ i, NativeRustcX64.Placed attrDestroyCode i) ∧ (∃ i, NativeRustcX64.Placed detachCode i) ∧
    (∃ i, NativeRustcX64.Placed sysconfCode i) ∧ (∃ i, NativeRustcX64.Placed dlsymCode i) ∧
    (∃ i, NativeRustcX64.Placed minStackCode i) ∧ ∃ i, NativeRustcX64.Placed createCode i
  start : ∃ i, NativeRustcX64.Placed (stopAt threadStartLabel) i
  ids : ∃ i, NativeRustcX64.Placed (stopAt idExhaustedLabel) i
  dropInit : ∃ i, NativeRustcX64.Placed (stopAt dropInitLabel) i

/-- No thread, so no key. -/
def noKeys : PthreadKeys := ⟨fun _ _ _ ↦ False, fun _ ↦ 0, fun _ _ _ _ h _ ↦ h⟩

end

public section

variable [Host] {k : Nat}

/-- The premises of a cold setup, with the stacks as given: `cold_contracts` takes those of `budgets_fit`. Two hosts with this code have them with the same stacks. -/
theorem cold_contracts_at (hp : ColdPlaced k) (hcur : ∀ B, (wrt B).current = addrOf currentDtpoffLabel) (htn : NoWrap (addrOf topologyLabel) topoBytes) (hP : addrOf poolLabel ≠ 0) {Sl lib Sc B Sw : Nat}
    (h1 : Sl + 400 ≤ Sc) (h2 : 416 ≤ Sc) (h3 : Sc + 896 ≤ B) (h5 : B + 51888 ≤ Sw) (h6 : B = Sl + 1312) (hstk : ∀ rt : Runtime, rt.budget = B → ProverAsm.Runtime.Spawn.StackLeft rt Sc Sw lib) (off : Nat) :
      SpawnExternal (wrt B) Sc Sl off refAttrs noKeys Sw lib AtStop ∧
      (IdExhaustedStops AtStop ∧ ∀ σ c P T m p wp, ClosurePre (wrt B) Sc σ c P T m →
        SpawnReady Sc σ c P (BitVec.ofNat 64 tlsBase) m →
          RefusedTwice k (wrt B) Sc σ c P (BitVec.ofNat 64 tlsBase) off T m p wp refAttrs AtStop ∧
          CreateFails k (wrt B) Sc σ c P (BitVec.ofNat 64 tlsBase) off T m p wp refAttrs AtStop) ∧
      RuntimeContracts (wrt B) (wrt B).budget Sw (BitVec.ofNat 64 tlsBase)
        (BitVec.ofNat 64 tlsBase + addrOf workerIdDtpoffLabel) off ∧
      ProverX64V3Clmul.DispKit.PoolInitIn (PoolEnd k AtStop) (wrt B) (wrt B).budget (BitVec.ofNat 64 tlsBase) off := by
  obtain ⟨_, hon⟩ := hp.setup.once
  obtain ⟨_, hdr⟩ := hp.drain
  obtain ⟨⟨_, t1⟩, ⟨_, t2⟩, ⟨_, t3⟩, ⟨_, t4⟩⟩ := hp.topo
  obtain ⟨N, _, hlib, hno⟩ := hp.libc
  obtain ⟨_, hmc⟩ := hp.memcpy
  obtain ⟨_, hms⟩ := hp.memset
  obtain ⟨_, hge⟩ := hp.getenv
  obtain ⟨_, haf⟩ := hp.affinity
  obtain ⟨⟨_, a1⟩, ⟨_, a2⟩, ⟨_, a3⟩, -, ⟨_, a5⟩, ⟨_, a6⟩, ⟨_, a7⟩, ⟨_, a8⟩⟩ := hp.threads
  obtain ⟨_, hst⟩ := hp.start
  obtain ⟨_, hid⟩ := hp.ids
  obtain ⟨_, hdi⟩ := hp.dropInit
  have C := cContracts (B := B) (S := Sl) hlib hno hmc hms
  have L : LibraryAt (wrt B) Sl (BitVec.ofNat 64 tlsBase) := ⟨C.memcpy, C.memmove, C.memset, C.bcmp, C.malloc, C.calloc, C.realloc,
    C.memalign, C.free, C.futexWake, C.tls, C.plt, C.log10, C.cxa⟩
  have hlc : SpawnLibc (wrt B) refAttrs Sc := spawnLibc_threads a1 a2 a3 a5 a6 a7
  have H : SpawnExternal (wrt B) Sc Sl off refAttrs noKeys Sw lib AtStop :=
    ⟨hlc, create_refuses a8, getenv_unset hge _, hstk _ rfl, start_stops hst fun _ h ↦ ⟨"abort", by decide +kernel, h⟩⟩
  have hR : IdExhaustedStops AtStop ∧ ∀ σ c P T m p wp, ClosurePre (wrt B) Sc σ c P T m →
      SpawnReady Sc σ c P (BitVec.ofNat 64 tlsBase) m →
        RefusedTwice k (wrt B) Sc σ c P (BitVec.ofNat 64 tlsBase) off T m p wp refAttrs AtStop ∧
        CreateFails k (wrt B) Sc σ c P (BitVec.ofNat 64 tlsBase) off T m p wp refAttrs AtStop :=
    ⟨ids_stop hid, fun _ _ _ _ _ _ _ h hs ↦ ⟨refused_twice hp.setup.loop.closure hdi hlc.attrDestroy h hs,
      create_fails hp.setup.loop.closure hdi h⟩⟩
  have hT : TopologyInitSpec (wrt B) B (BitVec.ofNat 64 tlsBase) :=
    TopoStop.topologyInit_witness hlib hno hmc hms hon t1 t2 t3 t4 hp.opens haf (by omega)
  exact ⟨H, hR, runtimeContracts_of_library hp.setup L h1 h2 h3 ⟨Nat.le_refl _, hcur B, fun _ ↦ trivial⟩ rfl hT
    (fun _ _ _ ↦ drain_code hlib hno hmc hms hon hdr htn) (Nat.le_trans (Nat.le_add_right B 51888) h5) H hR,
    poolInitIn_of_library hp.setup L h1 h2 h3 hP H⟩

/-- **The premises of a cold setup hold together** on each host with this code, `POOL` not at the address `0`. -/
theorem cold_contracts (hp : ColdPlaced k) (hcur : ∀ B, (wrt B).current = addrOf currentDtpoffLabel)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hP : addrOf poolLabel ≠ 0) {Sl lib : Nat} (hl : Sl + lib + 53664 ≤ 2097152)
    (off : Nat) : ∃ Sc B Sw, B = Sl + 1312 ∧ B + 51888 ≤ Sw ∧
      SpawnExternal (wrt B) Sc Sl off refAttrs noKeys Sw lib AtStop ∧
      (IdExhaustedStops AtStop ∧ ∀ σ c P T m p wp, ClosurePre (wrt B) Sc σ c P T m →
        SpawnReady Sc σ c P (BitVec.ofNat 64 tlsBase) m →
          RefusedTwice k (wrt B) Sc σ c P (BitVec.ofNat 64 tlsBase) off T m p wp refAttrs AtStop ∧
          CreateFails k (wrt B) Sc σ c P (BitVec.ofNat 64 tlsBase) off T m p wp refAttrs AtStop) ∧
      RuntimeContracts (wrt B) (wrt B).budget Sw (BitVec.ofNat 64 tlsBase)
        (BitVec.ofNat 64 tlsBase + addrOf workerIdDtpoffLabel) off ∧
      ProverX64V3Clmul.DispKit.PoolInitIn (PoolEnd k AtStop) (wrt B) (wrt B).budget (BitVec.ofNat 64 tlsBase) off := by
  obtain ⟨Sc, B, Sw, h1, h2, h3, -, h5, h6, hstk⟩ := budgets_fit hl
  exact ⟨Sc, B, Sw, h6, h5, cold_contracts_at hp hcur htn hP h1 h2 h3 h5 h6 hstk off⟩

end

#guard_axioms cold_contracts

end ProverAsm.Runtime.LibcWitness.Threads
