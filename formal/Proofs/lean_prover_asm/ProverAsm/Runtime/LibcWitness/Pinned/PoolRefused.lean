module

public import ProverAsm.Runtime.LibcWitness.Pinned.Drain
public import ProverAsm.Runtime.LibcWitness.Pinned.PoolStubs
public import ProverAsm.Runtime.X64.PoolInit.TurnPool
import ProverAsm.Runtime.X64.PoolInit.TurnImage
import ProverAsm.Runtime.X64.Spawn.Getenv
import ProverAsm.Heavy

/-!
# The runtime's contracts beside the pinned setup of `POOL`, at a first call

On each host that places the witness's C library, the pinned functions and the stand-ins `PoolStubs`:

- `poolInit_refused`: the pinned setup of `POOL` meets `PoolInitSpec`, at every thread count, with `1312` bytes of stack
  or more;
- `runtime_refused`: all of `RuntimeContracts` holds for the runtime `wrt B`, from the contract of `TOPOLOGY`'s setup
  alone (`TopoStop.topologyInit_witness` has it on a host with its own stand-ins).

The runtime is not one that already has its pool (`pooled`): the precondition of `POOL`'s setup, that no worker exists
yet, is not excluded here.

**What this shows**: the contracts can hold together at a first call. With two threads or more no run of the setup makes a
thread or returns: `pthread_attr_init` returns an error number, the pinned code goes to its assertion on that result, and
`assert_failed` is a stop entry, which the contract permits.

**What it does not show**: a successful cold run, or anything of the installed C library. `pthread_create` and the start of
a worker are never reached, so no contract of them is used. The function for used up thread ids is a stand-in that stops
(`idExhausted_stops`). Whether a state meets the precondition on such a host is not said here. `drain` is run by one thread
(`Pinned/Drain.lean`), so this may not supply `RuntimeContracts` to a theorem about the real process.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn NativeRustc.ElfWitness
open ProverAsm.Runtime.LibcWitness (PoolStubs refusedAttrs spawnLibc_refused getenv_unset idExhausted_stops)

public section

variable [Host] {rt : Runtime} {Sc S k k0 : Nat} {tb : BitVec 64} {off : Nat}

/-- **One turn of the thread loop where the attributes are refused**: it stops. The three statements about what follows an
initialized attribute are empty. -/
theorem spawnTurn_refused (hp : LoopPlaced k) (hs : PoolStubs) (hS : 416 ≤ Sc) (hmal : ∀ S, MallocSpec rt S)
    (hre : ReallocSpec rt 0) (hmc : MemcpySpec 0) (hcxa : CxaThreadAtexitSpec rt 0) (hln : CxaThreadAtexitLinked) :
    SpawnTurnOr rt Sc off k tb AtStop := by
  have hf := spawnFns hp.spawn hp.fmt (S := Sc) (S0 := 0) (by omega) hS (hmal 0) hre hmc hcxa
  obtain ⟨g, hg⟩ := hp.getenv
  obtain ⟨_, hge⟩ := hs.getenv
  obtain ⟨_, hid⟩ := hs.exhausted
  exact spawnTurn_of (A := refusedAttrs)
    { placed := hp.closure, ids := idExhausted_stops hid, alloc := fun _ ↦ AllocStop.atStop, sites := sites_stop hp.closure
      stack := by omega, format := hf.name, getenv := getenv0_unset hg (getenv_unset (S := 0) hge _) (by omega)
      new := hf.new, reg := hf.register, drop := hf.drop, malloc := hmal Sc, libc := spawnLibc_refused hs, cxa := hln }
    fun _ _ _ _ _ _ _ _ _ ↦
      ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ↦ False.elim h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a ↦ False.elim a.size,
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ↦ False.elim h⟩

/-- **`PoolInitSpec` of the pinned setup where the attributes are refused**, from contracts that hold at each stack. -/
theorem poolInitSpec_refused (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0) (hp : LoopPlaced k)
    (hs : PoolStubs) (hS : 1312 ≤ S) (honce : ∀ S, OnceCallSpec rt S) (hmal : ∀ S, MallocSpec rt S)
    (hpos : ∀ S, PosixMemalignSpec rt S) (hre : ReallocSpec rt 0) (hmc : MemcpySpec 0) (hcxa : CxaThreadAtexitSpec rt 0)
    (htls : ∀ S, TlsGetAddrSpec rt S tb) (hplt : PltJmp "__tls_get_addr") : PoolInitSpec rt S tb off := by
  obtain ⟨Sc, rfl⟩ : ∃ Sc, S = initStack Sc := ⟨S - 896, by
    simp only [initStack, onceFrame]
    omega⟩
  have hSc : 416 ≤ Sc := by
    simp only [initStack, onceFrame] at hS
    omega
  intro σ T m h
  obtain rfl : σ.tls 0 = tb := h.2.1
  have hT : 1 ≤ T := (Entry.of_pre h).topo.elim fun _ h ↦ h.elim fun _ h ↦ h.2.2.2.2
  have key : PoolInitSpecAt rt (initStack Sc) (σ.tls 0) off T := by
    rcases Nat.lt_or_ge T 2 with hT2 | hT2
    · obtain rfl : T = 1 := by omega
      exact poolInit_one hp0 hp.closure (honce _) (hmal _) (hpos _)
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -⟩ := h
      exact poolInit_many hp0 hp.closure (honce _) (hmal _) (hpos _) (htls _) hplt
        (spawnTurn_refused hp hs hSc hmal hre hmc hcxa (h15 hT2).1) hT2
  exact (key σ m h).mono fun _ h' ↦ h'.imp_left fun ⟨a, b, c⟩ ↦ ⟨a, b, c.1⟩

end

end ProverAsm.Runtime.X64.PoolInit

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Isa ProverX64V3Clmul.Pool

public section

variable [Host] {k kc ks ko kd k0 k1 B S off : Nat} {N : Names}

/-- **The pinned setup of `POOL` meets its contract beside the witness's C library**, for the runtime `wrt B` with no pool. With two
threads or more every run stops at the refused attributes. -/
theorem poolInit_refused (hp : NativeRustcX64.Placed (libcOf N) k) (hno : (libcOf N).all noZmmsDf = true)
    (hc : NativeRustcX64.Placed Common.Memcpy.code kc) (hs : NativeRustcX64.Placed Common.Memset.code ks)
    (ho : NativeRustcX64.Placed OnceCall.code ko) (h0 : NativeRustcX64.Placed ParallelPoolClosure0.code k0)
    (h1 : X64.PoolInit.LoopPlaced k1) (hst : PoolStubs) (hS : 1312 ≤ S) :
    PoolInitSpec (wrt B) S (BitVec.ofNat 64 tlsBase) off :=
  have C (S : Nat) : CContracts (wrt B) S (BitVec.ofNat 64 tlsBase) := cContracts hp hno hc hs
  X64.PoolInit.poolInitSpec_refused h0 h1 hst hS (fun _ ↦ OnceWalk.onceCall_spec ho) (fun S ↦ (C S).malloc)
    (fun S ↦ (C S).memalign) (C 0).realloc (C 0).memcpy (C 0).cxa (fun S ↦ (C S).tls) (C 0).plt

/-- **All of the runtime's contracts beside the pinned setup of `POOL`, for a process with no pool**, from the contract of
`TOPOLOGY`'s setup. The contracts can hold together at a first call; this is no example of a cold run that succeeds. -/
theorem runtime_refused (hp : NativeRustcX64.Placed (libcOf N) k) (hno : (libcOf N).all noZmmsDf = true)
    (hc : NativeRustcX64.Placed Common.Memcpy.code kc) (hs : NativeRustcX64.Placed Common.Memset.code ks)
    (ho : NativeRustcX64.Placed OnceCall.code ko) (hd : NativeRustcX64.Placed ParallelDrain.code kd)
    (h0 : NativeRustcX64.Placed ParallelPoolClosure0.code k0) (h1 : X64.PoolInit.LoopPlaced k1) (hst : PoolStubs)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hf : RuntimeFits (wrt B) S) (hS : 1312 ≤ S)
    (hT : TopologyInitSpec (wrt B) S (BitVec.ofNat 64 tlsBase)) (Sw : Nat) :
    RuntimeContracts (wrt B) S Sw (BitVec.ofNat 64 tlsBase) (BitVec.ofNat 64 tlsBase + addrOf workerIdDtpoffLabel) off :=
  runtime_of_setups hp hno hc hs ho hd htn hf hT (poolInit_refused hp hno hc hs ho h0 h1 hst hS) Sw

end

#guard_axioms poolInit_refused
#guard_axioms runtime_refused

end ProverAsm.Runtime.LibcWitness
