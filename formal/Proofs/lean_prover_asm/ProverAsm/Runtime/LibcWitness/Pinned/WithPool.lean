module

public import ProverAsm.Runtime.LibcWitness.Pinned.Drain
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.Mono

/-!
# The runtime's contracts in a process that has its pool

`pooled rt` is the runtime `rt` in a process whose pool is there: its invariant also says that the pool's
worker `1` exists (`tls 1 ≠ 0`). No call of the library changes the threads (`SameThreads`), so each contract of `rt`
holds for it.

- `poolInit_withPool`: the contract of `POOL`'s setup asks that no worker exists yet. So here it is EMPTY: no state
  meets its precondition, and it says nothing of the setup's code.
- `runtime_withPool`: all of `RuntimeContracts` holds for it beside the pinned code, from the contract of `TOPOLOGY`'s
  setup alone.

**What this shows, and what it does not.** It is conditional: IF the contract of `TOPOLOGY`'s setup holds at the stack
`S`, the premises on the runtime hold together beside the pinned code, for a call in a process that has a pool of two
threads or more (a warm call). It is no witness for a first call, nor for a
process with one thread: both have no worker. It says nothing of a run that creates the pool. `drain` is run by one
thread (`Pinned/Drain.lean`), so this may not supply `RuntimeContracts` to a theorem about the real process.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **The runtime `rt` in a process that has its pool**: the worker `1` exists. -/
def pooled (rt : Runtime) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := rt.pre
  Inv σ d := rt.Inv σ d ∧ σ.tls 1 ≠ 0
  inv_frame σ d d' h he := ⟨rt.inv_frame σ d d' h.1 he, h.2⟩
  inv_rec σ d h := rt.inv_rec σ d h.1
  inv_tls σ σ' d h h' := rt.inv_tls σ σ' d h.1 h'.1

end

public section

section
variable [Host] {rt : Runtime} {S n : Nat} {σ σ' : RtState} {G Rel : BitVec 64 → Prop} {m m' : MachineData}
  {p : BitVec 64} {al : BitVec 64 → Prop} {why : Prop}

theorem RtPre.withPool (h : RtPre rt S σ m) (ht : σ.tls 1 ≠ 0) : RtPre (pooled rt) S σ m := ⟨h.1, ⟨h.2.1, ht⟩, h.2.2⟩

theorem RtPre.of_withPool (h : RtPre (pooled rt) S σ m) : RtPre rt S σ m ∧ σ.tls 1 ≠ 0 := ⟨⟨h.1, h.2.1.1, h.2.2⟩, h.2.1.2⟩

/-- **The return of a call**: the threads are the same. -/
theorem RtPostRel.withPool (h : RtPostRel rt S σ σ' G Rel m m') (ht : σ.tls 1 ≠ 0) :
    RtPostRel (pooled rt) S σ σ' G Rel m m' :=
  let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨h1, ⟨h2, by rw [h7.1]; exact ht⟩, h3, h4, h5, h6, h7⟩

theorem RtPost.withPool (h : RtPost rt S σ σ' G m m') (ht : σ.tls 1 ≠ 0) : RtPost (pooled rt) S σ σ' G m m' :=
  RtPostRel.withPool h ht

theorem Allocated.withPool (h : Allocated rt S σ σ' m m' p n al why) (ht : σ.tls 1 ≠ 0) :
    Allocated (pooled rt) S σ σ' m m' p n al why := ⟨h.1.withPool ht, h.2⟩

end

section
variable [Host] {rt : Runtime} {S off : Nat} {tb : BitVec 64}

theorem MallocSpec.withPool (h : MallocSpec rt S) : MallocSpec (pooled rt) S := fun σ m ⟨hp, h1⟩ ↦
  have ⟨hp, ht⟩ := hp.of_withPool
  (h σ m ⟨hp, h1⟩).mono fun _ ⟨e1, e2, ⟨σ', ha⟩, e3⟩ ↦ ⟨e1, e2, ⟨σ', ha.withPool ht⟩, e3⟩

theorem CallocSpec.withPool (h : CallocSpec rt S) : CallocSpec (pooled rt) S := fun σ m ⟨hp, h1⟩ ↦
  have ⟨hp, ht⟩ := hp.of_withPool
  (h σ m ⟨hp, h1⟩).mono fun _ ⟨e1, e2, ⟨σ', ha, hz⟩, e3⟩ ↦ ⟨e1, e2, ⟨σ', ha.withPool ht, hz⟩, e3⟩

theorem ReallocSpec.withPool (h : ReallocSpec rt S) : ReallocSpec (pooled rt) S := fun σ n0 m ⟨hp, h1⟩ ↦
  have ⟨hp, ht⟩ := hp.of_withPool
  (h σ n0 m ⟨hp, h1⟩).mono fun _ ⟨e1, e2, ⟨σ', ha, hk⟩, e3⟩ ↦
    ⟨e1, e2, ⟨σ', ha.imp (fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2.withPool ht, a3⟩) fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2.withPool ht, a3⟩, hk⟩, e3⟩

theorem PosixMemalignSpec.withPool (h : PosixMemalignSpec rt S) : PosixMemalignSpec (pooled rt) S :=
  fun σ m ⟨⟨hp, h1⟩, h2⟩ ↦
  have ⟨hp, ht⟩ := hp.of_withPool
  (h σ m ⟨⟨hp, h1⟩, h2⟩).mono fun _ ⟨e1, e2, ⟨σ', ha, hk⟩, e3⟩ ↦
    ⟨e1, e2, ⟨σ', ha.imp (fun ⟨a1, q, a2, a3⟩ ↦ ⟨a1, q, a2.withPool ht, a3⟩) fun ⟨a1, a2, a3⟩ ↦
      ⟨a1, a2.withPool ht, a3⟩, hk⟩, e3⟩

theorem FreeSpec.withPool (h : FreeSpec rt S) : FreeSpec (pooled rt) S := fun σ n m ⟨⟨hp, h1⟩, h2⟩ ↦
  have ⟨hp, ht⟩ := hp.of_withPool
  (h σ n m ⟨⟨hp, h1⟩, h2⟩).mono fun _ ⟨e1, e2, ⟨σ', ha, hk⟩, e3⟩ ↦
    ⟨e1, e2, ⟨σ', ha.imp (fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2.withPool ht, a3⟩) fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2.withPool ht, a3⟩, hk⟩, e3⟩

theorem TlsGetAddrSpec.withPool (h : TlsGetAddrSpec rt S tb) : TlsGetAddrSpec (pooled rt) S tb := fun σ m ⟨hp, h1⟩ ↦
  have ⟨hp, ht⟩ := hp.of_withPool
  (h σ m ⟨hp, h1⟩).mono fun _ ⟨e1, e2, ⟨σ', ha, hk⟩, e3⟩ ↦ ⟨e1, e2, ⟨σ', ha.withPool ht, hk⟩, e3⟩

theorem CxaThreadAtexitSpec.withPool (h : CxaThreadAtexitSpec rt S) : CxaThreadAtexitSpec (pooled rt) S :=
  fun σ m hp h1 h2 ↦
  have ⟨hp, ht⟩ := hp.of_withPool
  (h σ m hp h1 h2).mono fun _ ↦ .imp_left fun ⟨e1, e2, ⟨σ', ha, hk⟩, e3⟩ ↦ ⟨e1, e2, ⟨σ', ha.withPool ht, hk⟩, e3⟩

theorem CxaReturnsSpec.withPool (h : CxaReturnsSpec rt S) : CxaReturnsSpec (pooled rt) S := fun σ m ⟨hp, h1⟩ ↦
  have ⟨hp, ht⟩ := hp.of_withPool
  (h σ m ⟨hp, h1⟩).mono fun _ ⟨e1, e2, ⟨⟨σ', ha, hk⟩, hx⟩, e3⟩ ↦ ⟨e1, e2, ⟨⟨σ', ha.withPool ht, hk⟩, hx⟩, e3⟩

theorem TopologyInitSpec.withPool (h : TopologyInitSpec rt S tb) : TopologyInitSpec (pooled rt) S tb :=
  fun σ m ⟨hp, h1⟩ ↦
  have ⟨hp, ht⟩ := hp.of_withPool
  (h σ m ⟨hp, h1⟩).mono fun _ h ↦ h.imp (fun ⟨e1, e2, σ', T, ha, hk⟩ ↦ ⟨e1, e2, σ', T, ha.withPool ht, hk⟩) id

/-- **The contract of `POOL`'s setup is empty in a process that has its pool**: it asks that no worker exists yet. This
says nothing of the setup's code. -/
theorem poolInit_withPool (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : PoolInitSpec (pooled rt) S tb off :=
  fun _ _ _ h ↦ absurd (h.2.2.1 1 (by decide)) h.1.2.1.2

end

namespace LibcWitness

variable [Host] {k kc ks ko kd B : Nat} {N : Names}

/-- The 14 contracts of the C library. -/
theorem CContracts.withPool {rt : Runtime} {S : Nat} {tb : BitVec 64} (h : CContracts rt S tb) :
    CContracts (pooled rt) S tb :=
  ⟨h.memcpy.of_inv fun σ d hi ↦ ⟨σ, d, hi.1, fun _ hq ↦ ⟨hq, rfl⟩⟩, h.memmove.of_inv fun σ d hi ↦ ⟨σ, d, hi.1, fun _ hq ↦ ⟨hq, rfl⟩⟩, h.memset.of_inv fun σ d hi ↦ ⟨σ, d, hi.1, fun _ hq ↦ ⟨hq, rfl⟩⟩, h.bcmp, h.malloc.withPool, h.calloc.withPool, h.realloc.withPool, h.memalign.withPool,
    h.free.withPool, h.futexWake, h.tls.withPool, h.plt, h.log10.of_inv fun σ _ hi ↦ ⟨σ, hi.1, fun _ hq ↦ hq⟩,
    h.cxa.withPool, h.cxaReturns.withPool⟩

/-- **The pinned `drain`**, for the runtime of a process that has its pool, on a host of one thread. -/
theorem drain_withPool (hp : NativeRustcX64.Placed (libcOf N) k) (hno : (libcOf N).all noZmmsDf = true)
    (hc : NativeRustcX64.Placed Common.Memcpy.code kc) (hs : NativeRustcX64.Placed Common.Memset.code ks)
    (ho : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (hd : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelDrain.code kd) (hR : Host.refuses := by trivial)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) {S off : Nat} :
    DrainSpec (pooled (wrt B)) S (BitVec.ofNat 64 tlsBase + addrOf workerIdDtpoffLabel) off := by
  intro T job c σ tbs lines Post slot out priv J I stop μ wp o m hpre hce hrt _ _ hoff P _ hen hex hqo hq _ hsafe
  have htb : tbs 0 = BitVec.ofNat 64 tlsBase := by
    generalize addrOf workerIdDtpoffLabel = x at hce
    generalize BitVec.ofNat 64 tlsBase = y at hce ⊢
    bv_omega
  have L := loneLib_pinned (B := B) hp hno hc hs ho
  have L' : LoneLib (pooled (wrt B)) (BitVec.ofNat 64 tlsBase) := ⟨L.mem.of_inv fun σ d h ↦ ⟨σ, d, h.1, fun _ hq ↦ ⟨hq, rfl⟩⟩, L.plt, L.tls.withPool, L.cxa.withPool,
    L.memalign.withPool, L.malloc.withPool, L.calloc.withPool, L.free.withPool, L.realloc.withPool⟩
  refine ⟨(DrainWalk.drain_alone hd ho L' ((lib_pinned (B := B) hp hno hc hs ho).futexWake _)
    (fun σ σ' d h h' ↦ DrainWalk.ownFixed_witness B σ σ' d h.1 h'.1) htn htb hpre hce hrt hoff P hen hex hqo hq
    (hsafe Host.refuses)).mono ?_, fun _ he ↦ (code_noEntries hp he).elim⟩
  rintro st (h | ⟨h1, h2, h3, γ, h4, h5⟩)
  · exact .inl ⟨_, id, h⟩
  · exact .inr ⟨h1, h2, ⟨0, by decide, h3⟩, _, h5 _ _ (Late.refl h4)⟩

/-- **All of the runtime's contracts beside the pinned code, in a process that has its pool**, from the contract of
`TOPOLOGY`'s setup. The contract of `POOL`'s setup is empty here (`poolInit_withPool`): for warm calls only. A witness
only: `drain` is run by one thread. -/
theorem runtime_withPool (hp : NativeRustcX64.Placed (libcOf N) k) (hno : (libcOf N).all noZmmsDf = true)
    (hc : NativeRustcX64.Placed Common.Memcpy.code kc) (hs : NativeRustcX64.Placed Common.Memset.code ks)
    (ho : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (hd : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelDrain.code kd) (hR : Host.refuses := by trivial)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) {S off : Nat} (hf : RuntimeFits (wrt B) S)
    (hT : TopologyInitSpec (wrt B) S (BitVec.ofNat 64 tlsBase)) (Sw : Nat) :
    RuntimeContracts (pooled (wrt B)) S Sw (BitVec.ofNat 64 tlsBase)
      (BitVec.ofNat 64 tlsBase + addrOf workerIdDtpoffLabel) off :=
  have C := (cContracts (B := B) (S := S) hp hno hc hs).withPool
  ⟨⟨⟨hf.1, hf.2.1, hf.2.2⟩, rfl, C.memcpy, C.memmove, C.memset, C.bcmp, C.malloc, C.calloc, C.realloc, C.memalign, C.free,
    C.futexWake, C.tls, C.plt, C.log10, C.cxa, hT.withPool, poolInit_withPool _ _ _ _,
    drain_withPool hp hno hc hs ho hd hR htn, OnceWalk.onceCall_spec ho⟩,
    fun _ _ _ ↦ drain_withPool hp hno hc hs ho hd hR htn, fun _ ↦ OnceWalk.onceCall_spec ho⟩

end LibcWitness

end

#guard_axioms poolInit_withPool
#guard_axioms LibcWitness.runtime_withPool

end ProverAsm.Runtime
