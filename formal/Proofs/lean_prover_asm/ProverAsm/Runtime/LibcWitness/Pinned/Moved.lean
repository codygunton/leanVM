module

public import ProverAsm.Runtime.LibcWitness.Pinned.WithPool
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.Mono

/-!
# The model runtime with another offset of `CURRENT`

The model library keeps worker `1`'s `CURRENT` at a fixed address, and its runtime `wrt B` names the worker's block of
thread-local storage so that `CURRENT` has the offset `0x98`. In the linked file the offset is `-16`. `currentAt rt cur` is
the runtime `rt` with the offset `cur`: the bytes are the same, and each worker's block has another start in the ghost
state, so that `CURRENT` keeps its address (`moveTls_current`). The dispatcher's block does not move.

- `moved_self`: with its own offset the runtime is as before.
- `CContracts.moved`, `TopologyInitSpec.moved`: the contracts of the C library and of `TOPOLOGY`'s setup hold for it, since
  no call changes the threads and no such contract reads a worker's block.
- `RtPre.moved`: a state of `rt` gives one of `currentAt rt cur`.
- `runtime_moved`: all of `RuntimeContracts` for the offset that the host has, in a process that has its pool.

**What this does not show.** Nothing of `POOL`'s setup for `currentAt rt cur` alone: it says where the workers' blocks are.
As in `WithPool.lean`: warm calls only, and `drain` is run by one thread.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- The state with each worker's block of thread-local storage `δ` bytes above. The dispatcher's block, and a worker that
the state does not name, stay. -/
def RtState.moveTls (δ : BitVec 64) (σ : RtState) : RtState :=
  { σ with tls := fun
      | 0 => σ.tls 0
      | i + 1 => if σ.tls (i + 1) = 0 then 0 else σ.tls (i + 1) + δ }

/-- The state `σ'` with the blocks of thread-local storage of `σ`. -/
def RtState.withTlsOf (σ' σ : RtState) : RtState := { σ' with tls := σ.tls }

theorem moveTls_tls {σ : RtState} {δ : BitVec 64} {i : Nat} (h0 : 0 < i) (hn : σ.tls i ≠ 0) :
    (σ.moveTls δ).tls i = σ.tls i + δ := by
  cases i with
  | zero => exact absurd h0 (Nat.lt_irrefl 0)
  | succ i => exact ite_eq_right hn

/-- **The runtime `rt` with `CURRENT` at the offset `cur`** in a worker's block of thread-local storage. -/
def currentAt (rt : Runtime) (cur : BitVec 64) : Runtime where
  budget := rt.budget
  current := cur
  pre σ := rt.pre (σ.moveTls (cur - rt.current))
  Inv σ d := rt.Inv (σ.moveTls (cur - rt.current)) d ∧ ∀ i, 0 < i → σ.tls i ≠ 0 → (σ.moveTls (cur - rt.current)).tls i ≠ 0
  inv_frame _ d d' h he := ⟨rt.inv_frame _ d d' h.1 he, h.2⟩
  inv_rec σ d h i h0 hn := by
    have r := rt.inv_rec _ d h.1 i h0 (h.2 i h0 hn)
    have e : (σ.moveTls (cur - rt.current)).tls i + rt.current = σ.tls i + cur := by
      rw [moveTls_tls h0 hn, BitVec.add_assoc, BitVec.sub_add_cancel]
    unfold ThreadRec at r ⊢
    rw [e] at r
    exact r
  inv_tls σ σ' d h h' i hn hn' := by
    cases i with
    | zero => exact rt.inv_tls _ _ d h.1 h'.1 0 hn hn'
    | succ i =>
      have h0 : 0 < i + 1 := Nat.succ_pos i
      obtain ⟨h1, h2⟩ := rt.inv_tls _ _ d h.1 h'.1 (i + 1) (h.2 _ h0 hn) (h'.2 _ h0 hn')
      rw [moveTls_tls h0 hn, moveTls_tls h0 hn'] at h1
      exact ⟨by bv_omega, h2⟩

end

public section

section
variable {σ σ' : RtState} {δ a b : BitVec 64}

/-- The word at the offset of `CURRENT` has the same address before and after. -/
theorem moveTls_current {i : Nat} (h0 : 0 < i) (hn : σ.tls i ≠ 0) : (σ.moveTls (a - b)).tls i + b = σ.tls i + a := by
  rw [moveTls_tls h0 hn, BitVec.add_assoc, BitVec.sub_add_cancel]

/-- A call's result state with the caller's blocks, moved, is the result state. -/
theorem withTlsOf_move (h : σ'.tls = (σ.moveTls δ).tls) : (σ'.withTlsOf σ).moveTls δ = σ' :=
  congrArg (fun t ↦ ({ σ' with tls := t } : RtState)) h.symm

/-- Moved there and back, the blocks are as before, if no moved block starts at `0`. -/
theorem moveTls_back (h : ∀ i, 0 < i → σ.tls i ≠ 0 → σ.tls i + (a - b) ≠ 0) : (σ.moveTls (a - b)).moveTls (b - a) = σ := by
  have e : ((σ.moveTls (a - b)).moveTls (b - a)).tls = σ.tls := by
    funext i
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rfl
    by_cases hn : σ.tls i = 0
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h0)
      have e0 : (σ.moveTls (a - b)).tls (i + 1) = 0 := ite_eq_left hn
      exact (ite_eq_left e0).trans hn.symm
    · have e1 := moveTls_tls (δ := a - b) h0 hn
      rw [moveTls_tls h0 (by rw [e1]; exact h i h0 hn), e1]
      bv_omega
  exact congrArg (fun t ↦ ({ σ with tls := t } : RtState)) e

/-- **With its own offset the runtime is as before.** -/
theorem moved_self (rt : Runtime) (σ : RtState) (d : DataMem) : (currentAt rt rt.current).Inv σ d ↔ rt.Inv σ d := by
  have h0 : ∀ i, 0 < i → σ.tls i ≠ 0 → σ.tls i + (rt.current - rt.current) ≠ 0 := fun i _ h ↦ by
    rwa [BitVec.sub_self, BitVec.add_zero]
  have e : σ.moveTls (rt.current - rt.current) = σ := by
    have h := moveTls_back h0
    refine Eq.trans (congrArg (fun t ↦ ({ σ with tls := t } : RtState)) (funext fun i ↦ ?_)) rfl
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rfl
    by_cases hn : σ.tls i = 0
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
      exact (ite_eq_left hn).trans hn.symm
    · exact (moveTls_tls hi hn).trans (by rw [BitVec.sub_self, BitVec.add_zero])
  show rt.Inv _ d ∧ _ ↔ _
  rw [e]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ h ↦ h⟩⟩

end

section
variable [Host] {rt : Runtime} {cur : BitVec 64} {S n : Nat} {σ σ' : RtState} {G Rel : BitVec 64 → Prop} {m m' : MachineData}
  {p : BitVec 64} {al : BitVec 64 → Prop} {why : Prop}

/-- No worker that `σ` names has its moved block at `0`. -/
@[expose] def MoveOk (δ : BitVec 64) (σ : RtState) : Prop := ∀ i, 0 < i → σ.tls i ≠ 0 → (σ.moveTls δ).tls i ≠ 0

theorem RtPre.of_moved (h : RtPre (currentAt rt cur) S σ m) :
    RtPre rt S (σ.moveTls (cur - rt.current)) m ∧ MoveOk (cur - rt.current) σ := ⟨⟨h.1, h.2.1.1, h.2.2⟩, h.2.1.2⟩

/-- **A state of `rt` gives one of the runtime with the offset `cur`**: the workers' blocks move, and no byte changes. -/
theorem RtPre.moved (h : RtPre rt S σ m) (hn : ∀ i, 0 < i → σ.tls i ≠ 0 → σ.tls i + (rt.current - cur) ≠ 0) :
    RtPre (currentAt rt cur) S (σ.moveTls (rt.current - cur)) m := by
  have e := moveTls_back hn
  have i1 : rt.Inv ((σ.moveTls (rt.current - cur)).moveTls (cur - rt.current)) m.dmem := by
    rw [e]
    exact h.2.1
  refine ⟨h.1, ⟨i1, fun i h0 hi ↦ ?_⟩, h.2.2⟩
  rw [e]
  intro h1
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h0)
  exact hi (ite_eq_left h1)

/-- **The return of a call**: the threads are the same. -/
theorem RtPostRel.moved (h : RtPostRel rt S (σ.moveTls (cur - rt.current)) σ' G Rel m m') (g : MoveOk (cur - rt.current) σ) :
    RtPostRel (currentAt rt cur) S σ (σ'.withTlsOf σ) G Rel m m' :=
  let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have i1 : rt.Inv ((σ'.withTlsOf σ).moveTls (cur - rt.current)) m'.dmem := by
    rw [withTlsOf_move h7.1]
    exact h2
  ⟨h1, ⟨i1, g⟩, h3, h4, h5, h6, rfl, h7.2⟩

theorem RtPost.moved (h : RtPost rt S (σ.moveTls (cur - rt.current)) σ' G m m') (g : MoveOk (cur - rt.current) σ) :
    RtPost (currentAt rt cur) S σ (σ'.withTlsOf σ) G m m' := RtPostRel.moved h g

theorem Allocated.moved (h : Allocated rt S (σ.moveTls (cur - rt.current)) σ' m m' p n al why) (g : MoveOk (cur - rt.current) σ) :
    Allocated (currentAt rt cur) S σ (σ'.withTlsOf σ) m m' p n al why := ⟨h.1.moved g, h.2⟩

end

section
variable [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64}

theorem MallocSpec.moved (h : MallocSpec rt S) (cur : BitVec 64) : MallocSpec (currentAt rt cur) S := fun _ m ⟨hp, h1⟩ ↦
  have ⟨hp, g⟩ := hp.of_moved
  (h _ m ⟨hp, h1⟩).mono fun _ ⟨e1, e2, ⟨_, ha⟩, e3⟩ ↦ ⟨e1, e2, ⟨_, ha.moved g⟩, e3⟩

theorem CallocSpec.moved (h : CallocSpec rt S) (cur : BitVec 64) : CallocSpec (currentAt rt cur) S := fun _ m ⟨hp, h1⟩ ↦
  have ⟨hp, g⟩ := hp.of_moved
  (h _ m ⟨hp, h1⟩).mono fun _ ⟨e1, e2, ⟨_, ha, hz⟩, e3⟩ ↦ ⟨e1, e2, ⟨_, ha.moved g, hz⟩, e3⟩

theorem ReallocSpec.moved (h : ReallocSpec rt S) (cur : BitVec 64) : ReallocSpec (currentAt rt cur) S := fun σ n0 m ⟨hp, h1⟩ ↦
  have ⟨hp, g⟩ := hp.of_moved
  (h _ n0 m ⟨hp, h1⟩).mono fun _ ⟨e1, e2, ⟨σ', ha, hk⟩, e3⟩ ↦
    ⟨e1, e2, ⟨σ'.withTlsOf σ, ha.imp (fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2.moved g, a3⟩) fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2.moved g, a3⟩, hk⟩, e3⟩

theorem PosixMemalignSpec.moved (h : PosixMemalignSpec rt S) (cur : BitVec 64) : PosixMemalignSpec (currentAt rt cur) S :=
  fun σ m ⟨⟨hp, h1⟩, h2⟩ ↦
  have ⟨hp, g⟩ := hp.of_moved
  (h _ m ⟨⟨hp, h1⟩, h2⟩).mono fun _ ⟨e1, e2, ⟨σ', ha, hk⟩, e3⟩ ↦
    ⟨e1, e2, ⟨σ'.withTlsOf σ, ha.imp (fun ⟨a1, q, a2, a3⟩ ↦ ⟨a1, q, a2.moved g, a3⟩) fun ⟨a1, a2, a3⟩ ↦
      ⟨a1, a2.moved g, a3⟩, hk⟩, e3⟩

theorem FreeSpec.moved (h : FreeSpec rt S) (cur : BitVec 64) : FreeSpec (currentAt rt cur) S := fun σ n m ⟨⟨hp, h1⟩, h2⟩ ↦
  have ⟨hp, g⟩ := hp.of_moved
  (h _ n m ⟨⟨hp, h1⟩, h2⟩).mono fun _ ⟨e1, e2, ⟨σ', ha, hk⟩, e3⟩ ↦
    ⟨e1, e2, ⟨σ'.withTlsOf σ, ha.imp (fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2.moved g, a3⟩) fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2.moved g, a3⟩, hk⟩, e3⟩

theorem TlsGetAddrSpec.moved (h : TlsGetAddrSpec rt S tb) (cur : BitVec 64) : TlsGetAddrSpec (currentAt rt cur) S tb := fun _ m ⟨hp, h1⟩ ↦
  have ⟨hp, g⟩ := hp.of_moved
  (h _ m ⟨hp, h1⟩).mono fun _ ⟨e1, e2, ⟨_, ha, hk⟩, e3⟩ ↦ ⟨e1, e2, ⟨_, ha.moved g, hk⟩, e3⟩

theorem CxaThreadAtexitSpec.moved (h : CxaThreadAtexitSpec rt S) (cur : BitVec 64) : CxaThreadAtexitSpec (currentAt rt cur) S :=
  fun _ m hp h1 h2 ↦
  have ⟨hp, g⟩ := hp.of_moved
  (h _ m hp h1 h2).mono fun _ ↦ .imp_left fun ⟨e1, e2, ⟨_, ha, hk⟩, e3⟩ ↦ ⟨e1, e2, ⟨_, ha.moved g, hk⟩, e3⟩

theorem CxaReturnsSpec.moved (h : CxaReturnsSpec rt S) (cur : BitVec 64) : CxaReturnsSpec (currentAt rt cur) S := fun _ m ⟨hp, h1⟩ ↦
  have ⟨hp, g⟩ := hp.of_moved
  (h _ m ⟨hp, h1⟩).mono fun _ ⟨e1, e2, ⟨⟨_, ha, hk⟩, hx⟩, e3⟩ ↦ ⟨e1, e2, ⟨⟨_, ha.moved g, hk⟩, hx⟩, e3⟩

/-- `TOPOLOGY`'s setup reads the dispatcher's block only, which does not move. -/
theorem TopologyInitSpec.moved (h : TopologyInitSpec rt S tb) (cur : BitVec 64) : TopologyInitSpec (currentAt rt cur) S tb :=
  fun _ m ⟨hp, h1⟩ ↦
  have ⟨hp, g⟩ := hp.of_moved
  (h _ m ⟨hp, h1⟩).mono fun _ h ↦ h.imp (fun ⟨e1, e2, _, T, ha, hk⟩ ↦ ⟨e1, e2, _, T, ha.moved g, hk⟩) id

end

namespace LibcWitness

variable [Host] {k kc ks ko kd B : Nat} {N : Names} {cur : BitVec 64}

/-- The 14 contracts of the C library. -/
theorem CContracts.moved {rt : Runtime} {S : Nat} {tb : BitVec 64} (h : CContracts rt S tb) (cur : BitVec 64) : CContracts (currentAt rt cur) S tb :=
  ⟨h.memcpy.of_inv fun _ d hi ↦ ⟨_, d, hi.1, fun _ hq ↦ ⟨hq, rfl⟩⟩, h.memmove.of_inv fun _ d hi ↦ ⟨_, d, hi.1, fun _ hq ↦ ⟨hq, rfl⟩⟩, h.memset.of_inv fun _ d hi ↦ ⟨_, d, hi.1, fun _ hq ↦ ⟨hq, rfl⟩⟩, h.bcmp, h.malloc.moved cur, h.calloc.moved cur, h.realloc.moved cur, h.memalign.moved cur,
    h.free.moved cur, h.futexWake, h.tls.moved cur, h.plt, h.log10.of_inv fun _ _ hi ↦ ⟨_, hi.1, fun _ hq ↦ hq⟩,
    h.cxa.moved cur, h.cxaReturns.moved cur⟩

/-- **The pinned `drain`**, on a host of one thread. -/
theorem drain_moved (hp : NativeRustcX64.Placed (libcOf N) k) (hno : (libcOf N).all noZmmsDf = true)
    (hc : NativeRustcX64.Placed Common.Memcpy.code kc) (hs : NativeRustcX64.Placed Common.Memset.code ks)
    (ho : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (hd : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelDrain.code kd) (hR : Host.refuses := by trivial)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) {S off : Nat} :
    DrainSpec (pooled (currentAt (wrt B) cur)) S (BitVec.ofNat 64 tlsBase + addrOf workerIdDtpoffLabel) off := by
  intro T job c σ tbs lines Post slot out priv J I stop μ wp o m hpre hce hrt _ _ hoff P _ hen hex hqo hq _ hsafe
  have htb : tbs 0 = BitVec.ofNat 64 tlsBase := by
    generalize addrOf workerIdDtpoffLabel = x at hce
    generalize BitVec.ofNat 64 tlsBase = y at hce ⊢
    bv_omega
  have L := loneLib_pinned (B := B) hp hno hc hs ho
  have L' : LoneLib (pooled (currentAt (wrt B) cur)) (BitVec.ofNat 64 tlsBase) := ⟨L.mem.of_inv fun _ d h ↦ ⟨_, d, h.1.1, fun _ hq ↦ ⟨hq, rfl⟩⟩, L.plt, (L.tls.moved cur).withPool,
    (L.cxa.moved cur).withPool, (L.memalign.moved cur).withPool, (L.malloc.moved cur).withPool, (L.calloc.moved cur).withPool,
    (L.free.moved cur).withPool, (L.realloc.moved cur).withPool⟩
  refine ⟨(DrainWalk.drain_alone hd ho L' ((lib_pinned (B := B) hp hno hc hs ho).futexWake _)
    (fun σ σ' d h h' ↦ DrainWalk.ownFixed_witness B (σ.moveTls _) (σ'.moveTls _) d h.1.1 h'.1.1) htn htb hpre hce hrt hoff P hen hex hqo hq
    (hsafe Host.refuses)).mono ?_, fun _ he ↦ (code_noEntries hp he).elim⟩
  rintro st (h | ⟨h1, h2, h3, γ, h4, h5⟩)
  · exact .inl ⟨_, id, h⟩
  · exact .inr ⟨h1, h2, ⟨0, by decide, h3⟩, _, h5 _ _ (Late.refl h4)⟩

/-- **All of the runtime's contracts beside the pinned code, at the offset of `CURRENT` that the host has**, in a process
that has its pool, from the contract of `TOPOLOGY`'s setup. The contract of `POOL`'s setup is empty here
(`poolInit_withPool`): for warm calls only. A witness only: `drain` is run by one thread. -/
theorem runtime_moved (hp : NativeRustcX64.Placed (libcOf N) k) (hno : (libcOf N).all noZmmsDf = true)
    (hc : NativeRustcX64.Placed Common.Memcpy.code kc) (hs : NativeRustcX64.Placed Common.Memset.code ks)
    (ho : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (hd : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelDrain.code kd) (hR : Host.refuses := by trivial)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) {S off : Nat} (hB : B ≤ S)
    (hT : TopologyInitSpec (wrt B) S (BitVec.ofNat 64 tlsBase)) (Sw : Nat) :
    RuntimeContracts (pooled (currentAt (wrt B) (addrOf currentDtpoffLabel))) S Sw (BitVec.ofNat 64 tlsBase)
      (BitVec.ofNat 64 tlsBase + addrOf workerIdDtpoffLabel) off :=
  have C := ((cContracts (B := B) (S := S) hp hno hc hs).moved (addrOf currentDtpoffLabel)).withPool
  ⟨⟨⟨hB, rfl, fun _ ↦ trivial⟩, rfl, C.memcpy, C.memmove, C.memset, C.bcmp, C.malloc, C.calloc, C.realloc, C.memalign, C.free,
    C.futexWake, C.tls, C.plt, C.log10, C.cxa, (hT.moved _).withPool, poolInit_withPool _ _ _ _,
    drain_moved hp hno hc hs ho hd hR htn, OnceWalk.onceCall_spec ho⟩,
    fun _ _ _ ↦ drain_moved hp hno hc hs ho hd hR htn, fun _ ↦ OnceWalk.onceCall_spec ho⟩

end LibcWitness

end

#guard_axioms moved_self
#guard_axioms RtPre.moved
#guard_axioms LibcWitness.runtime_moved

end ProverAsm.Runtime
