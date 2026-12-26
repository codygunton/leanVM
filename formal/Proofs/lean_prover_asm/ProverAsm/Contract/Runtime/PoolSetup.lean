module

public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Runtime.CallPost
import ProverAsm.Runtime.Bytes
import ProverAsm.Heavy

/-!
# `POOL`'s setup, as its callers use it

The first dispatch sets the thread pool up. `PoolInitSpec` states the setup's contract. This module names its parts, once
for all callers (the inline dispatches' kit, `execute_once`, the segment's run and the build):

- `PoolInitPre`, `PoolInitPost`: the contract's two sides (`poolInitSpec_iff`);
- `PoolWrites`: the statics that the setup writes;
- `PoolSetupIn`: what the setup asks beyond the facts that a caller has at its own dispatch. They are facts of the loaded
  image and of `TOPOLOGY`, so a function's entry states them once and `PoolSetupIn.at_call` carries them to the call.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

variable [Kraken.Labels]

/-- **The statics that `POOL`'s setup writes**, on the thread with thread-local storage at `tb`: `POOL`'s 16 bytes and, with two
threads or more, `spawnStatics`. -/
def PoolWrites (tb : BitVec 64) (T : Nat) (q : BitVec 64) : Prop :=
  InRange (addrOf poolLabel) 16 q ∨ (2 ≤ T ∧ InStatics (spawnStatics tb) q)

/-- `PoolInitSpec`'s precondition, with `T` threads and the runtime at `σ`. -/
def PoolInitPre (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (tb : BitVec 64) (off : Nat) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ σ.tls 0 = tb ∧ (∀ i, 0 < i → σ.tls i = 0) ∧
    (∀ q, InRange (tb + addrOf workerIdDtpoffLabel) 8 q →
      (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ∀ l ∈ startStatics, ¬ InRange (addrOf l.1) l.2 q) ∧
    TopologyAt T m.dmem ∧ T < 2 ^ 64 ∧ PoolUninit m.dmem ∧ NoPanic m.dmem ∧ PoolInitSep S σ m ∧
    OnceVtable S σ poolOnceVtableLabel poolOnceClosureLabel (addrOf poolLabel + 8#64) m ∧
    Mapped m.dmem (addrOf poolLabel) 16 ∧ NoWrap (addrOf poolLabel) 16 ∧
    (∀ p, InRange (addrOf poolLabel) 16 p → ¬ scratchRet m S p ∧ ¬ σ.own p) ∧
    GotApart (addrOf poolLabel) 16 ∧
    (2 ≤ T → CxaThreadAtexitLinked ∧ ScratchDtpoff off ∧ StdUsable (σ.tls 0) m.dmem ∧
      StaticsReady S σ (spawnStatics (σ.tls 0)) (fun p ↦ InRange (addrOf poolLabel) 16 p ∨
        InRange (addrOf topologyLabel) 24 p ∨ InRange (addrOf globalPanicCountLabel) 8 p ∨
          InRange (addrOf poolOnceVtableLabel + 32#64) 8 p) m ∧
      SpawnHooksIndex S σ (σ.tls 0) m ∧ PoolSlots S σ (σ.tls 0) m ∧ PoolImage S σ (σ.tls 0) m ∧
      WorkerImage S σ (σ.tls 0) m) ∧
    OnceErrnoSlot S m ∧ Apart (addrOf poolLabel) 16 (gotAddr "__errno_location") 8 ∧ m.df = false ∧
    (rspOf m).toNat % 16 = 8

/-- `PoolInitSpec`'s postcondition at the runtime `σ'`, the pool `p` and its workers `wp`. The workers' blocks of
thread-local storage are `σ'.tls`. -/
def PoolInitPost (rt : Runtime) (S off : Nat) (σ : RtState) (T : Nat) (m m' : MachineData) (σ' : RtState)
    (p wp : BitVec 64) : Prop :=
  RtPost rt S { σ with tls := σ'.tls, thr := σ'.thr } σ' (PoolWrites (σ.tls 0) T) m m' ∧
    σ'.tls 0 = σ.tls 0 ∧
    NoGift σ σ' m ∧ KeepsLive σ σ' ∧ PoolAt p wp T m'.dmem ∧ p.toNat % 128 = 0 ∧
    (∃ v, entryClosed ≤ v ∧ WordAt m'.dmem (p + BitVec.ofNat 64 poolEntry) 8 v) ∧
    (2 ≤ T → StdUsable (σ.tls 0) m'.dmem) ∧
    (∀ q, PoolMem p wp T m'.dmem q ∨ (∃ i, 0 < i ∧ i < T ∧ InRange (σ'.thr i) threadBytes q) →
      (σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q ∧ ¬ scratchRet m S q) ∧
    PoolLive σ' p wp T m'.dmem ∧ WorkersFresh S σ σ' p wp T σ'.tls off m m' ∧
    (StartApart σ' T σ'.tls ∧ ∀ i, 0 < i → i < T → σ'.tls i ≠ 0) ∧ HoleKept m m' ∧ NewFromRt σ σ' m

/-- **What `POOL`'s setup asks at its entry `m` beyond the facts of a dispatch**, with `T` threads, `S` bytes of stack and the
runtime at `σ`: no worker's thread yet, the dispatcher's `WORKER_ID` in place, the count of threads below `2 ^ 64`, and
`PoolInitPre`'s clauses on the loaded image. The bound on `T` comes from `TOPOLOGY`'s setup (`TopologyInitSpec`) or, if `TOPOLOGY`
was complete at the prover's entry, from the entry's premise. -/
structure PoolSetupIn (S : Nat) (σ : RtState) (T off : Nat) (m : MachineData) : Prop where
  noWorker : ∀ i, 0 < i → σ.tls i = 0
  worker : ∀ q, InRange (σ.tls 0 + addrOf workerIdDtpoffLabel) 8 q →
    (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ∀ l ∈ startStatics, ¬ InRange (addrOf l.1) l.2 q
  lt : T < 2 ^ 64
  sep : PoolInitSep S σ m
  vtable : OnceVtable S σ poolOnceVtableLabel poolOnceClosureLabel (addrOf poolLabel + 8#64) m
  own : ∀ q, InRange (addrOf poolLabel) 16 q → ¬ σ.own q
  spawn : 2 ≤ T → CxaThreadAtexitLinked ∧ ScratchDtpoff off ∧ StdUsable (σ.tls 0) m.dmem ∧
    StaticsReady S σ (spawnStatics (σ.tls 0)) (fun p ↦ InRange (addrOf poolLabel) 16 p ∨
      InRange (addrOf topologyLabel) 24 p ∨ InRange (addrOf globalPanicCountLabel) 8 p ∨
        InRange (addrOf poolOnceVtableLabel + 32#64) 8 p) m ∧
    SpawnHooksIndex S σ (σ.tls 0) m ∧ PoolSlots S σ (σ.tls 0) m ∧ PoolImage S σ (σ.tls 0) m ∧ WorkerImage S σ (σ.tls 0) m
  errno : OnceErrnoSlot S m
  errnoPool : Apart (addrOf poolLabel) 16 (gotAddr "__errno_location") 8

/-- **The bytes whose values `PoolSetupIn` speaks of.** With one thread, the vtable's word only. -/
def SetupReads (tb : BitVec 64) (T : Nat) (q : BitVec 64) : Prop :=
  InRange (addrOf poolOnceVtableLabel + 32#64) 8 q ∨
    (2 ≤ T ∧ (InStatics (spawnStatics tb) q ∨ InRange (addrOf spawnHooksTlsIndexLabel) 16 q ∨
      (∃ l ∈ poolLibcSyms ++ workerLibcSyms, InRange (gotAddr l) 8 q) ∨
      (∃ r ∈ poolConsts, InRange (addrOf r.1) r.2 q) ∨ InStatics workerConsts q))

end

public section

/-- The contract's two sides by name. -/
theorem poolInitSpec_iff [Host] {rt : Runtime} {S off : Nat} {tb : BitVec 64} :
    PoolInitSpec rt S tb off ↔ ∀ σ T, SpecOrStop (Kraken.label! poolInitLabel) (PoolInitPre rt S σ T tb off)
      (fun m m' ↦ ∃ σ' p wp, PoolInitPost rt S off σ T m m' σ' p wp) := Iff.rfl

private theorem atRange {a : BitVec 64} {n i : Nat} (h : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

private theorem atRange_add {a : BitVec 64} {n k i : Nat} (h : k + i < n) :
    InRange a n (a + BitVec.ofNat 64 k + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact atRange h

private theorem inRange_mapped {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := by
  have e : a + BitVec.ofNat 64 (q - a).toNat = q := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  exact e ▸ h _ hq

variable [Kraken.Labels]

theorem PoolInitPre.df {rt : Runtime} {S T off : Nat} {σ : RtState} {tb : BitVec 64} {m : MachineData}
    (h : PoolInitPre rt S σ T tb off m) : m.df = false := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h
  exact h

section
variable {rt : Runtime} {S T off : Nat} {σ σ' : RtState} {tb p wp : BitVec 64} {m m' : MachineData}

/-- **The memory that a call into the runtime keeps mapped**: all that was mapped and is not the runtime's own, which the
library may give back to the system. -/
theorem RtPost.keptOff {G : BitVec 64 → Prop} (h : RtPost rt S σ σ' G m m') : KeptOff σ.own m.dmem m'.dmem :=
  fun _ ho hq ↦ h.call.mapped hq ho id

/-- What the setup leaves of the runtime, seen from the runtime before it. -/
theorem PoolInitPost.call (h : PoolInitPost rt S off σ T m m' σ' p wp) :
    CallPost rt S σ σ' (PoolWrites (σ.tls 0) T) (fun _ ↦ False) m m' := h.1.call

/-- The dispatcher keeps its block, and there was no pool. -/
theorem PoolInitPost.threads (h : PoolInitPost rt S off σ T m m' σ' p wp) (hu : PoolUninit m.dmem) : ThreadsStep σ σ' m m' :=
  ⟨h.2.1, fun h' ↦ absurd hu h'⟩

/-- **A byte outside the runtime's memory before the setup is in none of the blocks live after it**, if it was in none before. -/
theorem PoolInitPost.off_live (h : PoolInitPost rt S off σ T m m' σ' p wp) {q : BitVec 64} (hm : (m.dmem.get? q).isSome)
    (ho : ¬ σ.own q) (hl : ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) : ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hnew⟩ := h
  intro b hb hq
  by_cases hb0 : b ∈ σ.live
  · exact hl b hb0 hq
  · rcases hnew b hb hb0 q hq with h | h
    · exact ho h
    · rw [Option.isNone_iff_eq_none.mp h] at hm
      cases hm

end

/-- **From a function's entry `m0` to the setup's call `m`**: the setup's stack is in the entry's, data memory stays data memory,
what the runtime took since then is none of the bytes that were mapped and not its own, the threads are the same, and the bytes read
(`SetupReads`) hold the same values. -/
theorem PoolSetupIn.at_call {S0 S T off : Nat} {σ0 σ : RtState} {m0 m : MachineData} (h : PoolSetupIn S0 σ0 T off m0)
    (htls : σ.tls = σ0.tls) (hown : ∀ q, (m0.dmem.get? q).isSome → ¬ σ0.own q → ¬ σ.own q)
    (hst : ∀ q, InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) 16 q ∨
      InRange (addrOf globalPanicCountLabel) 8 q → (m0.dmem.get? q).isSome)
    (hstk : ∀ q, scratchRet m S q → scratchRet m0 S0 q) (hk : Kept m0.dmem m.dmem)
    (hag : ∀ q, SetupReads (σ0.tls 0) T q → m.dmem.get? q = m0.dmem.get? q) : PoolSetupIn S σ T off m := by
  have hpool : ∀ {q}, InRange (addrOf poolLabel) poolStaticBytes q → InRange (addrOf poolLabel) 16 q := fun h ↦ by
    unfold InRange poolStaticBytes at *
    omega
  have hmk : ∀ {a : BitVec 64} {n : Nat}, Mapped m0.dmem a n → Mapped m.dmem a n := fun h i hi ↦ hk _ (h i hi)
  refine ⟨by rw [htls]; exact h.noWorker, fun q hq ↦ ?_, h.lt, ⟨h.sep.1, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩,
    ⟨h.vtable.1.of_agree fun i hi ↦ hag _ (.inl (atRange hi)), h.vtable.2.1, fun q hq ↦ ?_⟩,
    fun q hq ↦ hown q (hst q (.inr (.inl hq))) (h.own q hq), fun hT ↦ ?_,
    ⟨hmk h.errno.1, h.errno.2.1, fun i hi hs ↦ h.errno.2.2 i hi (hstk _ hs)⟩, h.errnoPool⟩
  · rw [htls] at hq
    obtain ⟨h1, h2, h3⟩ := h.worker q hq
    exact ⟨hk q h1, hown q h1 h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := h.sep.2.1 q hq
    exact ⟨fun hs ↦ h1 (hstk q hs), hown q (hst q (.inl hq)) h2, h3⟩
  · exact hown q (hst q (.inr (.inl (hpool hq)))) (h.sep.2.2.1 q hq)
  · obtain ⟨h1, h2, h3⟩ := h.sep.2.2.2 q hq
    exact ⟨fun hs ↦ h1 (hstk q hs), hown q (hst q (.inr (.inr hq))) h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := h.vtable.2.2 q hq
    exact ⟨fun hs ↦ h1 (hstk q hs), hown q (inRange_mapped h.vtable.1.1 hq) h2, h3⟩
  obtain ⟨hcxa, hoff, ⟨e1, e2, e3, ⟨b, hb, e4⟩, e5⟩, ⟨s1, s2, s3⟩, ⟨i1, i2, i3, i4⟩, hsl, ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩,
    w1, w2, w3, w4, w5, w6, w7, w8⟩ := h.spawn hT
  rw [htls]
  -- The statics, by the region that holds the byte.
  have stat : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ spawnStatics (σ0.tls 0) → ∀ {k i : Nat}, k + i < n →
      m.dmem.get? (a + BitVec.ofNat 64 k + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 k + BitVec.ofNat 64 i) :=
    fun hr _ _ hi ↦ hag _ (.inr ⟨hT, .inl ⟨_, hr, atRange_add hi⟩⟩)
  have stat0 : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ spawnStatics (σ0.tls 0) → ∀ {i : Nat}, i < n →
      m.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) :=
    fun hr _ hi ↦ hag _ (.inr ⟨hT, .inl ⟨_, hr, atRange hi⟩⟩)
  have hMin : (addrOf spawnMinLabel, 8) ∈ spawnStatics (σ0.tls 0) := by simp [spawnStatics]
  have hSym : (addrOf minStackDlsymLabel, 8) ∈ spawnStatics (σ0.tls 0) := by simp [spawnStatics]
  have hEnv : (addrOf envLockLabel, 12) ∈ spawnStatics (σ0.tls 0) := by simp [spawnStatics]
  have hHook : (spawnHooksCell (σ0.tls 0), 16) ∈ spawnStatics (σ0.tls 0) := by simp [spawnStatics]
  have sym : ∀ {v : Nat}, WordAt m0.dmem (addrOf minStackDlsymLabel) 8 v → WordAt m.dmem (addrOf minStackDlsymLabel) 8 v :=
    fun h ↦ h.of_agree fun i hi ↦ stat0 hSym hi
  have min : ∀ {v : Nat}, WordAt m0.dmem (addrOf spawnMinLabel) 8 v → WordAt m.dmem (addrOf spawnMinLabel) 8 v :=
    fun h ↦ h.of_agree fun i hi ↦ stat0 hMin hi
  have const : ∀ {l : Label} {n : Nat}, (l, n) ∈ poolConsts → ∀ {i : Nat}, i < n →
      m.dmem.get? (addrOf l + BitVec.ofNat 64 i) = m0.dmem.get? (addrOf l + BitVec.ofNat 64 i) :=
    fun hr _ hi ↦ hag _ (.inr ⟨hT, .inr (.inr (.inr (.inl ⟨_, hr, atRange hi⟩)))⟩)
  have wrk : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ workerConsts → ∀ {k i : Nat}, k + i < n →
      m.dmem.get? (a + BitVec.ofNat 64 k + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 k + BitVec.ofNat 64 i) :=
    fun hr _ _ hi ↦ hag _ (.inr ⟨hT, .inr (.inr (.inr (.inr ⟨_, hr, atRange_add hi⟩)))⟩)
  refine ⟨hcxa, hoff, ⟨e1.of_agree fun i hi ↦ stat0 hEnv (by omega), e2.imp sym (.imp sym sym),
      e3.of_agree fun i hi ↦ stat0 hHook (by omega), ⟨b, hb, e4.of_agree fun i hi ↦ stat hHook (k := 8) (by omega)⟩,
      e5.imp min min⟩,
    ⟨fun r hr ↦ ⟨hmk (s1 r hr).1, (s1 r hr).2⟩, s2, fun r hr q hq ↦ ?_⟩,
    ⟨hmk i1, i2, i3.of_agree fun i hi ↦ hag _ (.inr ⟨hT, .inr (.inl (atRange_add (k := 8) (by omega)))⟩), fun q hq ↦ ?_⟩,
    fun l hl ↦ ⟨(hsl l hl).1.of_agree fun i hi ↦ hag _ (.inr ⟨hT, .inr (.inr (.inl ⟨l, hl, atRange hi⟩))⟩), (hsl l hl).2.1,
      fun q hq ↦ ?_⟩,
    ⟨fun r hr ↦ ⟨hmk (c1 r hr).1, (c1 r hr).2.1, fun q hq ↦ ?_⟩,
      fun i hi ↦ (const (n := 12) (by simp [poolConsts]) (Nat.lt_of_lt_of_eq hi (by decide))).trans (c2 i hi),
      fun i hi ↦ (const (n := 23) (by simp [poolConsts]) (Nat.lt_of_lt_of_eq hi (by decide))).trans (c3 i hi),
      fun i hi ↦ (const (n := 200) (by simp [poolConsts]) (Nat.lt_of_lt_of_eq hi (by decide +kernel))).trans (c4 i hi),
      fun i hi ↦ (const (n := 256) (by simp [poolConsts]) (Nat.lt_of_lt_of_eq hi (by decide +kernel))).trans (c5 i hi),
      c6.of_agree fun i hi ↦ hag _ (.inr ⟨hT, .inr (.inr (.inr (.inl
        ⟨(topoStrWriteTable, 32), by simp [poolConsts], atRange_add (k := 24) (by omega)⟩)))⟩), c7, c8⟩,
    fun r hr ↦ ⟨hmk (w1 r hr).1, (w1 r hr).2.1, fun q hq ↦ ?_⟩,
    w2.of_agree fun i hi ↦ wrk (n := 16) (by simp [workerConsts]) (k := 8) (by omega),
    w3.of_agree fun i hi ↦ wrk (n := 16) (by simp [workerConsts]) (k := 8) (by omega),
    w4.of_agree fun i hi ↦ wrk (n := 32) (by simp [workerConsts]) (k := 24) (by omega),
    w5.of_agree fun i hi ↦ wrk (n := 40) (by simp [workerConsts]) (k := 32) (by omega),
    w6.of_agree fun i hi ↦ hag _ (.inr ⟨hT, .inr (.inr (.inr (.inr
      ⟨(gotAddr "__errno_location", 8), by simp [workerConsts], atRange hi⟩)))⟩), w7, w8⟩
  · obtain ⟨h1, h2, h3⟩ := s3 r hr q hq
    exact ⟨fun hs ↦ h1 (hstk q hs), hown q (inRange_mapped (s1 r hr).1 hq) h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := i4 q hq
    exact ⟨fun hs ↦ h1 (hstk q hs), hown q (inRange_mapped i1 hq) h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := (hsl l hl).2.2 q hq
    exact ⟨fun hs ↦ h1 (hstk q hs), hown q (inRange_mapped (hsl l hl).1.1 hq) h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := (c1 r hr).2.2 q hq
    exact ⟨fun hs ↦ h1 (hstk q hs), hown q (inRange_mapped (c1 r hr).1 hq) h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := (w1 r hr).2.2 q hq
    exact ⟨fun hs ↦ h1 (hstk q hs), hown q (inRange_mapped (w1 r hr).1 hq) h2, h3⟩

end

#guard_axioms poolInitSpec_iff
#guard_axioms PoolInitPost.call
#guard_axioms PoolInitPost.off_live
#guard_axioms PoolSetupIn.at_call

end ProverAsm.Runtime
