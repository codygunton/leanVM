module

public import ProverAsm.Contract.Prove.PoolWords
public import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Heavy

/-!
# The count of the threads and the pool's addresses, once set, stay (x86-64)

`ThreadsStep` says that a pool that is set up stays set up, with the same threads. It names neither the count that `TOPOLOGY` has nor the pool. Here they are:

- **`PoolWords.eq`**: a ready pool in a memory with the words of a pool (`PoolWords`) is that one, whatever the runtime's state is;
- **`WordsStay w d`**: a count that `TOPOLOGY` has in `w` it has in `d`; and if it is two or more, a pool that `w` names is the one that `d` names;
- `PoolStays w d H`: the same, and the bytes of these words are in the shared memory `H`. So each call that leaves `H` alone keeps it (`PoolStays.step`).

A memory `w` with no count gives nothing, and one with a count and no pool gives the count only.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **The count and the pool of `w` are those of `d`.** -/
def WordsStay [Kraken.Labels] (w d : DataMem) : Prop :=
  ∀ T, TopologyAt T w → TopologyAt T d ∧ ∀ p wp, 2 ≤ T → PoolWords p wp w → PoolWords p wp d

/-- **The workers' address in a pool that `w` names is the same in `d`.** A dispatch may write the pool's memory, so its names (`ExecWrites`) do not say this. -/
def WorkersStay [Kraken.Labels] (w d : DataMem) : Prop :=
  ∀ T p wp, 2 ≤ T → TopologyAt T w → PoolWords p wp w → ProverAsm.Runtime.WordAt d (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat

/-- **The pool `pool`, `wp` of `T` threads, with the runtime at `σ'`, against an earlier state**, with the runtime at `σ` and the memory `d`: a count that was there is `T`; a pool that was there is this one, with the same threads. -/
def PoolFrom [Kraken.Labels] (σ : RtState) (d : DataMem) (σ' : RtState) (T : Nat) (pool wp : BitVec 64) : Prop :=
  (∀ T0, TopologyAt T0 d → T = T0) ∧ (¬ PoolUninit d → SameThreads σ σ' ∧ (2 ≤ T → PoolWords pool wp d))

/-- **`WordsStay`, with the bytes of these words in the shared memory `H`.** -/
def PoolStays [Kraken.Labels] (w d : DataMem) (H : BitVec 64 → Prop) : Prop :=
  ∀ T, TopologyAt T w → (TopologyAt T d ∧ ∀ q, InRange (addrOf topologyLabel) 24 q → H q) ∧ ∀ p wp, 2 ≤ T → PoolWords p wp w →
    PoolWords p wp d ∧ ∀ q, InRange (addrOf poolLabel) 16 q ∨ InRange (p + BitVec.ofNat 64 poolWorkers) 8 q → H q

end

public section

variable [Kraken.Labels] {σ σs : RtState} {ms : MachineData} {T : Nat} {p p' wp wp' tb cell : BitVec 64} {off : Nat} {sc : Scratches} {d d' d'' w : DataMem} {H M : BitVec 64 → Prop}

theorem PoolWords.of_ready (h : PoolReady σ T p wp cell sc d) (h2 : 2 ≤ T) : PoolWords p wp d := by
  obtain ⟨a1, a2, -, -, -, -, -, a3, -⟩ := (h.1.2.1 h2).pool
  exact ⟨a1, a2, a3⟩

/-- **A ready pool in a memory with the words of `p`, `wp` is this one.** -/
theorem PoolWords.eq (h : PoolWords p wp d) (h' : PoolReady σ T p' wp' cell sc d) (h2 : 2 ≤ T) : p' = p ∧ wp' = wp := by
  obtain ⟨b1, -, b3⟩ := PoolWords.of_ready h' h2
  obtain rfl : p' = p := BitVec.eq_of_toNat_eq (b1.2.symm.trans h.1.2)
  exact ⟨rfl, BitVec.eq_of_toNat_eq (b3.2.symm.trans h.2.2.2)⟩

theorem PoolWords.unique (h : PoolWords p wp d) (h' : PoolWords p' wp' d) : p' = p ∧ wp' = wp := by
  obtain rfl : p' = p := BitVec.eq_of_toNat_eq (h'.1.2.symm.trans h.1.2)
  exact ⟨rfl, BitVec.eq_of_toNat_eq (h'.2.2.2.symm.trans h.2.2.2)⟩

theorem PoolWords.not_uninit (h : PoolWords p wp d) : ¬ PoolUninit d := fun hu ↦ absurd (hu.2.symm.trans h.2.1.2) (by decide)

theorem topologyAt_same (h : TopologyAt T d) (hs : ∀ q, InRange (addrOf topologyLabel) 24 q → d'.get? q = d.get? q) : TopologyAt T d' := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := h
  refine ⟨a, b, h1.of_agree fun i hi ↦ hs _ (inRange_add (by omega)), h2.of_agree fun i hi ↦ ?_, h3.of_agree fun i hi ↦ ?_, h4⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact hs _ (inRange_add (by omega))
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact hs _ (inRange_add (by omega))

theorem PoolWords.same (h : PoolWords p wp d) (hs : ∀ q, InRange (addrOf poolLabel) 16 q ∨ InRange (p + BitVec.ofNat 64 poolWorkers) 8 q → d'.get? q = d.get? q) : PoolWords p wp d' := by
  refine ⟨h.1.of_agree fun i hi ↦ hs _ (.inl (inRange_add (by omega))), h.2.1.of_agree fun i hi ↦ ?_, h.2.2.of_agree fun i hi ↦ hs _ (.inr (inRange_add hi))⟩
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
  exact hs _ (.inl (inRange_add (by omega)))

/-- **From an earlier memory `w` still**, with the runtime at `σ0`: `hw`, `hu`, its count, its pool and its threads stayed up to `d`. `hr`: its state is ready. -/
theorem PoolFrom.before {σ0 σ' : RtState} {M : BitVec 64 → Prop} (h : PoolFrom σ d σ' T p wp) (hw : WordsStay w d) (ht : ThreadsStep σ0 σ ms { ms with dmem := d }) (hm : ms.dmem = w) (hr : ReadyState σ0 tb cell off M w) :
    PoolFrom σ0 w σ' T p wp := by
  subst hm
  refine ⟨fun T0 h0 ↦ h.1 T0 (hw T0 h0).1, fun hu ↦ ?_⟩
  obtain ⟨⟨a1, a2⟩, a3⟩ := ht.2 hu
  obtain ⟨⟨b1, b2⟩, b3⟩ := h.2 a3
  refine ⟨⟨b1.trans a1, b2.trans a2⟩, fun h2 ↦ ?_⟩
  obtain ⟨T', p', wp', sc', -, -, hr, -, -⟩ := hr.pool.resolve_left fun hc ↦ hu hc.once
  obtain rfl := h.1 _ (hw _ hr.1.1).1
  have hp := PoolWords.of_ready hr h2
  obtain ⟨rfl, rfl⟩ := ((hw _ hr.1.1).2 _ _ h2 hp).unique (b3 h2)
  exact hp

theorem WordsStay.refl : WordsStay d d := fun _ h ↦ ⟨h, fun _ _ _ h ↦ h⟩

theorem WordsStay.trans (h : WordsStay d d') (h' : WordsStay d' d'') : WordsStay d d'' := fun T ht ↦
  have a := h T ht
  have b := h' T a.1
  ⟨b.1, fun p wp h2 hp ↦ b.2 p wp h2 (a.2 p wp h2 hp)⟩

theorem WordsStay.workers (h : WordsStay d d') : WorkersStay d d' := fun T p wp h2 ht hp ↦ ((h T ht).2 p wp h2 hp).2.2

theorem WorkersStay.trans (h : WordsStay d d') (h' : WorkersStay d' d'') : WorkersStay d d'' := fun T p wp h2 ht hp ↦
  have a := h T ht
  h' T p wp h2 a.1 (a.2 p wp h2 hp)

theorem WorkersStay.refl : WorkersStay d d := WordsStay.refl.workers

/-- With no pool there is none to keep. -/
theorem WorkersStay.of_uninit (h : PoolUninit d) : WorkersStay d d' := fun _ _ _ _ _ hp ↦ absurd h hp.not_uninit

/-- **A pool that is ready in both memories under one name.** -/
theorem WorkersStay.of_ready {σ' : RtState} {cell' : BitVec 64} {sc' : Scratches} (h : 2 ≤ T → PoolReady σ T p wp cell sc d) (h' : 2 ≤ T → PoolReady σ' T p wp cell' sc' d') (ht : TopologyAt T d) : WorkersStay d d' := fun T' p' wp' h2 ht' hp ↦ by
  obtain rfl := topologyAt_unique ht ht'
  obtain ⟨rfl, rfl⟩ := hp.eq (h h2) h2
  exact (PoolWords.of_ready (h' h2) h2).2.2

/-- The workers' address, and the bytes of the two statics. -/
theorem WorkersStay.words (h : WorkersStay d d') (ht : (∃ T, TopologyAt T d) → ∀ q, InRange (addrOf topologyLabel) 24 q → d'.get? q = d.get? q)
    (hp : ¬ PoolUninit d → (∃ T, TopologyAt T d) → ∀ q, InRange (addrOf poolLabel) 16 q → d'.get? q = d.get? q) : WordsStay d d' := fun T hT ↦
  ⟨topologyAt_same hT (ht ⟨T, hT⟩), fun p wp h2 hw ↦ by
    have hs := hp hw.not_uninit ⟨T, hT⟩
    refine ⟨hw.1.of_agree fun i hi ↦ hs _ (inRange_add (by omega)), hw.2.1.of_agree fun i hi ↦ ?_, h T p wp h2 hT hw⟩
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact hs _ (inRange_add (by omega))⟩

/-- **The ready state holds the bytes of the pool's words.** -/
theorem ReadyState.words_held (hr : ReadyState σ tb cell off M d) (ht : TopologyAt T d) (h2 : 2 ≤ T) (hp : PoolWords p wp d) {q : BitVec 64}
    (hq : InRange (addrOf poolLabel) 16 q ∨ InRange (p + BitVec.ofNat 64 poolWorkers) 8 q) : M q ∨ StatByte tb q := by
  rcases hq with hq | hq
  · exact .inr (stat_ready (l := (poolLabel, 16)) (by decide +kernel) hq)
  obtain ⟨T', p', wp', sc, -, -, hr, -, hin⟩ := hr.pool.resolve_left fun hc ↦ hp.not_uninit hc.once
  obtain rfl := topologyAt_unique ht hr.1.1
  obtain ⟨rfl, rfl⟩ := hp.eq hr h2
  refine .inl (hin q (.inl ⟨h2, .inl ?_⟩)).1
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_offset hq
  rw [ProverAsm.Runtime.add_ofNat_add]
  exact inRange_add (by unfold poolWorkers poolBytes; omega)

/-- **A memory that agrees with a ready state's on what it holds** has its count and its pool. -/
theorem ReadyState.wordsStay (hr : ReadyState σ tb cell off M d) (hs : ∀ q, M q ∨ StatByte tb q → d'.get? q = d.get? q) : WordsStay d d' := fun _ ht ↦
  ⟨topologyAt_same ht fun q hq ↦ hs q (.inr (stat_ready (l := (topologyLabel, 24)) (by decide +kernel) hq)), fun _ _ h2 hp ↦ hp.same fun _ hq ↦ hs _ (hr.words_held ht h2 hp hq)⟩

/-- **The words in the pinned prover's shared memory.** -/
theorem PoolStays.of_state (h : (readyVocab tb cell off σs ms).Sh.At σ d H) (hw : WordsStay w d) : PoolStays w d H := fun T ht ↦ by
  obtain ⟨M, t, hv, hH⟩ := vocab_iff.1 h
  obtain ⟨a, b⟩ := hw T ht
  exact ⟨⟨a, fun q hq ↦ (hH q).2 (.inl (.inr (stat_ready (l := (topologyLabel, 24)) (by decide +kernel) hq)))⟩, fun p wp h2 hp ↦
    have hp := b p wp h2 hp
    ⟨hp, fun q hq ↦ (hH q).2 (.inl (hv.ready.words_held a h2 hp hq))⟩⟩

theorem PoolStays.words (h : PoolStays w d H) : WordsStay w d := fun T ht ↦ ⟨(h T ht).1.1, fun p wp h2 hp ↦ ((h T ht).2 p wp h2 hp).1⟩

theorem PoolStays.step (h : PoolStays w d H) (hs : ∀ q, H q → d'.get? q = d.get? q) : PoolStays w d' H := fun T ht ↦
  have ⟨⟨a, b⟩, c⟩ := h T ht
  ⟨⟨topologyAt_same a fun q hq ↦ hs q (b q hq), b⟩, fun p wp h2 hp ↦ have ⟨k1, k2⟩ := c p wp h2 hp; ⟨k1.same fun q hq ↦ hs q (k2 q hq), k2⟩⟩

end

#guard_axioms PoolStays.of_state
#guard_axioms PoolStays.step
#guard_axioms ReadyState.wordsStay

end ProverAsm.Contract.Prove.EntryImage
