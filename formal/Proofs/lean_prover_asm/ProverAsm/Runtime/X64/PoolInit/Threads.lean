module

public import ProverAsm.Runtime.X64.PoolInit.Kit

/-!
# The threads that the setup of the pool has made so far

`ThreadsAt`: the runtime's threads `1` to `i - 1` between the setup's entry `m`, `σ` and `d`, `σ1`, apart from the pool. All
that the setup says of the threads (`StartApart`, `WorkersFresh`, `NewFromRt`) is proved from it, in this file alone.

- `ThreadsAt.none`: before the first creation;
- `ThreadsAt.step`, `.write`, `.start`: across a call, across instructions, and with one thread more;
- `ThreadsAt.startApart`, `.fresh`: what `PoolInitSpec`'s postcondition asks.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome isNone_of_kept)

@[expose] public section

/-- A byte of a live block. -/
def InLive (σ : RtState) (q : BitVec 64) : Prop := ∃ b ∈ σ.live, InRange b.1 b.2 q

/-- `q` is in no word and no `SCRATCH` of the threads `1` to `i - 1`, whose blocks of thread-local storage are `tbs`. -/
def OffThreads [Kraken.Labels] (tbs : Nat → BitVec 64) (off i : Nat) (q : BitVec 64) : Prop :=
  ∀ j, 0 < j → j < i → ¬ (ThreadWord tbs j q ∨ InRange (scratchCell (tbs j) off) scratchCellBytes q)

/-- **The threads `1` to `i - 1`**, `off` the offset of `SCRATCH`: no other number names a thread; each
thread's words and its `SCRATCH` are memory the run got, now the thread's: not the runtime's, in no live
block, and those of different use apart. The blocks that became live come from the runtime (`NewFromRt`). -/
structure ThreadsAt [Kraken.Labels] (σ : RtState) (m : MachineData) (σ1 : RtState) (d : DataMem) (off i : Nat) : Prop where
  first : σ1.tls 0 = σ.tls 0
  rest : ∀ j, 0 < j → i ≤ j → σ1.tls j = 0
  named : ∀ j, 0 < j → j < i → σ1.tls j ≠ 0
  mine : ∀ j, 0 < j → j < i → ∀ q, ThreadWord σ1.tls j q ∨ InRange (scratchCell (σ1.tls j) off) scratchCellBytes q →
    (σ.own q ∨ (m.dmem.get? q).isNone) ∧ (d.get? q).isSome ∧ ¬ σ1.own q ∧ ¬ InLive σ1 q
  words : ∀ j, 0 < j → j < i → ∀ q, ThreadWord σ1.tls j q → ∀ j', 0 < j' → j' < i →
    ¬ InRange (scratchCell (σ1.tls j') off) scratchCellBytes q
  ids : ∀ j, 0 < j → j < i → ∀ q, InRange (σ1.tls j + addrOf workerIdDtpoffLabel) 8 q → ∀ j', 0 < j' → j' < i →
    ∀ l ∈ startLocals, ¬ InRange (σ1.tls j' + addrOf l.1) l.2 q
  idNw : ∀ j, 0 < j → j < i → NoWrap (σ1.tls j + addrOf workerIdDtpoffLabel) 8
  blocks : NewFromRt σ σ1 m

end

public section

variable [Kraken.Labels] {σ σ1 σ2 : RtState} {m : MachineData} {d d' : DataMem} {off i T : Nat} {Z : BitVec 64 → Prop}

/-- **Before the first creation**: the runtime names no worker, and its threads are the entry's. -/
theorem ThreadsAt.none (h0 : ∀ j, 0 < j → σ.tls j = 0) (ht : σ1.tls = σ.tls)
    (hb : NewFromRt σ σ1 m) : ThreadsAt σ m σ1 d off 1 where
  first := by rw [ht]
  rest := fun j hj _ ↦ by rw [ht]; exact h0 j hj
  named := fun j h1 h2 ↦ by omega
  mine := fun j h1 h2 ↦ by omega
  words := fun j h1 h2 ↦ by omega
  ids := fun j h1 h2 ↦ by omega
  idNw := fun j h1 h2 ↦ by omega
  blocks := hb

/-- **The threads across a call**: it keeps the threads and each byte that
the run got, that is neither the runtime's nor in a live block; a block it adds to the live ones is of bytes `Z`, which were
the runtime's, no data memory or in a live block, and new since the entry. -/
theorem ThreadsAt.step (h : ThreadsAt σ m σ1 d off i) (e1 : σ2.tls = σ1.tls)
    (hk : ∀ q, (σ.own q ∨ (m.dmem.get? q).isNone) → (d.get? q).isSome → ¬ σ1.own q → ¬ InLive σ1 q →
      d'.get? q = d.get? q ∧ ¬ σ2.own q)
    (hl : ∀ b ∈ σ2.live, b ∈ σ1.live ∨ ∀ q, InRange b.1 b.2 q → Z q)
    (hZ : ∀ q, Z q → (σ.own q ∨ (m.dmem.get? q).isNone) ∧ (σ1.own q ∨ (d.get? q).isNone ∨ InLive σ1 q)) :
    ThreadsAt σ m σ2 d' off i := by
  refine ⟨by rw [e1]; exact h.first, fun j h0 hj ↦ by rw [e1]; exact h.rest j h0 hj, fun j h0 hj ↦ by
    rw [e1]; exact h.named j h0 hj, fun j h0 hj q hq ↦ ?_, by rw [e1]; exact h.words,
    by rw [e1]; exact h.ids, by rw [e1]; exact h.idNw, fun b hb hn q hq ↦ ?_⟩
  · rw [e1] at hq
    obtain ⟨g1, g2, g3, g4⟩ := h.mine j h0 hj q hq
    obtain ⟨k1, k2⟩ := hk q g1 g2 g3 g4
    refine ⟨g1, by rw [k1]; exact g2, k2, fun ⟨b, hb, hq'⟩ ↦ ?_⟩
    rcases hl b hb with hb | hb
    · exact g4 ⟨b, hb, hq'⟩
    · rcases (hZ q (hb q hq')).2 with h' | h' | h'
      · exact g3 h'
      · exact not_isNone_of_isSome g2 h'
      · exact g4 h'
  · rcases hl b hb with hb | hb
    · exact h.blocks b hb hn q hq
    · exact (hZ q (hb q hq)).1

/-- **The threads across instructions**: none writes memory that the run got outside the live blocks. -/
theorem ThreadsAt.write (h : ThreadsAt σ m σ1 d off i)
    (hk : ∀ q, (σ.own q ∨ (m.dmem.get? q).isNone) → (d.get? q).isSome → ¬ σ1.own q → ¬ InLive σ1 q →
      d'.get? q = d.get? q) : ThreadsAt σ m σ1 d' off i :=
  h.step (Z := fun _ ↦ False) rfl (fun q a b c e ↦ ⟨hk q a b c e, c⟩) (fun _ hb ↦ .inl hb) fun _ h ↦ h.elim

/-- **The threads across instructions** that leave the threads' own words and scratches as they are. -/
theorem ThreadsAt.write_off (h : ThreadsAt σ m σ1 d off i)
    (hk : ∀ j, 0 < j → j < i → ∀ q, ThreadWord σ1.tls j q ∨ InRange (scratchCell (σ1.tls j) off) scratchCellBytes q →
      d'.get? q = d.get? q) : ThreadsAt σ m σ1 d' off i :=
  { h with
    mine := fun j h0 hj q hq ↦ by
      obtain ⟨g1, g2, g3, g4⟩ := h.mine j h0 hj q hq
      exact ⟨g1, by rw [hk j h0 hj q hq]; exact g2, g3, g4⟩ }

/-- The words that a worker's thread writes when it starts, in the block of thread-local storage at `tb` (`ThreadWord`). -/
@[expose] def WordOf (tb q : BitVec 64) : Prop :=
  InRange (tb + addrOf workerIdDtpoffLabel) 8 q ∨ ∃ l ∈ startLocals, InRange (tb + addrOf l.1) l.2 q

theorem word_of {tbs : Nat → BitVec 64} {j : Nat} (h0 : 0 < j) {q : BitVec 64} : ThreadWord tbs j q ↔ WordOf (tbs j) q :=
  or_congr Iff.rfl ⟨fun h ↦ h.2, fun h ↦ ⟨h0, h⟩⟩

/-- **The threads' `WORKER_ID` words are kept** by a change that keeps the memory the run got outside the live blocks. -/
theorem ThreadsAt.keep_ids (h : ThreadsAt σ m σ1 d off i)
    (hk : ∀ q, (σ.own q ∨ (m.dmem.get? q).isNone) → (d.get? q).isSome → ¬ σ1.own q → ¬ InLive σ1 q →
      d'.get? q = d.get? q) :
    ∀ j, 0 < j → j < i → ∀ q, InRange (σ1.tls j + addrOf workerIdDtpoffLabel) 8 q → d'.get? q = d.get? q :=
  fun j h0 hj q hq ↦
    have g := h.mine j h0 hj q (.inl ((word_of h0).mpr (.inl hq)))
    hk q g.1 g.2.1 g.2.2.1 g.2.2.2

/-- **The threads with one more**, number `i`, whose block of thread-local storage is at `tb`: its words and its `SCRATCH` were
the runtime's or no data memory in `d`, `σ1`, and are neither the runtime's nor in a live block now (`hnew`); those of
different use are apart (`hw`, `hid`). The other threads' memory is as it was (`hk`), and no block became live. -/
theorem ThreadsAt.start {tb : BitVec 64} (h : ThreadsAt σ m σ1 d off i) (hi : 1 ≤ i) (h0 : tb ≠ 0) (ht : σ2.tls i = tb)
    (hj : ∀ j, j ≠ i → σ2.tls j = σ1.tls j)
    (hk : ∀ q, (σ.own q ∨ (m.dmem.get? q).isNone) → (d.get? q).isSome → ¬ σ1.own q → ¬ InLive σ1 q →
      d'.get? q = d.get? q ∧ ¬ σ2.own q)
    (hl : ∀ b ∈ σ2.live, b ∈ σ1.live)
    (hnew : ∀ q, WordOf tb q ∨ InRange (scratchCell tb off) scratchCellBytes q →
      (σ1.own q ∨ (d.get? q).isNone) ∧ (σ.own q ∨ (m.dmem.get? q).isNone) ∧ (d'.get? q).isSome ∧ ¬ σ2.own q ∧
        ¬ InLive σ2 q)
    (hw : ∀ q, WordOf tb q → ¬ InRange (scratchCell tb off) scratchCellBytes q)
    (hid : ∀ q, InRange (tb + addrOf workerIdDtpoffLabel) 8 q → ∀ l ∈ startLocals, ¬ InRange (tb + addrOf l.1) l.2 q)
    (hn : NoWrap (tb + addrOf workerIdDtpoffLabel) 8) : ThreadsAt σ m σ2 d' off (i + 1) := by
  have old : ∀ j, 0 < j → j < i + 1 → j ≠ i → j < i ∧ σ2.tls j = σ1.tls j := fun j _ h2 h3 ↦ ⟨by omega, hj j h3⟩
  -- a byte of an earlier thread is none of the new one's
  have off' : ∀ j, 0 < j → j < i → ∀ q,
      WordOf (σ1.tls j) q ∨ InRange (scratchCell (σ1.tls j) off) scratchCellBytes q →
      ¬ (WordOf tb q ∨ InRange (scratchCell tb off) scratchCellBytes q) := fun j h1 h2 q hq hc ↦ by
    obtain ⟨-, g2, g3, -⟩ := h.mine j h1 h2 q (hq.imp_left (word_of h1).mpr)
    exact (hnew q hc).1.elim g3 (not_isNone_of_isSome g2)
  refine ⟨?_, fun j h1 h2 ↦ ?_, fun j h1 h2 ↦ ?_, fun j h1 h2 q hq ↦ ?_, fun j h1 h2 q hq j' h1' h2' hq' ↦ ?_,
    fun j h1 h2 q hq j' h1' h2' l hm hq' ↦ ?_, fun j h1 h2 ↦ ?_, fun b hb ↦ h.blocks b (hl b hb)⟩
  · rw [hj 0 (by omega)]; exact h.first
  · rw [hj j (by omega)]; exact h.rest j h1 (by omega)
  · by_cases e : j = i
    · rw [e, ht]; exact h0
    · obtain ⟨g1, g2⟩ := old j h1 h2 e
      rw [g2]; exact h.named j h1 g1
  · rw [word_of h1] at hq
    by_cases e : j = i
    · rw [e, ht] at hq
      exact (hnew q hq).2
    · obtain ⟨g1, g2⟩ := old j h1 h2 e
      rw [g2] at hq
      obtain ⟨g3, g4, g5, g6⟩ := h.mine j h1 g1 q (hq.imp_left (word_of h1).mpr)
      obtain ⟨g7, g8⟩ := hk q g3 g4 g5 g6
      exact ⟨g3, by rw [g7]; exact g4, g8, fun ⟨b, hb, hq'⟩ ↦ g6 ⟨b, hl b hb, hq'⟩⟩
  · rw [word_of h1] at hq
    by_cases e : j = i
    · rw [e, ht] at hq
      by_cases e' : j' = i
      · rw [e', ht] at hq'; exact hw q hq hq'
      · obtain ⟨g1, g2⟩ := old j' h1' h2' e'
        rw [g2] at hq'
        exact off' j' h1' g1 q (.inr hq') (.inl hq)
    · obtain ⟨g1, g2⟩ := old j h1 h2 e
      rw [g2] at hq
      by_cases e' : j' = i
      · rw [e', ht] at hq'; exact off' j h1 g1 q (.inl hq) (.inr hq')
      · obtain ⟨g1', g2'⟩ := old j' h1' h2' e'
        rw [g2'] at hq'
        exact h.words j h1 g1 q ((word_of h1).mpr hq) j' h1' g1' hq'
  · by_cases e : j = i
    · rw [e, ht] at hq
      by_cases e' : j' = i
      · rw [e', ht] at hq'; exact hid q hq l hm hq'
      · obtain ⟨g1, g2⟩ := old j' h1' h2' e'
        rw [g2] at hq'
        exact off' j' h1' g1 q (.inl (.inr ⟨l, hm, hq'⟩)) (.inl (.inl hq))
    · obtain ⟨g1, g2⟩ := old j h1 h2 e
      rw [g2] at hq
      by_cases e' : j' = i
      · rw [e', ht] at hq'; exact off' j h1 g1 q (.inl (.inl hq)) (.inl (.inr ⟨l, hm, hq'⟩))
      · obtain ⟨g1', g2'⟩ := old j' h1' h2' e'
        rw [g2'] at hq'
        exact h.ids j h1 g1 q hq j' h1' g1' l hm hq'
  · by_cases e : j = i
    · rw [e, ht]; exact hn
    · obtain ⟨g1, g2⟩ := old j h1 h2 e
      rw [g2]; exact h.idNw j h1 g1

/-- **The entry may be an earlier one**, with less data memory. -/
theorem ThreadsAt.base {m0 : MachineData} (h : ThreadsAt σ m σ1 d off i) (hk : Kept m0.dmem m.dmem) :
    ThreadsAt σ m0 σ1 d off i :=
  { h with
    mine := fun j h0 hj q hq ↦ (h.mine j h0 hj q hq).imp_left fun h ↦ h.imp_right (isNone_of_kept hk)
    blocks := fun b hb hn q hq ↦ (h.blocks b hb hn q hq).imp_right (isNone_of_kept hk) }

/-- **The start's memory is off every `WORKER_ID`**: the dispatcher's (`h0`), a static of std's that a start writes being
data memory at the entry and none of the runtime's (`hs`). -/
theorem ThreadsAt.startApart (h : ThreadsAt σ m σ1 d off T)
    (ht : ∀ j, 0 < j → j < T → (σ1.thr j, threadBytes) ∈ σ1.live ∧
      ∀ q, InRange (σ1.thr j) threadBytes q → σ.own q ∨ (m.dmem.get? q).isNone)
    (h0 : ∀ q, InRange (σ.tls 0 + addrOf workerIdDtpoffLabel) 8 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧
      ∀ l ∈ startStatics, ¬ InRange (addrOf l.1) l.2 q)
    (hs : 2 ≤ T → ∀ l ∈ startStatics, ∀ q, InRange (addrOf l.1) l.2 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q) :
    StartApart σ1 T σ1.tls := by
  refine ⟨fun q hq w hw hin ↦ ?_, h.idNw⟩
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · rw [h.first] at hin
    obtain ⟨g1, g2, g3⟩ := h0 q hin
    rcases hq with ⟨j, hj0, hj, hq⟩ | ⟨l, hl, hq⟩
    · have hn : σ.own q ∨ (m.dmem.get? q).isNone := hq.elim ((ht j hj0 hj).2 q) fun hq ↦
        (h.mine j hj0 hj q (.inl (.inr ⟨hj0, hq⟩))).1
      exact hn.elim g2 (not_isNone_of_isSome g1)
    · exact g3 l hl hq
  · obtain ⟨g1, -, -, g4⟩ := h.mine w hw0 hw q (.inl (.inl hin))
    rcases hq with ⟨j, hj0, hj, hq | ⟨l, hl, hq⟩⟩ | ⟨l, hl, hq⟩
    · exact g4 ⟨_, (ht j hj0 hj).1, hq⟩
    · exact h.ids w hw0 hw q hin j hj0 hj l hl hq
    · obtain ⟨g5, g6⟩ := hs (by omega) l hl q hq
      exact g1.elim g6 (not_isNone_of_isSome g5)

/-- **The workers' thread-locals are fresh** (`WorkersFresh`), where the pool's memory is in live blocks. -/
theorem ThreadsAt.fresh {S : Nat} {m' : MachineData} {p wp : BitVec 64} (h : ThreadsAt σ m σ1 m'.dmem off T)
    (hs : ∀ q, scratchRet m S q → (m.dmem.get? q).isSome ∧ ¬ σ.own q)
    (hp : ∀ q, PoolMem p wp T m'.dmem q → InLive σ1 q)
    (hc : ∀ j, 0 < j → j < T → ScratchAt m'.dmem (scratchCell (σ1.tls j) off) scratchEmpty ∧
      ∀ q, InRange (scratchCell (σ1.tls j) off) scratchCellBytes q → ∀ j', 0 < j' → j' < T → j' ≠ j →
        ¬ InRange (scratchCell (σ1.tls j') off) scratchCellBytes q) :
    WorkersFresh S σ σ1 p wp T σ1.tls off m m' := fun j h0 hj ↦ by
  have hsr : ∀ q, (σ.own q ∨ (m.dmem.get? q).isNone) → ¬ scratchRet m S q := fun q hq hr ↦
    hq.elim (hs q hr).2 (not_isNone_of_isSome (hs q hr).1)
  refine ⟨(hc j h0 hj).1, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq b hb hin ↦
    (h.mine j h0 hj q hq.symm).2.2.2 ⟨b, hb, hin⟩⟩
  · obtain ⟨g1, -, g3, g4⟩ := h.mine j h0 hj q (.inr hq)
    exact ⟨g1, g3, hsr q g1, fun hm ↦ g4 (hp q hm), (hc j h0 hj).2 q hq⟩
  · obtain ⟨g1, g2, g3, g4⟩ := h.mine j h0 hj q (.inl hq)
    exact ⟨g1, g2, g3, hsr q g1, fun hm ↦ g4 (hp q hm), h.words j h0 hj q hq⟩

end

end ProverAsm.Runtime.X64.PoolInit
