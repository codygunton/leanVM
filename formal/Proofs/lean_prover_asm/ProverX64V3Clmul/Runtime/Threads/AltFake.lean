import ProverX64V3Clmul.Runtime.Threads.AltMove
import Bridge.ProverAsm.Statement.Commit.X64

/-!
# The fake idle pool of a placement (BETWEEN-ALTLIB, round 7)

At a host with `POOL` moved to a fake address, each placement holds a fake idle pool: the `Pool` block at `p`, the
workers' array at `wp`, `POOL`'s 12 bytes, all at fake (non-canonical) bytes, no worker started (each `Once` word
reads `1`, not COMPLETE). `FakePool` lists its bytes; `FakePool.poolAt`, `poolPre` and `poolLive` give the pool's
clauses of `PoolReady` from them and from the fake bytes being none of the real things the clauses keep apart.
-/

namespace ProverAsm.Threads.AltLib

open NativeRustcX64 NativeRustc ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64

section
variable [Kraken.Labels]

/-- **A fake idle pool in `d`**: `POOL`'s word and `Once` state, the `Pool`'s words at `p` (the locks free, no
payload, the array at `wp` of `T` workers, `Pool::entry` closed), the array mapped, and no worker started. -/
structure FakePool (p wp : BitVec 64) (T : Nat) (d : DataMem) : Prop where
  align : p.toNat % 128 = 0
  static : WordAt d (addrOf poolLabel) 8 p.toNat
  once : WordAt d (addrOf poolLabel + 8#64) 4 0
  pool : Mapped d p poolBytes
  poolNw : NoWrap p poolBytes
  lock : WordAt d (p + BitVec.ofNat 64 poolDispatchLock) 5 0
  plock : WordAt d (p + BitVec.ofNat 64 poolPanicLock) 5 0
  payload : WordAt d (p + BitVec.ofNat 64 poolPanicPayload) 8 0
  workers : WordAt d (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat
  len : WordAt d (p + BitVec.ofNat 64 poolWorkersLen) 8 T
  closed : WordAt d (p + BitVec.ofNat 64 poolEntry) 8 entryClosed
  array : Mapped d wp (workerBytes * T)
  arrayNw : NoWrap wp (workerBytes * T)
  apart : Apart p poolBytes wp (workerBytes * T)
  idle : ∀ i < T, WordAt d (onceAddr wp i) 4 1

variable {p wp : BitVec 64} {T : Nat} {d : DataMem}

omit [Kraken.Labels] in
theorem mapped_of_inRange {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := by
  have := hm _ hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- No worker started: the pool's memory is the `Pool` and the array. -/
theorem FakePool.mem (h : FakePool p wp T d) {q : BitVec 64} (hq : PoolMem p wp T d q) :
    InRange p poolBytes q ∨ InRange wp (workerBytes * T) q := by
  obtain ⟨-, hq | hq | ⟨i, hi, h0, -⟩⟩ := hq
  · exact .inl hq
  · exact .inr hq
  · exact absurd (h0.2.symm.trans (h.idle i hi).2) (by decide)

theorem FakePool.mapped (h : FakePool p wp T d) {q : BitVec 64} (hq : PoolMem p wp T d q) : (d.get? q).isSome :=
  (h.mem hq).elim (mapped_of_inRange h.pool) (mapped_of_inRange h.array)

/-- **The fake pool is between two dispatches** (`PoolAt`). -/
theorem FakePool.poolAt (h : FakePool p wp T d) (hnp : NoPanic d) : PoolAt p wp T d :=
  ⟨h.static, h.once, h.pool, h.poolNw, h.lock, h.plock, h.payload, h.workers, h.len, h.array, h.arrayNw,
    fun _ hq ↦ h.mapped hq, hnp⟩

/-- **The fake pool's `PoolPre`**, its bytes none of the statics a dispatch reads, `GLOBAL_PANIC_COUNT`, `it`, the
cell, the runtime's or a GOT slot (`hfar`). -/
theorem FakePool.poolPre (h : FakePool p wp T d) (hnp : NoPanic d) {it cell : BitVec 64} {σ : RtState}
    (hfar : ∀ q, InRange p poolBytes q ∨ InRange wp (workerBytes * T) q →
      ¬ DispatchStatics cell q ∧ ¬ InRange (addrOf globalPanicCountLabel) 8 q ∧ q ≠ it ∧
        (∀ i < 8, q ≠ cell + BitVec.ofNat 64 i) ∧ ¬ σ.own q ∧
        ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i) :
    PoolPre p wp T it cell σ d where
  align := h.align
  closed := ⟨_, Nat.le_refl _, h.closed⟩
  pool := h.poolAt hnp
  workers := h.apart
  statics q hq := ⟨(hfar q (h.mem hq)).1, (hfar q (h.mem hq)).2.1⟩
  itApart hq := (hfar _ (h.mem hq)).2.2.1 rfl
  cellApart i hi hq := (hfar _ (h.mem hq)).2.2.2.1 i hi rfl
  own q hq := (hfar q (h.mem hq)).2.2.2.2.1
  got l hl i hi hq := (hfar _ (h.mem hq)).2.2.2.2.2 l hl i hi rfl
  parker i hi h0 := absurd (h0.2.symm.trans (h.idle i hi).2) (by decide)
  parkAligned i _ hi h0 := absurd (h0.2.symm.trans (h.idle i hi).2) (by decide)

/-- **The fake pool's blocks are live** in `σ`, with its workers' records (`σ.thr`) live and aligned. -/
theorem FakePool.poolLive (h : FakePool p wp T d) {σ : RtState} (hp : (p, poolBytes) ∈ σ.live)
    (hw : (wp, workerBytes * T) ∈ σ.live)
    (hthr : ∀ i, 0 < i → i < T → (σ.thr i, threadBytes) ∈ σ.live ∧
      (σ.thr i, threadBytes) ≠ (wp, workerBytes * T) ∧ (σ.thr i).toNat % 8 = 0) :
    PoolLive σ p wp T d :=
  ⟨hp, hw, fun i hi h0 ↦ absurd (h0.2.symm.trans (h.idle i hi).2) (by decide),
    fun i h0 hi ↦ ⟨(hthr i h0 hi).1, (hthr i h0 hi).2.1,
      fun h1 ↦ absurd (h1.2.symm.trans (h.idle i hi).2) (by decide), (hthr i h0 hi).2.2⟩⟩

/-! ## The workers' thread-local storage -/

/-- Worker `i`'s bytes that `TlsScratch` names: its `SCRATCH` cell and its thread-local words. -/
def TlsBytes (tbs : Nat → BitVec 64) (off i : Nat) (p : BitVec 64) : Prop :=
  InRange (scratchCell (tbs i) off) scratchCellBytes p ∨ ThreadWord tbs i p

/-- **The fake workers' thread-local storage in `d`**: from worker `1` on, an empty `SCRATCH` at each block and its
thread-local words mapped, all of it fake (`Fk`), each worker's words off its cell and the cells apart. -/
structure FakeTls (T off : Nat) (tbs : Nat → BitVec 64) (d : DataMem) (Fk : BitVec 64 → Prop) : Prop where
  cell : ∀ i, 0 < i → i < T → ScratchAt d (scratchCell (tbs i) off) scratchEmpty
  word : ∀ i, 0 < i → i < T → ∀ p, ThreadWord tbs i p → (d.get? p).isSome
  inF : ∀ i, 0 < i → i < T → ∀ p, TlsBytes tbs off i p → Fk p
  own : ∀ i, 0 < i → i < T → ∀ p, ThreadWord tbs i p → ¬ InRange (scratchCell (tbs i) off) scratchCellBytes p
  sep : ∀ i j, 0 < i → 0 < j → i < T → j < T → i ≠ j → ∀ p, TlsBytes tbs off i p →
    ¬ InRange (scratchCell (tbs j) off) scratchCellBytes p

omit [Kraken.Labels] in
/-- A scratch survives a change of memory that keeps its cell's and its lines' bytes. -/
theorem ScratchAt.of_agree {d d' : DataMem} {cell : BitVec 64} {line : BitVec 64 × Nat} (h : ScratchAt d cell line)
    (he : ∀ p, InRange cell scratchCellBytes p ∨ InRange line.1 (lineBytes * line.2) p → d'.get? p = d.get? p) :
    ScratchAt d' cell line := by
  obtain ⟨h0, h8, h16, ⟨len, h24, hl⟩, ⟨st, h32, hs⟩, hal, hnw, hml, hmc, hnc⟩ := h
  have hw : ∀ {o n v : Nat}, o + n ≤ scratchCellBytes → WordAt d (cell + BitVec.ofNat 64 o) n v →
      WordAt d' (cell + BitVec.ofNat 64 o) n v := fun ho hw ↦ hw.of_agree fun i hi ↦
    he _ (.inl (InRange.of_off hnc ho (inRange_add hi)))
  have hc0 : cell = cell + BitVec.ofNat 64 0 := (BitVec.add_zero cell).symm
  refine ⟨?_, hw (o := 8) (by decide) h8, hw (o := 16) (by decide) h16, ⟨len, hw (o := 24) (by decide) h24, hl⟩,
    ⟨st, hw (o := 32) (by decide) h32, hs⟩, hal, hnw, fun i hi ↦ ?_, fun i hi ↦ ?_, hnc⟩
  · rw [hc0]; exact hw (o := 0) (by decide) (hc0 ▸ h0)
  · rw [he _ (.inr (inRange_add hi))]; exact hml i hi
  · rw [he _ (.inl (inRange_add hi))]; exact hmc i hi

/-- **The workers' scratches at a placement** (`TlsScratch`): worker `0`'s as the real memory `dr` has them (its cell,
lines and words kept, `hag`), the others the fake ones (`FakeTls`, empty lines). The runtime's bytes and the fake live
blocks are fake and off the workers' bytes; the real live blocks and worker `0`'s bytes are real. -/
theorem tlsScratch_place {σr σ : RtState} {T off : Nat} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat}
    {dr d : DataMem} {Fk : BitVec 64 → Prop}
    (hr : ScratchAt dr (scratchCell (tbs 0) off) (lines 0) ∧
      (0 < (lines 0).2 → lineBlock (lines 0) ∈ σr.live) ∧
      (∀ p, InRange (scratchCell (tbs 0) off) scratchCellBytes p →
        ¬ σr.own p ∧ ¬ InRange (lineBlock (lines 0)).1 (lineBlock (lines 0)).2 p) ∧
      (∀ p, ThreadWord tbs 0 p → (dr.get? p).isSome ∧ ¬ σr.own p ∧
        ¬ InRange (scratchCell (tbs 0) off) scratchCellBytes p) ∧
      ∀ p, TlsBytes tbs off 0 p → ∀ b ∈ σr.live, ¬ InRange b.1 b.2 p)
    (hf : FakeTls T off tbs d Fk) (hl : ∀ i, 0 < i → lines i = scratchEmpty)
    (hag : ∀ p, TlsBytes tbs off 0 p ∨ InRange (lineBlock (lines 0)).1 (lineBlock (lines 0)).2 p →
      d.get? p = dr.get? p)
    (hreal : ∀ p, TlsBytes tbs off 0 p ∨ InRange (lineBlock (lines 0)).1 (lineBlock (lines 0)).2 p → ¬ Fk p)
    (htls : ∀ i < T, σ.tls i = tbs i) (hown : ∀ p, σ.own p → Fk p ∧ ∀ i < T, ¬ TlsBytes tbs off i p)
    (hlive : ∀ b ∈ σ.live, b ∈ σr.live ∨ ∀ q, InRange b.1 b.2 q → ∀ i < T, ¬ TlsBytes tbs off i q)
    (hrl : ∀ b ∈ σr.live, ∀ q, InRange b.1 b.2 q → ¬ Fk q)
    (hl0 : 0 < (lines 0).2 → lineBlock (lines 0) ∈ σ.live) :
    TlsScratch σ T tbs off lines d := by
  obtain ⟨hs0, -, hc0, hw0, hb0⟩ := hr
  have empty : ∀ i, 0 < i → ∀ p, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p := fun i hi p h ↦ by
    rw [hl i hi] at h; simp [lineBlock, scratchEmpty, InRange] at h
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · refine ⟨ScratchAt.of_agree hs0 fun p hp ↦ hag p (hp.elim (fun h ↦ .inl (.inl h)) (fun h ↦ .inr h)), hl0,
      fun j hj hij p hp hq ↦ ?_, fun p hp ↦ ⟨fun ho ↦ hreal p (.inl (.inl hp)) (hown p ho).1, (hc0 p hp).2⟩,
      htls 0 hi, fun p hp ↦ ⟨(hag p (.inl (.inr hp))) ▸ (hw0 p hp).1,
        fun ho ↦ hreal p (.inl (.inr hp)) (hown p ho).1, fun j hj hc ↦ ?_⟩, fun p hp b hb ↦ ?_⟩
    · have hj0 : 0 < j := Nat.pos_of_ne_zero (Ne.symm hij)
      have hF : Fk p := hq.elim (fun h ↦ hf.inF j hj0 hj p (.inl h)) (fun h ↦ absurd h (empty j hj0 p))
      exact hreal p (hp.elim (fun h ↦ .inl (.inl h)) .inr) hF
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact (hw0 p hp).2.2 hc
      · exact hreal p (.inl (.inr hp)) (hf.inF j hj0 hj p (.inl hc))
    · rcases hlive b hb with hb | hb
      · exact hb0 p (hp.elim .inl .inr) b hb
      · exact fun hq ↦ hb p hq 0 hi (hp.elim .inl .inr)
  · have hF : ∀ p, TlsBytes tbs off i p → Fk p := hf.inF i hi0 hi
    refine ⟨hl i hi0 ▸ hf.cell i hi0 hi, fun h ↦ by rw [hl i hi0] at h; exact absurd h (by decide),
      fun j hj hij p hp hq ↦ ?_, fun p hp ↦ ⟨fun ho ↦ (hown p ho).2 i hi (.inl hp), empty i hi0 p⟩,
      htls i hi, fun p hp ↦ ⟨hf.word i hi0 hi p hp, fun ho ↦ (hown p ho).2 i hi (.inr hp), fun j hj hc ↦ ?_⟩,
      fun p hp b hb hq ↦ ?_⟩
    · have hpc : InRange (scratchCell (tbs i) off) scratchCellBytes p :=
        hp.elim id fun h ↦ absurd h (empty i hi0 p)
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact hreal p (hq.elim (fun h ↦ .inl (.inl h)) .inr) (hF p (.inl hpc))
      · exact hq.elim (hf.sep i j hi0 hj0 hi hj hij p (.inl hpc)) (empty j hj0 p)
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact hreal p (.inl (.inl hc)) (hF p (.inr hp))
      · by_cases hij : i = j
        · subst hij; exact hf.own i hi0 hi p hp hc
        · exact hf.sep i j hi0 hj0 hi hj hij p (.inr hp) hc
    · rcases hlive b hb with hb | hb
      · exact hrl b hb p hq (hF p hp)
      · exact hb p hq i hi hp

/-! ## The pool ready at a placement -/

/-- **`PoolReady` at a placement**: the fake idle pool (`FakePool`) and the fake workers (`FakeTls`, their records
`σ.thr i` fake), worker `0`'s scratch, cell, `TOPOLOGY` and `GLOBAL_PANIC_COUNT` real (`htop`, `hcell`, `hnp`, and
`tlsScratch_place`'s premises `hts`). The fake bytes `Fk` are none of the real ones the clauses keep apart
(`hrealF`), and the fake pool none of the fake workers' bytes (`hsepF`). -/
theorem poolReady_place {p wp cell : BitVec 64} {T : Nat} {σ : RtState} {sc : Scratches} {d : DataMem}
    {Fk : BitVec 64 → Prop} (hp : FakePool p wp T d) (hft : FakeTls T sc.off sc.tbs d Fk)
    (hts : TlsScratch σ T sc.tbs sc.off sc.lines d) (htop : TopologyAt T d) (hnp : NoPanic d)
    (hcell : WordAt d cell 8 0 ∧ cell = sc.tbs 0 + addrOf workerIdDtpoffLabel ∧ NoWrap cell 8)
    (hpoolF : ∀ q, InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨ InRange (addrOf poolLabel) poolStaticBytes q →
      Fk q)
    (hrealF : ∀ q, InRange (addrOf topologyLabel) topoBytes q ∨ InRange cell 8 q ∨
      InRange (addrOf globalPanicCountLabel) 8 q ∨ InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 q ∨
      ThreadRo q ∨ (∃ l ∈ startStatics, InRange (addrOf l.1) l.2 q) ∨ TlsBytes sc.tbs sc.off 0 q ∨
      (∃ l ∈ runtimeSyms, ∃ i < 8, q = gotAddr l + BitVec.ofNat 64 i) → ¬ Fk q)
    (hstatic : ∀ q, InRange (addrOf poolLabel) poolStaticBytes q → ¬ InRange p poolBytes q ∧
      ¬ InRange wp (workerBytes * T) q)
    (hfar : ∀ q, InRange p poolBytes q ∨ InRange wp (workerBytes * T) q → ¬ σ.own q)
    (hsepF : ∀ q, (∃ i, 0 < i ∧ i < T ∧ (InRange (σ.thr i) threadBytes q ∨ ThreadWord sc.tbs i q)) →
      Fk q ∧ ¬ InRange p poolBytes q ∧ ¬ InRange wp (workerBytes * T) q ∧ ¬ InRange (addrOf poolLabel) poolStaticBytes q)
    (hstat : ∀ q, (∃ l ∈ startStatics, InRange (addrOf l.1) l.2 q) →
      ¬ InRange (addrOf topologyLabel) topoBytes q ∧ ¬ InRange cell 8 q ∧ ¬ InRange (addrOf globalPanicCountLabel) 8 q ∧
        ¬ InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 q ∧ ¬ ThreadRo q)
    (hgot0 : CellsGot 1 sc.tbs sc.off) (hgotF : ∀ q, Fk q → GotApart q 1)
    (htls0 : ∀ i, 0 < i → i < T → σ.tls i ≠ 0)
    (hlive : (p, poolBytes) ∈ σ.live ∧ (wp, workerBytes * T) ∈ σ.live ∧
      ∀ i, 0 < i → i < T → (σ.thr i, threadBytes) ∈ σ.live ∧
        (σ.thr i, threadBytes) ≠ (wp, workerBytes * T) ∧ (σ.thr i).toNat % 8 = 0) :
    PoolReady σ T p wp cell sc d := by
  -- a byte of the `T` workers' fake memory is fake and off the pool
  have hlate : ∀ q, LateMem σ T sc.tbs q → (∃ l ∈ startStatics, InRange (addrOf l.1) l.2 q) ∨
      (Fk q ∧ ¬ InRange p poolBytes q ∧ ¬ InRange wp (workerBytes * T) q ∧
        ¬ InRange (addrOf poolLabel) poolStaticBytes q) := by
    rintro q ((⟨i, hi0, hi, hq | ⟨l, hl, hq⟩⟩ | hs) | ⟨i, hi0, hi, hq⟩)
    · exact .inr (hsepF q ⟨i, hi0, hi, .inl hq⟩)
    · exact .inr (hsepF q ⟨i, hi0, hi, .inr (.inr ⟨hi0, l, hl, hq⟩)⟩)
    · exact .inl hs
    · exact .inr (hsepF q ⟨i, hi0, hi, .inr (.inl hq)⟩)
  have hstF : ∀ q, (∃ l ∈ startStatics, InRange (addrOf l.1) l.2 q) → ¬ Fk q :=
    fun q h ↦ hrealF q (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  have hmem : ∀ q, PoolMem p wp T d q → Fk q := fun q h ↦ hpoolF q ((hp.mem h).elim .inl (.inr ∘ .inl))
  have hPF : ∀ q, InRange p poolBytes q ∨ InRange wp (workerBytes * T) q → Fk q :=
    fun q h ↦ hpoolF q (h.elim .inl (.inr ∘ .inl))
  have self : ∀ {a : BitVec 64} {n : Nat}, 0 < n → InRange a n a := fun {a n} h ↦ by
    simpa [InRange] using h
  -- the fake pool's bytes are none of the real things
  have far : ∀ q, InRange p poolBytes q ∨ InRange wp (workerBytes * T) q →
      ¬ DispatchStatics cell q ∧ ¬ InRange (addrOf globalPanicCountLabel) 8 q ∧
        q ≠ sc.tbs 0 + addrOf inTaskDtpoffLabel ∧ (∀ i < 8, q ≠ cell + BitVec.ofNat 64 i) ∧ ¬ σ.own q ∧
        ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i := fun q hq ↦ by
    have hF := hPF q hq
    refine ⟨fun hd ↦ ?_, fun h ↦ hrealF q (.inr (.inr (.inl h))) hF,
      fun e ↦ hrealF q (.inr (.inr (.inr (.inl (e ▸ self (by decide)))))) hF,
      fun i hi e ↦ hrealF q (.inr (.inl (e ▸ inRange_add hi))) hF, hfar q hq,
      fun l hl i hi e ↦ hrealF q (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨l, hl, i, hi, e⟩))))))) hF⟩
    rcases hd with h | h | h
    · exact hrealF q (.inl h) hF
    · exact hq.elim (hstatic q h).1 (hstatic q h).2
    · exact hrealF q (.inr (.inl h)) hF
  refine ⟨⟨htop, fun _ ↦ hp.poolPre hnp far, hcell.1, hts, hcell.2.1, hcell.2.2,
    fun _ ↦ hp.poolLive hlive.1 hlive.2.1 hlive.2.2, fun i hi ↦ ?_, hnp⟩, fun i hi ↦ ?_, fun _ q hq ↦ ?_,
    fun _ ↦ ⟨fun h ↦ ?_, htls0, fun q hq ↦ ⟨fun h ↦ hrealF q (.inr (.inr (.inr (.inr (.inl hq))))) (hmem q h),
      fun h ↦ ?_⟩⟩, fun i _ hi h0 ↦ absurd (h0.2.symm.trans (hp.idle i hi).2) (by decide)⟩
  · -- `POOL`'s 12 bytes: its word and its `Once` state
    by_cases h8 : i < 8
    · exact hp.static.1 i h8
    · have := hp.once.1 (i - 8) (by unfold poolStaticBytes at hi; omega)
      rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 8 + (i - 8) = i by omega] at this
  · -- the cells and words apart from the GOT
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact hgot0 0 (by decide)
    · refine ⟨fun l hl j hj hin ↦ ?_, fun q hq ↦ hgotF q (hft.inF i hi0 hi q (.inr hq))⟩
      exact hgotF _ (hft.inF i hi0 hi _ (.inl hin)) l hl j hj (self (by decide))
  · -- what the workers write is off the pool, the statics a dispatch reads and the panic count
    rcases hlate q hq with hs | ⟨hF, h1, h2, h3⟩
    · refine ⟨fun h ↦ hstF q hs (hPF q (.inl h)), fun h ↦ hstF q hs (hPF q (.inr h)), fun hd ↦ ?_,
        (hstat q hs).2.2.1⟩
      rcases hd with h | h | h
      · exact (hstat q hs).1 h
      · exact hstF q hs (hpoolF q (.inr (.inr h)))
      · exact (hstat q hs).2.1 h
    · refine ⟨h1, h2, fun hd ↦ ?_, fun h ↦ hrealF q (.inr (.inr (.inl h))) hF⟩
      rcases hd with h | h | h
      · exact hrealF q (.inl h) hF
      · exact h3 h
      · exact hrealF q (.inr (.inl h)) hF
  · rcases hlate _ h with hs | ⟨hF, -⟩
    · exact (hstat _ hs).2.2.2.1 (self (by decide))
    · exact hrealF _ (.inr (.inr (.inr (.inl (self (by decide)))))) hF
  · rcases hlate q h with hs | ⟨hF, -⟩
    · exact (hstat q hs).2.2.2.2 hq
    · exact hrealF q (.inr (.inr (.inr (.inr (.inl hq))))) hF

/-! ## The counter runtime at a placement -/

omit [Kraken.Labels] in
/-- **Live blocks at a placement** (`LiveApart`): the real ones `Lr` as the real memory `dr` has them (their bytes
kept, `hag`; real, so none of the fake runtime's), the fake ones `Lf` apart from each other, from the runtime's bytes
and mapped; the real ones off the fake bytes `Fk`, the fake ones in them. -/
theorem liveApart_place {σr σ : RtState} {dr d : DataMem} {Fk : BitVec 64 → Prop} {Lr Lf : List (BitVec 64 × Nat)}
    (hr : LiveApart σr dr) (hLr : ∀ b ∈ Lr, b ∈ σr.live) (hLrp : Lr.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
    (hlive : σ.live = Lr ++ Lf)
    (hag : ∀ b ∈ Lr, ∀ i < b.2, d.get? (b.1 + BitVec.ofNat 64 i) = dr.get? (b.1 + BitVec.ofNat 64 i))
    (hrF : ∀ b ∈ Lr, ∀ i < b.2, ¬ Fk (b.1 + BitVec.ofNat 64 i)) (hown : ∀ q, σ.own q → Fk q)
    (hf : (∀ b ∈ Lf, ∀ i < b.2, Fk (b.1 + BitVec.ofNat 64 i) ∧ ¬ σ.own (b.1 + BitVec.ofNat 64 i)) ∧
      (Lf.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧ ∀ b ∈ Lf, Mapped d b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧
        b.2 < 2 ^ 61 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64)
    (hapart : ∀ b ∈ Lr, ∀ b' ∈ Lf, Apart b.1 b.2 b'.1 b'.2) :
    LiveApart σ d := by
  obtain ⟨-, -, hm⟩ := hr
  refine ⟨fun b hb i hi ho ↦ ?_, ?_, fun b hb ↦ ?_⟩
  · rw [hlive] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hrF b hb i hi (hown _ ho)
    · exact (hf.1 b hb i hi).2 ho
  · unfold LiveDisjoint; rw [hlive]
    exact List.pairwise_append.mpr ⟨hLrp, hf.2.1, hapart⟩
  · rw [hlive] at hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨h1, h2⟩ := hm b (hLr b hb)
      exact ⟨fun i hi ↦ by rw [hag b hb i hi]; exact h1 i hi, h2⟩
    · exact hf.2.2 b hb

/-- **The counter runtime at a placement** (`RtAt`): the counter reads `i` (the pinned state `gs i`), each named
worker's `CURRENT` word (fake) holds its record's address plus `16` (the started case), the live blocks as
`liveApart_place` gives them, the GOT slots real. -/
theorem rtAt_place {B L M i : Nat} {cur τ : BitVec 64} {gs : Nat → RtState} {hτ} {d : DataMem}
    (hi : i < M) (hctr : WordAt d τ L i)
    (hcur : ∀ j, 0 < j → (gs i).tls j ≠ 0 → (∀ q, InRange ((gs i).tls j + cur) 8 q → (gs i).own q) ∧
      WordAt d ((gs i).tls j + cur) 8 ((gs i).thr j + 16#64).toNat ∧ ((gs i).thr j + 16#64).toNat ≠ 0)
    (hla : LiveApart (gs i) d) (hgot : GotSlots (gs i) d) :
    RtAt (rtC B L cur τ gs M hτ) (gs i) d :=
  ⟨⟨i, hi, hctr, rfl, fun j hj ht ↦ ⟨(hcur j hj ht).1, _, (hcur j hj ht).2.1, fun _ ↦ rfl,
    fun h ↦ absurd h (hcur j hj ht).2.2⟩⟩, hla, hgot⟩

end

/-! ## The real relations between two moments, at the placements -/

section Rel
variable {X X' F R R' : BitVec 64 → Prop} {d d' f f' : DataMem}

theorem stripOf_X {q : BitVec 64} (hF : ¬ F q) (hx : X q) : (stripOf X F d f).get? q = none :=
  (stripOf_strip (X := X) (F := F) d f q hF).1 (.inr hx)

theorem stripOf_nX {q : BitVec 64} (hF : ¬ F q) (hx : ¬ X q) : (stripOf X F d f).get? q = d.get? q :=
  (stripOf_strip (X := X) (F := F) d f q hF).2 fun h' ↦ h'.elim id hx

/-- **A real `SameOutside`, at two placements**: off `R'`, the placements map the same real bytes (`hX`), the real
bytes that changed and that either maps are in `R'` (`hR`), and the fake ones are kept (`hF`). -/
theorem sameOutside_strip (h : SameOutside d d' R) (hR : ∀ q, ¬ F q → R q → ¬ X q ∨ ¬ X' q → R' q)
    (hX : ∀ q, ¬ F q → ¬ R' q → (X q ↔ X' q)) (hF : ∀ q, F q → ¬ R' q → f'.get? q = f.get? q) :
    SameOutside (stripOf X F d f) (stripOf X' F d' f') R' := fun q hq ↦ by
  by_cases hFq : F q
  · rw [stripOf_F hFq, stripOf_F hFq]; exact hF q hFq hq
  · by_cases hx : X q
    · rw [stripOf_X hFq hx, stripOf_X hFq ((hX q hFq hq).mp hx)]
    · rw [stripOf_nX hFq hx, stripOf_nX hFq fun h' ↦ hx ((hX q hFq hq).mpr h')]
      exact h q fun hr ↦ hq (hR q hFq hr (.inl hx))

/-- **A real `KeptOff`, at two placements**, as `sameOutside_strip`. -/
theorem keptOff_strip (h : KeptOff R d d') (hR : ∀ q, ¬ F q → R q → ¬ X q → R' q)
    (hX : ∀ q, ¬ F q → ¬ R' q → ¬ X q → ¬ X' q)
    (hF : ∀ q, F q → ¬ R' q → (f.get? q).isSome → (f'.get? q).isSome) :
    KeptOff R' (stripOf X F d f) (stripOf X' F d' f') := fun q hq hm ↦ by
  by_cases hFq : F q
  · rw [stripOf_F hFq] at hm ⊢; exact hF q hFq hq hm
  · by_cases hx : X q
    · rw [stripOf_X hFq hx] at hm; cases hm
    · rw [stripOf_nX hFq hx] at hm
      rw [stripOf_nX hFq (hX q hFq hq hx)]
      exact h q (fun hr ↦ hq (hR q hFq hr hx)) hm

end Rel

/-! ## A dispatching callee's return at the placements -/

section Ret
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- **No worker of the fake pool starts**: `Woken` holds between two memories where every `Once` word reads `1`. -/
theorem woken_idle {T : Nat} {wp : BitVec 64} {thr : Nat → BitVec 64} {d d' : DataMem}
    (h' : ∀ i < T, WordAt d' (onceAddr wp i) 4 1) (h : ∀ i < T, WordAt d (onceAddr wp i) 4 1) :
    Woken T wp thr d d' := fun i _ hi ↦
  ⟨fun h0 ↦ absurd (h0.2.symm.trans (h i hi).2) (by decide),
    fun _ h0 ↦ absurd (h0.2.symm.trans (h' i hi).2) (by decide)⟩

omit [Kraken.Labels] in
/-- **The hole at the placements**: no real memory maps the hole (`HoleUnmapped`), and no fake byte is in it. -/
theorem holeKept_place {X X' F : BitVec 64 → Prop} {m m' : MachineData} {f f' : DataMem}
    (hhole' : HoleUnmapped m'.dmem) (hF : ∀ q, F q → ¬ InHole q) :
    HoleKept { m with dmem := stripOf X F m.dmem f } { m' with dmem := stripOf X' F m'.dmem f' } := fun q hq _ ↦ by
  show (stripOf X' F m'.dmem f').get? q |>.isNone
  by_cases hx : X' q
  · rw [stripOf_X (fun h ↦ hF q h hq) hx]; rfl
  · rw [stripOf_nX (fun h ↦ hF q h hq) hx]; exact hhole' q hq

/-- **The pool and the runtime after a dispatching call, at the placements** (`DispatchRt`): the counter runtime at
the return (`hrt'`), the fake pool ready and idle there (`hpr'`, `FakePool`), and the pinned states'
live blocks, lines, runtime bytes and threads as the call leaves them (`hlive`, `hlines`, `hnew`, `hown`, `hth`). -/
theorem dispatchRt_place {rt : Runtime} {σ σ' : RtState} {p wp cell : BitVec 64} {T : Nat} {sc : Scratches}
    {lines' : Nat → BitVec 64 × Nat} {m m' : MachineData} (hrt' : RtAt rt σ' m'.dmem)
    (hlive : ∀ b ∈ σ.live, b ∉ sc.blocks T → b ∈ σ'.live)
    (hpr' : PoolReady σ' T p wp cell { sc with lines := lines' } m'.dmem)
    (hf' : FakePool p wp T m'.dmem)
    (hlines : ∀ i < T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q → RtMem σ T sc.lines m.dmem q)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → RtMem σ T sc.lines m.dmem q)
    (hown : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (sc.blocks T) q)
    (hth : SameThreads σ σ') :
    DispatchRt rt σ σ' p wp cell T sc [] lines' m m' :=
  ⟨hrt', fun b hb hnb _ ↦ hlive b hb hnb, hpr', fun q hq ↦
    .inl ⟨hq.1, (hf'.mem hq).elim .inl (.inr ∘ .inl)⟩,
    fun i hi q hq ↦ .inl (hlines i hi q hq), fun b hb hnb q hq ↦ .inl (hnew b hb hnb q hq),
    fun q hq ↦ (hown q hq).elim .inl fun h ↦ h.elim (.inr ∘ .inl) fun h ↦ .inr (.inr (by simpa using h)), hth⟩

end Ret

end ProverAsm.Threads.AltLib
