module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnvInst

/-!
# A dispatch on a ready pool keeps `runEnv` ready (x86-64)

`runEnv_dispatch`: from the pool ready (`UpAt`) in `m` to the end of a dispatch in `m'`, `DispatchEnv.Next` of `runEnv`.
A dispatch changes the `Pool`'s bytes and the parker words, which `keep` does not allow, and may regrow a scratch line.
Its premises are what the dispatch kit has at its end: `RtStep`, the pool between two dispatches, the workers'
array (a worker may start meanwhile), and the dispatcher's fixed bytes kept.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (threadOf_congr once_congr)

public section

/-- An array that is kept (`Woken`). -/
theorem Woken.of_kept {T : Nat} {wp : BitVec 64} {thr : Nat → BitVec 64} {d d' : DataMem}
    (h : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q) : Woken T wp thr d d' := fun _ _ hi ↦
  ⟨fun ho ↦ ⟨once_congr hi h ho, threadOf_congr hi h⟩,
    fun hn ho ↦ absurd (once_congr hi (fun q hq ↦ (h q hq).symm) ho) hn⟩

/-- **A dispatch from a ready pool**, from memory `d` (the runtime at `σ`, the scratches holding `lines`) to `d'` (at
`σ'`, `lines'`), which left the new blocks `nb` live: `up`, `T2`: the pool before it; `thr` to `own`: what `RtStep`
says; `pool`, `closed`, `woken`, `arr0`: the pool after it, closed by the site's wait, its array, where a worker may
have started (not the dispatcher, worker `0`); `got`: the GOT slots; `fix`: the dispatcher's fixed bytes but its
`SCRATCH` cell kept, of `TOPOLOGY` and `POOL` what a dispatch reads; `env`: std's environment lock kept; `mapped`: the
bytes read are data memory; `nbLive`, `nbNew`: the blocks `nb` are live, and new or made of a freed line. -/
structure DispDone [Kraken.Labels] (off T : Nat) (σ σ' : RtState) (d d' : DataMem) (p wp : BitVec 64)
    (lines lines' : Nat → BitVec 64 × Nat) (nb : List Region) : Prop where
  ok : RunOk off σ d T
  up : UpAt off σ d T p wp lines
  T2 : 2 ≤ T
  apart : LiveApart σ d
  thr : SameThreads σ σ'
  apart' : LiveApart σ' d'
  tls : TlsScratch σ' T σ.tls off lines' d'
  lineSrc : ∀ i < T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q → RtMem σ T lines d q
  live : ∀ b ∈ σ.live, (∀ i < T, b ≠ lineBlock (lines i)) → b ∈ σ'.live
  fresh : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → RtMem σ T lines d q
  own : ∀ q, σ'.own q → RtMem σ T lines d q
  pool : PoolAt p wp T d'
  closed : ∃ v, entryClosed ≤ v ∧ WordAt d' (p + BitVec.ofNat 64 poolEntry) 8 v
  woken : Woken T wp σ.thr d d'
  arr0 : ∀ q, InRange wp workerBytes q → d'.get? q = d.get? q
  got : GotSlots σ d
  fix : ∀ q, InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
    InRange (addrOf globalPanicCountLabel) 8 q ∨ InRange (itOf σ) 1 q ∨ InRange (cellOf σ) 8 q → d'.get? q = d.get? q
  env : ∀ q, InRange (addrOf envLockLabel) 12 q → d'.get? q = d.get? q
  mapped : ∀ q, RunReads off σ d q → (d'.get? q).isSome
  nbLive : ∀ b ∈ nb, b ∈ σ'.live ∧ ∀ i < T, b ≠ lineBlock (lines' i)
  nbNew : ∀ b ∈ nb, b ∈ σ.live → ∃ i < T, b = lineBlock (lines i)

namespace DispDone

variable [Kraken.Labels] {off T : Nat} {σ σ' : RtState} {d d' : DataMem} {p wp : BitVec 64}
  {lines lines' : Nat → BitVec 64 × Nat} {nb : List Region} {b : Region} {q : BitVec 64}

theorem pool0 (D : DispDone off T σ σ' d d' p wp lines lines' nb) : PoolAt p wp T d := (D.up.ready.1.2.1 D.T2).pool

theorem tls0 (D : DispDone off T σ σ' d d' p wp lines lines' nb) : TlsScratch σ T σ.tls off lines d :=
  D.up.ready.1.2.2.2.1

/-- A line of a byte or more is live, and named by the environment. -/
theorem line_live (D : DispDone off T σ σ' d d' p wp lines lines' nb) {i : Nat} (hi : i < T)
    (hq : InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) :
    0 < (lines i).2 ∧ lineBlock (lines i) ∈ σ.live := by
  have hpos : 0 < (lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
    unfold InRange lineBlock at hq
    rw [h0, Nat.mul_zero] at hq
    exact Nat.not_lt_zero _ hq
  exact ⟨hpos, (D.tls0 i hi).2.1 hpos⟩

theorem line_run (D : DispDone off T σ σ' d d' p wp lines lines' nb) {i : Nat} (hi : i < T) (hpos : 0 < (lines i).2) :
    RunLine off σ d (lineBlock (lines i)) := by
  obtain ⟨⟨-, g1, g2, -⟩, -⟩ := D.tls0 i hi
  exact .inr ⟨T, D.ok.topo, D.T2, p, wp, D.pool0, i, hi, lines i, g1, g2, hpos, rfl⟩

/-- A byte the environment reads is none that the runtime could change. -/
theorem reads_off (D : DispDone off T σ σ' d d' p wp lines lines' nb) (hq : RunReads off σ d q) :
    ¬ RtMem σ T lines d q := by
  obtain ⟨h1, h2, h3⟩ := D.ok.reads q hq
  rintro (h | h | ⟨i, hi, h⟩)
  · exact h1 h
  · exact not_none_of_some h2 h
  · obtain ⟨hpos, hl⟩ := D.line_live hi h
    obtain ⟨T1, ht, h4, p1, wp1, hp, hn⟩ := h3 _ hl h
    obtain rfl := topo_eq ht D.ok.topo
    obtain ⟨rfl, rfl⟩ := pool_eq hp D.pool0
    exact D.up.linesOff h4 i hi hpos hn

/-- **A block live before the dispatch that is made of what the runtime could change is an old line.** -/
theorem old_line (D : DispDone off T σ σ' d d' p wp lines lines' nb) (hb : b ∈ σ.live)
    (hs : ∀ q, InRange b.1 b.2 q → RtMem σ T lines d q) :
    ∃ i < T, b = lineBlock (lines i) ∧ 0 < (lines i).2 := by
  have hpos := (D.apart.2.2 b hb).2.2.2.2.1
  have hk : InRange b.1 b.2 b.1 := inRange_self hpos
  rcases hs _ hk with h | h | ⟨i, hi, h⟩
  · have := D.apart.1 b hb _ hk
    rw [eq_add_off] at this
    exact absurd h this
  · have := (D.apart.2.2 b hb).1 _ hk
    rw [eq_add_off] at this
    exact absurd h (not_none_of_some this)
  · obtain ⟨hp, hl⟩ := D.line_live hi h
    by_cases he : b = lineBlock (lines i)
    · exact ⟨i, hi, he, hp⟩
    · exact (live_not_both D.apart hb hl he hk h).elim

theorem topo' (D : DispDone off T σ σ' d d' p wp lines lines' nb) : TopologyAt T d' :=
  ProverX64V3Clmul.Runtime.TopologyAt.of_agree D.ok.topo fun _ hi ↦
    D.fix _ (.inl (inR (Nat.lt_of_lt_of_le hi (by decide))))

theorem onPool (D : DispDone off T σ σ' d d' p wp lines lines' nb) {F : Nat → BitVec 64 → BitVec 64 → Prop} :
    OnPool d F ↔ F T p wp := by
  constructor
  · rintro ⟨T1, ht, -, p1, wp1, hp1, hf⟩
    obtain rfl := topo_eq ht D.ok.topo
    obtain ⟨rfl, rfl⟩ := pool_eq hp1 D.pool0
    exact hf
  · exact fun hf ↦ ⟨T, D.ok.topo, D.T2, p, wp, D.pool0, hf⟩

theorem onPool' (D : DispDone off T σ σ' d d' p wp lines lines' nb) {F : Nat → BitVec 64 → BitVec 64 → Prop} :
    OnPool d' F ↔ F T p wp := by
  constructor
  · rintro ⟨T1, ht, -, p1, wp1, hp1, hf⟩
    obtain rfl := topo_eq ht D.topo'
    obtain ⟨rfl, rfl⟩ := pool_eq hp1 D.pool
    exact hf
  · exact fun hf ↦ ⟨T, D.topo', D.T2, p, wp, D.pool, hf⟩

/-- A worker started after the dispatch had started before it, with the same handle, or has its record as handle. -/
theorem started (D : DispDone off T σ σ' d d' p wp lines lines' nb) {i : Nat} (hi : i < T) :
    (WordAt d (onceAddr wp i) 4 0 → WordAt d' (onceAddr wp i) 4 0 ∧ threadOf d' wp i = threadOf d wp i) ∧
    (WordAt d' (onceAddr wp i) 4 0 → (WordAt d (onceAddr wp i) 4 0 ∧ threadOf d' wp i = threadOf d wp i) ∨
      (0 < i ∧ threadOf d' wp i = σ.thr i)) := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · have h1 : ∀ q, InRange wp (workerBytes * 1) q → d'.get? q = d.get? q := fun q hq ↦
      D.arr0 q (by rwa [Nat.mul_one] at hq)
    exact ⟨fun ho ↦ ⟨once_congr Nat.one_pos h1 ho, threadOf_congr Nat.one_pos h1⟩,
      fun ho ↦ .inl ⟨once_congr Nat.one_pos (fun q hq ↦ (h1 q hq).symm) ho, threadOf_congr Nat.one_pos h1⟩⟩
  · obtain ⟨h1, h2⟩ := D.woken i h0 hi
    refine ⟨h1, fun ho ↦ ?_⟩
    by_cases hd : WordAt d (onceAddr wp i) 4 0
    · exact .inl ⟨hd, (h1 hd).2⟩
    · exact .inr ⟨h0, h2 hd ho⟩

/-- The pool's blocks are those before the dispatch: the records of the workers that had not started are among them. -/
theorem needs_iff (D : DispDone off T σ σ' d d' p wp lines lines' nb) (b : Region) :
    PoolNeeds σ T p wp d' b ↔ PoolNeeds σ T p wp d b := by
  constructor
  · rintro (h | h | ⟨i, hi, ho, rfl⟩ | h)
    · exact .inl h
    · exact .inr (.inl h)
    · rcases (D.started hi).2 ho with ⟨ho', e⟩ | ⟨h0, e⟩
      · exact .inr (.inr (.inl ⟨i, hi, ho', by rw [e]⟩))
      · exact .inr (.inr (.inr ⟨i, h0, hi, by rw [e]⟩))
    · exact .inr (.inr (.inr h))
  · rintro (h | h | ⟨i, hi, ho, rfl⟩ | h)
    · exact .inl h
    · exact .inr (.inl h)
    · obtain ⟨ho', e⟩ := (D.started hi).1 ho
      exact .inr (.inr (.inl ⟨i, hi, ho', by rw [e]⟩))
    · exact .inr (.inr (.inr h))

omit [Kraken.Labels] in
/-- The parker word of a worker with the same handle. -/
theorem parker_eq {i : Nat} (e : threadOf d' wp i = threadOf d wp i) : parkerOf d' wp i = parkerOf d wp i :=
  congrArg (· + BitVec.ofNat 64 threadParker) e

/-- The pool's memory after the dispatch: the pool's before it, or a record's bytes. -/
theorem poolMem_cases (D : DispDone off T σ σ' d d' p wp lines lines' nb) (hq : PoolMem p wp T d' q) :
    PoolMem p wp T d q ∨ StartMem σ T σ.tls q := by
  obtain ⟨hT, hq | hq | ⟨i, hi, ho, hq⟩⟩ := hq
  · exact .inl ⟨hT, .inl hq⟩
  · exact .inl ⟨hT, .inr (.inl hq)⟩
  · have hq : InRange (parkerOf d' wp i) 4 q := hq
    rcases (D.started hi).2 ho with ⟨ho', e⟩ | ⟨h0, e⟩
    · rw [parker_eq e] at hq
      exact .inl ⟨hT, .inr (.inr ⟨i, hi, ho', hq⟩)⟩
    · have := inRange_parker hq
      rw [e] at this
      exact .inr (.inl ⟨i, h0, hi, .inl this⟩)

/-- The pool's bytes are those before the dispatch. -/
theorem bytes_iff (D : DispDone off T σ σ' d d' p wp lines lines' nb) (q : BitVec 64) :
    PoolBytes off σ T p wp d' q ↔ PoolBytes off σ T p wp d q := by
  have hT := D.T2
  constructor
  · rintro (hq | hq | ⟨i, hi, ⟨-, h0, ho, hq⟩ | hq⟩ | hq)
    · exact (D.poolMem_cases hq).imp_right fun h ↦ .inr (.inr ⟨hT, h⟩)
    · exact .inr (.inl hq)
    · rcases (D.started hi).2 ho with ⟨ho', e⟩ | ⟨-, e⟩
      · exact .inr (.inr (.inl ⟨i, hi, .inl ⟨hT, h0, ho', by rwa [e] at hq⟩⟩))
      · exact .inr (.inr (.inr ⟨hT, .inl ⟨i, h0, hi, .inl (by rwa [e] at hq)⟩⟩))
    · exact .inr (.inr (.inl ⟨i, hi, .inr hq⟩))
    · exact .inr (.inr (.inr hq))
  · rintro (⟨-, hq | hq | ⟨i, hi, ho, hq⟩⟩ | hq | ⟨i, hi, ⟨-, h0, ho, hq⟩ | hq⟩ | hq)
    · exact .inl ⟨hT, .inl hq⟩
    · exact .inl ⟨hT, .inr (.inl hq)⟩
    · have hq : InRange (parkerOf d wp i) 4 q := hq
      obtain ⟨ho', e⟩ := (D.started hi).1 ho
      rw [← parker_eq e] at hq
      exact .inl ⟨hT, .inr (.inr ⟨i, hi, ho', hq⟩)⟩
    · exact .inr (.inl hq)
    · obtain ⟨ho', e⟩ := (D.started hi).1 ho
      exact .inr (.inr (.inl ⟨i, hi, .inl ⟨hT, h0, ho', by rwa [e]⟩⟩))
    · exact .inr (.inr (.inl ⟨i, hi, .inr hq⟩))
    · exact .inr (.inr (.inr hq))

/-- The bytes read and the pool's blocks are those before the dispatch. -/
theorem same (D : DispDone off T σ σ' d d' p wp lines lines' nb) :
    (∀ q, RunReads off σ' d' q ↔ RunReads off σ d q) ∧ ∀ b, PoolNeeds σ' T p wp d' b ↔ PoolNeeds σ T p wp d b := by
  obtain ⟨eR, -, -, -, eP, -⟩ := of_threads (off := off) D.thr
  refine ⟨fun q ↦ ?_, fun b ↦ by rw [eP]; exact D.needs_iff b⟩
  rw [eR]
  exact or_congr Iff.rfl (or_congr (onThreads_congr D.ok.topo D.topo')
    ((D.onPool' (F := fun T p wp ↦ PoolBytes off σ T p wp d' q)).trans ((D.bytes_iff q).trans
      (D.onPool (F := fun T p wp ↦ PoolBytes off σ T p wp d q)).symm)))

/-- A block of the pool is live, and no line of a scratch. -/
theorem blk_live (D : DispDone off T σ σ' d d' p wp lines lines' nb) (hb : PoolNeeds σ T p wp d b) :
    b ∈ σ.live ∧ ∀ i < T, b ≠ lineBlock (lines i) := by
  have hl := D.ok.needs_live (.inr (D.onPool.mpr hb))
  refine ⟨hl, fun i hi he ↦ ?_⟩
  have hpos := (D.apart.2.2 b hl).2.2.2.2.1
  rw [he] at hpos hb
  refine D.up.linesOff D.T2 i hi (Nat.pos_of_ne_zero fun h0 ↦ ?_) hb
  unfold lineBlock at hpos
  rw [h0, Nat.mul_zero] at hpos
  exact Nat.lt_irrefl _ hpos

/-- The pool's blocks are live after the dispatch. -/
theorem live' (D : DispDone off T σ σ' d d' p wp lines lines' nb) : PoolLive σ' p wp T d' := by
  have hl : ∀ {b}, PoolNeeds σ T p wp d b → b ∈ σ'.live := fun hb ↦ D.live _ (D.blk_live hb).1 (D.blk_live hb).2
  obtain ⟨-, -, h3, h4⟩ := D.up.ready.1.2.2.2.2.2.2.1 D.T2
  refine ⟨hl (.inl rfl), hl (.inr (.inl rfl)), fun i hi ho ↦ ?_, fun i h0 hi ↦ ?_⟩
  · rcases (D.started hi).2 ho with ⟨ho', e⟩ | ⟨h0, e⟩
    · rw [e]
      exact ⟨hl (.inr (.inr (.inl ⟨i, hi, ho', rfl⟩))), (h3 i hi ho').2⟩
    · rw [e]
      exact ⟨hl (.inr (.inr (.inr ⟨i, h0, hi, rfl⟩))), (h4 i h0 hi).2.1⟩
  · rw [D.thr.2]
    refine ⟨hl (.inr (.inr (.inr ⟨i, h0, hi, rfl⟩))), (h4 i h0 hi).2.1, fun ho ↦ ?_⟩
    rcases (D.started hi).2 ho with ⟨ho', e⟩ | ⟨-, e⟩
    · exact e.trans ((h4 i h0 hi).2.2 ho')
    · exact e

/-- A byte of the pool's memory after the dispatch is in one of its blocks. -/
theorem mem_blk (D : DispDone off T σ σ' d d' p wp lines lines' nb) (hq : PoolMem p wp T d' q) :
    ∃ b, PoolNeeds σ T p wp d b ∧ InRange b.1 b.2 q := by
  obtain ⟨-, hq | hq | ⟨i, hi, ho, hq⟩⟩ := hq
  · exact ⟨_, .inl rfl, hq⟩
  · exact ⟨_, .inr (.inl rfl), hq⟩
  · exact ⟨_, (D.needs_iff _).mp (.inr (.inr (.inl ⟨i, hi, ho, rfl⟩))), inRange_parker hq⟩

/-- `PoolReady` after the dispatch. -/
theorem ready' (D : DispDone off T σ σ' d d' p wp lines lines' nb) :
    PoolReady σ' T p wp (cellOf σ') (scOf σ' off lines') d' := by
  obtain ⟨-, -, -, -, -, -, eC, eS, -⟩ := of_threads (off := off) D.thr
  rw [eC, eS]
  obtain ⟨⟨-, -, hw, -, hcell, hcn, -, -, -⟩, hcg⟩ := D.up.ready
  have hw' : WordAt d' (cellOf σ) 8 0 := word_in0 (Nat.le_refl 8)
    (fun q hq ↦ D.fix q (.inr (.inr (.inr (.inr hq))))) hw
  have hown : ∀ q, PoolMem p wp T d' q → ¬ σ'.own q := fun q hq ho ↦
    D.reads_off (.inr (.inr (D.onPool.mpr ((D.bytes_iff q).mp (.inl hq))))) (D.own q ho)
  have hpre : PoolPre p wp T (itOf σ) (cellOf σ) σ' d' := by
    refine poolPre_of_live (D.up.ready.1.2.1 D.T2).align D.closed D.pool D.live' D.apart' hown fun q hm hq ↦ ?_
    obtain ⟨b, hb, hin⟩ := D.mem_blk hm
    have hf : ¬ DispFix off σ q := fun hf ↦ D.up.fixOff D.T2 q hf b hb hin
    rcases hq with (hq | hq | hq) | hq | rfl | ⟨l, hl, i, hi, rfl⟩
    · exact hf (.inl (Nat.lt_of_lt_of_le hq (by decide)))
    · exact hf (.inr (.inl (Nat.lt_of_lt_of_le hq (by decide))))
    · exact hf (.inr (.inr (.inr (.inr (.inl hq)))))
    · exact hf (.inr (.inr (.inl hq)))
    · exact hf (.inr (.inr (.inr (.inl (inRange_self (by decide))))))
    · exact D.got.2.1 b (D.blk_live hb).1 l hl i hi hin
  refine ⟨⟨D.topo', fun _ ↦ hpre, hw', D.tls, hcell, hcn, fun _ ↦ D.live',
    ProverX64V3Clmul.Runtime.PoolAt.staticMapped D.pool, ProverX64V3Clmul.Runtime.PoolAt.noPanic D.pool⟩, ?_⟩
  refine ⟨hcg.1, ?_, fun hT ↦ ⟨?_, fun i h0 hi ↦ ?_, fun q hq ↦ ⟨fun hm ↦ ?_, fun hl ↦ ?_⟩⟩⟩
  · have h := hcg.2.1
    unfold LateOff LateMem StartMem at h ⊢
    rw [D.thr.2]
    exact h
  · have h := (hcg.2.2 hT).1
    unfold LateMem StartMem at h ⊢
    rw [D.thr.2]
    exact h
  · rw [D.thr.1]
    exact (hcg.2.2 hT).2.1 i h0 hi
  · rcases D.poolMem_cases hm with h | h
    · exact ((hcg.2.2 hT).2.2 q hq).1 h
    · exact ((hcg.2.2 hT).2.2 q hq).2 (.inl h)
  · exact ((hcg.2.2 hT).2.2 q hq).2 (lateMem_threads D.thr hl)

/-- A line after the dispatch, of a byte or more, that was a live block before it was a line there. -/
theorem line_old (D : DispDone off T σ σ' d d' p wp lines lines' nb) {i : Nat} (hi : i < T)
    (hb : lineBlock (lines' i) ∈ σ.live) : ∃ j < T, lineBlock (lines' i) = lineBlock (lines j) ∧ 0 < (lines j).2 :=
  D.old_line hb (D.lineSrc i hi)

/-- A line the environment names after the dispatch is a scratch's. -/
theorem line_run' (D : DispDone off T σ σ' d d' p wp lines lines' nb) (hb : RunLine off σ' d' b) :
    ∃ i < T, b = lineBlock (lines' i) := by
  have hT := D.T2
  have key : ∀ i < T, LineAt d' (scratchCell (σ'.tls i) off) b → ∃ i < T, b = lineBlock (lines' i) := by
    rintro i hi ⟨l, h1, h2, -, rfl⟩
    rw [D.thr.1] at h1 h2
    obtain ⟨⟨-, g1, g2, -⟩, -⟩ := D.tls i hi
    obtain rfl := line_eq g1 g2 h1 h2
    exact ⟨i, hi, rfl⟩
  rcases hb with hb | hb
  · exact key 0 (by omega) hb
  · obtain ⟨i, hi, hb⟩ := D.onPool'.mp hb
    exact key i hi hb

/-- **The bytes a dispatch writes after a dispatch** were written before it, or are what the runtime could change. -/
theorem writes' (D : DispDone off T σ σ' d d' p wp lines lines' nb) (hq : RunWrites off σ' d' q) :
    RunWrites off σ d q ∨ RtMem σ T lines d q := by
  rcases hq with hq | hq | ⟨b, hb, hq⟩ | ⟨_, -, -, hq | ⟨hn, -⟩⟩ | hq
  · rw [(of_threads (off := off) D.thr).2.2.2.2.2.1] at hq
    exact .inl (.inl hq)
  · rw [D.thr.1] at hq
    exact .inl (.inr (.inl hq))
  · obtain ⟨i, hi, rfl⟩ := D.line_run' hb
    exact .inr (D.lineSrc i hi q hq)
  · exact .inl (.inr (.inr (.inr (.inl ⟨T, D.ok.topo, D.T2, .inl hq⟩))))
  · exact absurd (D.onPool'.mpr trivial) hn
  · refine .inl (.inr (.inr (.inr (.inr (D.onPool.mpr ?_)))))
    have hs : StartMem σ' T σ'.tls q → StartMem σ T σ.tls q := fun h ↦ by
      unfold StartMem at h ⊢
      rw [D.thr.1, D.thr.2] at h
      exact h
    rcases D.onPool'.mp hq with hq | hq | hq | hq
    · exact (D.poolMem_cases hq).imp_right fun h ↦ .inr (.inl h)
    · rw [D.thr.1] at hq
      exact .inr (.inl hq)
    · exact .inr (.inr (.inl (hs hq)))
    · rw [D.thr.1] at hq
      exact .inr (.inr (.inr hq))

/-- **The pool is ready after the dispatch.** -/
theorem up' (D : DispDone off T σ σ' d d' p wp lines lines' nb) : UpAt off σ' d' T p wp lines' := by
  obtain ⟨-, -, -, -, -, eI, -, eS, eF, -⟩ := of_threads (off := off) D.thr
  refine ⟨D.ready', ?_, fun _ i hi _ hx ↦ ?_, fun i h0 hi q hq ↦ ?_, fun hT ↦ ?_,
    fun hT q hq b hb ↦ ?_, fun hT ↦ ⟨word_in0 (by decide) D.env (D.up.env hT).1, fun q hq hw ↦
      (D.writes' hw).elim ((D.up.env hT).2 q hq) (D.reads_off (env_reads D.ok.topo hT hq))⟩⟩
  · rw [eI]
    exact word_in0 (by decide) (fun q hq ↦ D.fix q (.inr (.inr (.inr (.inl hq))))) D.up.inTask
  · obtain ⟨hl, hn⟩ := D.blk_live ((D.same.2 _).mp hx)
    obtain ⟨j, hj, he, -⟩ := D.line_old hi hl
    exact hn j hj he
  · rw [eF]
    rw [eS] at hq
    exact D.up.apart i h0 hi q hq
  · obtain ⟨h1, h2⟩ := D.up.start hT
    rw [D.thr.1]
    refine ⟨fun q hq ↦ h1 q ?_, h2⟩
    unfold StartMem at hq ⊢
    rw [D.thr.2] at hq
    exact hq
  · rw [eF] at hq
    exact D.up.fixOff hT q hq b ((D.same.2 b).mp hb)

theorem ok' (D : DispDone off T σ σ' d d' p wp lines lines' nb) : RunOk off σ' d' T where
  topo := D.topo'
  reads := fun q hq ↦ by
    have hq0 := (D.same.1 q).mp hq
    refine ⟨fun ho ↦ D.reads_off hq0 (D.own q ho), D.mapped q hq0, fun b hb hin ↦ ?_⟩
    refine (D.onPool' (F := fun T p wp ↦ PoolNeeds σ' T p wp d' b)).mpr ((D.same.2 b).mpr ?_)
    by_cases hl : b ∈ σ.live
    · exact (D.onPool (F := fun T p wp ↦ PoolNeeds σ T p wp d b)).mp ((D.ok.reads q hq0).2.2 b hl hin)
    · exact absurd (D.fresh b hb hl q hin) (D.reads_off hq0)
  pool := .inr ⟨p, wp, lines', D.up'⟩

end DispDone

end

section
variable [Kraken.Labels] {off T : Nat} {σ σ' : RtState} {m m' : MachineData} {p wp : BitVec 64}
  {lines lines' : Nat → BitVec 64 × Nat} {nb bl : List Region} {tb : BitVec 64}

public section

/-- What the runtime could change at the dispatch is a source of new memory. -/
theorem DispDone.src (D : DispDone off T σ σ' m.dmem m'.dmem p wp lines lines' nb) {q : BitVec 64}
    (hq : RtMem σ T lines m.dmem q) : (runEnv tb off).Src σ m bl q := by
  rcases hq with h | h | ⟨i, hi, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr ⟨_, D.line_run hi (D.line_live hi h).1, h⟩))

/-- **A dispatch on a ready pool keeps the environment**, the caller's blocks `bl` (none of the pool's) kept, the blocks
`nb` added. -/
theorem runEnv_dispatch (D : DispDone off T σ σ' m.dmem m'.dmem p wp lines lines' nb) (htb : σ.tls 0 = tb)
    (hbl : ∀ b ∈ bl, b ∈ σ.live)
    (hoff : ∀ b ∈ bl, ¬ RunNeeds off σ m.dmem b) : (runEnv tb off).Next T σ σ' m m' bl (bl ++ nb) := by
  classical
  have hT := D.T2
  -- A line there was, and a line there is that was live.
  have isLine : ∀ {b}, b ∈ σ.live → ((runEnv tb off).line σ m b ↔ ∃ i < T, b = lineBlock (lines i)) := fun {b} hb ↦ by
    constructor
    · intro h
      have key : ∀ i < T, LineAt m.dmem (scratchCell (σ.tls i) off) b → ∃ i < T, b = lineBlock (lines i) := by
        rintro i hi ⟨l, h1, h2, -, rfl⟩
        obtain ⟨⟨-, g1, g2, -⟩, -⟩ := D.tls0 i hi
        obtain rfl := line_eq g1 g2 h1 h2
        exact ⟨i, hi, rfl⟩
      rcases h with h | h
      · exact key 0 (by omega) h
      · obtain ⟨i, hi, h⟩ := D.onPool.mp h
        exact key i hi h
    · rintro ⟨i, hi, rfl⟩
      have hpos := (D.apart.2.2 _ hb).2.2.2.2.1
      refine D.line_run hi (Nat.pos_of_ne_zero fun h0 ↦ ?_)
      unfold lineBlock at hpos
      rw [h0, Nat.mul_zero] at hpos
      exact Nat.lt_irrefl _ hpos
  have line' : ∀ {b}, (runEnv tb off).line σ' m' b → (runEnv tb off).line σ m b ∨
      ((b ∉ σ.live ∨ b ∈ bl) ∧ ∀ q, InRange b.1 b.2 q → (runEnv tb off).Src σ m bl q) := fun {b} hb ↦ by
    obtain ⟨i, hi, rfl⟩ := D.line_run' hb
    by_cases hl : lineBlock (lines' i) ∈ σ.live
    · obtain ⟨j, hj, he, -⟩ := D.line_old hi hl
      exact .inl ((isLine hl).mpr ⟨j, hj, he⟩)
    · exact .inr ⟨.inl hl, fun q hin ↦ D.src (D.lineSrc i hi q hin)⟩
  have lineSrc : ∀ {b}, (runEnv tb off).line σ' m' b → (runEnv tb off).line σ m b ∨
      ∀ q, InRange b.1 b.2 q → (runEnv tb off).Src σ m bl q := fun hb ↦ (line' hb).imp_right And.right
  have hlive : LiveSwap σ σ' (bl ++ σ.live.filter fun b ↦ decide ((runEnv tb off).line σ m b))
      ((bl ++ nb) ++ σ'.live.filter fun b ↦ decide (b ∉ bl ++ nb ∧ (b ∉ σ.live ∨ (runEnv tb off).line σ m b))) := by
    intro b
    rw [List.mem_append, List.mem_append, List.mem_filter, List.mem_filter, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · intro hl
      by_cases hb : b ∈ bl ++ nb
      · exact .inr (.inl hb)
      · by_cases h0 : b ∈ σ.live
        · by_cases hL : (runEnv tb off).line σ m b
          · exact .inr (.inr ⟨hl, hb, .inr hL⟩)
          · exact .inl ⟨h0, fun hx ↦ hx.elim (fun hx ↦ hb (List.mem_append_left _ hx)) fun hx ↦ hL hx.2⟩
        · exact .inr (.inr ⟨hl, hb, .inl h0⟩)
    · rintro (⟨h0, hn⟩ | hb | ⟨hl, -⟩)
      · rw [not_or] at hn
        exact D.live b h0 fun i hi he ↦ hn.2 ⟨h0, (isLine h0).mpr ⟨i, hi, he⟩⟩
      · rcases List.mem_append.mp hb with hb | hb
        · exact D.live b (hbl b hb) fun i hi he ↦ hoff b hb (.inl ((isLine (hbl b hb)).mpr ⟨i, hi, he⟩))
        · exact (D.nbLive b hb).1
      · exact hl
  -- A block that the caller has is none of the pool's.
  have offPool : ∀ b ∈ bl ++ nb, ¬ PoolNeeds σ T p wp m.dmem b := fun b hb hx ↦ by
    obtain ⟨hl, hn⟩ := D.blk_live hx
    rcases List.mem_append.mp hb with hb | hb
    · exact hoff b hb (.inr (D.onPool.mpr hx))
    · obtain ⟨i, hi, he⟩ := D.nbNew b hb hl
      exact hn i hi he
  refine
    { ok := ⟨(congrFun D.thr.1 0).trans htb, D.ok'⟩
      tls0 := congrFun D.thr.1 0
      stays := fun _ ↦ ⟨D.thr, fun hu ↦ no_pool hu D.pool⟩
      reads := fun q hq ↦ .inl ((D.same.1 q).mp hq)
      writes := fun q hq ↦ (D.writes' hq).imp_right D.src
      needs := fun b hb ↦ ?_
      line := fun b hb ↦ line' hb
      own := fun q hq ↦ D.src (D.own q hq)
      late := fun q hq ↦ .inl (D.onPool.mpr (by
        have h := D.onPool'.mp hq
        rwa [(of_threads (off := off) D.thr).2.2.2.2.2.2.2.1] at h))
      live := ⟨_, _, fun b hb ↦ of_decide_eq_true (List.mem_filter.mp hb).2, hlive, fun b hb hl ↦ ?_, fun b hb ↦ ?_⟩
      off := fun b hb ↦ ⟨fun hn ↦ ?_, fun q hq hin ↦ ?_⟩ }
  · rcases hb with hb | hb
    · exact (lineSrc hb).imp_left .inl
    · exact .inl (.inr (D.onPool.mpr ((D.same.2 b).mp (D.onPool'.mp hb))))
  · rw [List.mem_append, List.mem_filter, decide_eq_true_eq]
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · exact .inl hb
      · exact .inr ⟨hl, (isLine hl).mpr (D.nbNew b hb hl)⟩
    · exact .inr ⟨hl, (of_decide_eq_true (List.mem_filter.mp hb).2).2.resolve_left fun h ↦ h hl⟩
  · obtain ⟨hl', hx⟩ := List.mem_filter.mp hb
    obtain ⟨hn, hx⟩ := of_decide_eq_true hx
    refine ⟨hn, (D.apart'.2.2 b hl').2.2.2.2.1, fun q hin ↦ ?_⟩
    by_cases hl : b ∈ σ.live
    · obtain ⟨i, hi, rfl⟩ := (isLine hl).mp (hx.resolve_left fun h ↦ h hl)
      exact D.src (.inr (.inr ⟨i, hi, hin⟩))
    · exact D.src (D.fresh b hl' hl q hin)
  · rcases hn with hn | hn
    · obtain ⟨i, hi, he⟩ := D.line_run' hn
      rcases List.mem_append.mp hb with hb | hb
      · have hl := hbl b hb
        obtain ⟨j, hj, hj', -⟩ := D.line_old hi (he ▸ hl)
        exact hoff b hb (.inl ((isLine hl).mpr ⟨j, hj, he.trans hj'⟩))
      · exact (D.nbLive b hb).2 i hi he
    · exact offPool b hb ((D.same.2 b).mp (D.onPool'.mp hn))
  · have hq0 := (D.same.1 q).mp hq
    by_cases hl : b ∈ σ.live
    · exact offPool b hb (D.onPool.mp ((D.ok.reads q hq0).2.2 b hl hin))
    · rcases List.mem_append.mp hb with hb | hb
      · exact hl (hbl b hb)
      · exact D.reads_off hq0 (D.fresh b (D.nbLive b hb).1 hl q hin)

end

end

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.runEnv_dispatch

end ProverX64V3Clmul.Execute.ExecOnce
