module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnvInst
public import ProverAsm.Runtime.Mono

/-!
# The pool's setup takes `runEnv` from cold to ready (x86-64)

`runEnv_setup`: from `PoolInitSpec` as the statement has it, a call of `POOL`'s setup with two threads or more from a
cold state (`Cold`) returns with the pool ready (`DispatchEnv.Next` of `runEnv`, the caller's blocks kept), or stops.
The new blocks are the setup's (`NewFromRt`): the `Pool`, the workers' array, the records, and what else it left live.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Commit.X64

public section

/-- What the environment's fixed and std's bytes are depends on the dispatcher's block alone. -/
theorem of_tls0 [Kraken.Labels] {off : Nat} {σ σ' : RtState} (h : σ'.tls 0 = σ.tls 0) :
    DispFix off σ' = DispFix off σ ∧ StdBytes σ' = StdBytes σ ∧ itOf σ' = itOf σ ∧ cellOf σ' = cellOf σ := by
  refine ⟨funext fun q ↦ ?_, funext fun q ↦ ?_, ?_, ?_⟩
  · unfold DispFix itOf cellOf
    rw [h]
  · unfold StdBytes
    rw [h]
  · unfold itOf
    rw [h]
  · unfold cellOf
    rw [h]

/-- **A call of `POOL`'s setup from a cold state that returned**, from `m` (the runtime at `σ`) to `m'` (at `σ'`), the
pool at
`p`, its workers' array at `wp`, the dispatcher's scratch holding `line`: the state before it (`ok` to `stat`) and
`PoolInitSpec`'s post (`post` to `fresh`). -/
structure SetupDone [Kraken.Labels] (rt : Runtime) (off S T : Nat) (σ σ' : RtState) (m m' : MachineData)
    (p wp : BitVec 64) (line : BitVec 64 × Nat) : Prop where
  ok : RunOk off σ m.dmem T
  cold : Cold off σ m.dmem T
  lay : ColdLayout off σ
  tls : TlsScratch σ 1 σ.tls off (fun _ ↦ line) m.dmem
  T2 : 2 ≤ T
  apart : LiveApart σ m.dmem
  got : GotSlots σ m.dmem
  stk : ∀ q, RunReads off σ m.dmem q → ¬ scratch m S q
  liveStk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratch m S q
  stat : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q →
    ¬ (InRange (addrOf poolLabel) 16 q ∨ (2 ≤ T ∧ InStatics (spawnStatics (σ.tls 0)) q))
  post : RtPost rt S { σ with tls := σ'.tls, thr := σ'.thr } σ'
    (fun p ↦ InRange (addrOf poolLabel) 16 p ∨ (2 ≤ T ∧ InStatics (spawnStatics (σ.tls 0)) p)) m m'
  tls0 : σ'.tls 0 = σ.tls 0
  std : StdUsable (σ.tls 0) m'.dmem
  noGift : NoGift σ σ' m
  keeps : KeepsLive σ σ'
  pool : PoolAt p wp T m'.dmem
  align : p.toNat % 128 = 0
  closed : ∃ v, entryClosed ≤ v ∧ WordAt m'.dmem (p + BitVec.ofNat 64 poolEntry) 8 v
  mem : ∀ q, PoolMem p wp T m'.dmem q ∨ (∃ i, 0 < i ∧ i < T ∧ InRange (σ'.thr i) threadBytes q) →
    (σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q ∧ ¬ scratchRet m S q
  live : PoolLive σ' p wp T m'.dmem
  workers : WorkersFresh S σ σ' p wp T σ'.tls off m m'
  start : StartApart σ' T σ'.tls
  made : ∀ i, 0 < i → i < T → σ'.tls i ≠ 0
  fresh : NewFromRt σ σ' m

/-- A byte the runtime owned or that was not data memory. -/
def Fresh (σ : RtState) (d : DataMem) (q : BitVec 64) : Prop := σ.own q ∨ (d.get? q).isNone

namespace SetupDone

variable [Kraken.Labels] {off S T : Nat} {rt : Runtime} {σ σ' : RtState} {m m' : MachineData} {p wp : BitVec 64}
  {line : BitVec 64 × Nat} {bl : List Region} {q : BitVec 64} {b : Region}

/-- A byte read before the setup is not fresh. -/
theorem old_reads (I : SetupDone rt off S T σ σ' m m' p wp line) (hq : RunReads off σ m.dmem q) :
    ¬ Fresh σ m.dmem q := fun hf ↦
  hf.elim (I.ok.reads _ hq).1 (not_none_of_some (I.ok.reads _ hq).2.1)

/-- Nor is a byte of a live block. -/
theorem old_live (I : SetupDone rt off S T σ σ' m m' p wp line) (hb : b ∈ σ.live) (hq : InRange b.1 b.2 q) :
    ¬ Fresh σ m.dmem q := fun hf ↦ by
  have ho := I.apart.1 b hb _ hq
  have hm := (I.apart.2.2 b hb).1 _ hq
  rw [eq_add_off] at ho hm
  exact hf.elim ho (not_none_of_some hm)

/-- The setup keeps the dispatcher's fixed bytes but `POOL`'s. -/
theorem same (I : SetupDone rt off S T σ σ' m m' p wp line) (hq : DispFix off σ q)
    (hp : ¬ InRange (addrOf poolLabel) 16 q) : m'.dmem.get? q = m.dmem.get? q := by
  have hr : RunReads off σ m.dmem q := .inl hq
  refine I.post.2.2.2.1 q fun hx ↦ ?_
  rcases hx with hx | hx | (hx | ⟨-, hx⟩) | hx
  · exact I.old_reads hr (.inl hx)
  · exact I.stk q hr hx
  · exact hp hx
  · exact I.lay.statOff q hx hq
  · exact I.old_reads hr (.inr hx)

theorem topo' (I : SetupDone rt off S T σ σ' m m' p wp line) : TopologyAt T m'.dmem :=
  ProverX64V3Clmul.Runtime.TopologyAt.of_agree I.ok.topo fun i hi ↦ by
    have hq : InRange (addrOf topologyLabel) 24 (addrOf topologyLabel + BitVec.ofNat 64 i) :=
      inR (Nat.lt_of_lt_of_le hi (by decide))
    exact I.same (.inl hq) fun hp ↦ (I.lay.poolOff _ hp).1 hq

/-- What `m'` has of its pool is about the setup's. -/
theorem onPool (I : SetupDone rt off S T σ σ' m m' p wp line) {F : Nat → BitVec 64 → BitVec 64 → Prop} :
    OnPool m'.dmem F ↔ F T p wp := by
  constructor
  · rintro ⟨T1, ht, -, p1, wp1, hp1, hf⟩
    obtain rfl := topo_eq ht I.topo'
    obtain ⟨rfl, rfl⟩ := pool_eq hp1 I.pool
    exact hf
  · exact fun hf ↦ ⟨T, I.topo', I.T2, p, wp, I.pool, hf⟩

/-- **A block of the pool is new**: one of its bytes was the runtime's or unmapped. -/
theorem blk_new (I : SetupDone rt off S T σ σ' m m' p wp line) (hb : PoolNeeds σ' T p wp m'.dmem b) :
    b ∈ σ'.live ∧ b ∉ σ.live := by
  have hT := I.T2
  have fr : ∀ {q}, PoolMem p wp T m'.dmem q → Fresh σ m.dmem q := fun hq ↦ (I.mem _ (.inl hq)).1
  rcases hb with rfl | rfl | ⟨i, hi, ho, rfl⟩ | ⟨i, h0, hi, rfl⟩
  · have hk : InRange p poolBytes p := inRange_self (by decide)
    exact ⟨I.live.1, fun hb ↦ I.old_live hb hk (fr ⟨hT, .inl hk⟩)⟩
  · have hk : InRange wp (workerBytes * T) wp := inRange_self (Nat.mul_pos (by decide) (by omega))
    exact ⟨I.live.2.1, fun hb ↦ I.old_live hb hk (fr ⟨hT, .inr (.inl hk)⟩)⟩
  · have hk : InRange (parkerOf m'.dmem wp i) 4 (parkerOf m'.dmem wp i) := inRange_self (by decide)
    exact ⟨(I.live.2.2.1 i hi ho).1, fun hb ↦ I.old_live hb (inRange_parker hk) (fr ⟨hT, .inr (.inr ⟨i, hi, ho, hk⟩)⟩)⟩
  · have hk : InRange (σ'.thr i) threadBytes (σ'.thr i) := inRange_self (by decide)
    exact ⟨(I.live.2.2.2 i h0 hi).1, fun hb ↦ I.old_live hb hk (I.mem _ (.inr ⟨i, h0, hi, hk⟩)).1⟩

theorem blk_fresh (I : SetupDone rt off S T σ σ' m m' p wp line) (hb : PoolNeeds σ' T p wp m'.dmem b)
    (hq : InRange b.1 b.2 q) : Fresh σ m.dmem q :=
  I.fresh b (I.blk_new hb).1 (I.blk_new hb).2 q hq

/-- **What `RunOk` asks of a byte read after the setup**: none of the runtime's, data memory, in no live block but the
pool's. -/
def Fine (σ' : RtState) (T : Nat) (p wp : BitVec 64) (d' : DataMem) (q : BitVec 64) : Prop :=
  ¬ σ'.own q ∧ (d'.get? q).isSome ∧ ∀ b ∈ σ'.live, InRange b.1 b.2 q → PoolNeeds σ' T p wp d' b

theorem fine_old (I : SetupDone rt off S T σ σ' m m' p wp line) (hq : RunReads off σ m.dmem q) :
    Fine σ' T p wp m'.dmem q := by
  refine ⟨fun ho ↦ I.old_reads hq (I.noGift q ho), I.post.1.2 q (I.ok.reads q hq).2.1, fun b hb hin ↦ ?_⟩
  by_cases hl : b ∈ σ.live
  · obtain ⟨_, -, -, _, _, hp, -⟩ := (I.ok.reads q hq).2.2 b hl hin
    exact absurd hp (no_pool I.cold.uninit)
  · exact absurd (I.fresh b hb hl q hin) (I.old_reads hq)

theorem fine_blk (I : SetupDone rt off S T σ σ' m m' p wp line) (hb0 : PoolNeeds σ' T p wp m'.dmem b)
    (hin : InRange b.1 b.2 q) : Fine σ' T p wp m'.dmem q := by
  have hla' : LiveApart σ' m'.dmem := I.post.2.2.1
  have hl0 := (I.blk_new hb0).1
  have ho := hla'.1 b hl0 _ hin
  have hm := (hla'.2.2 b hl0).1 _ hin
  rw [eq_add_off] at ho hm
  refine ⟨ho, hm, fun b' hb hin' ↦ ?_⟩
  by_cases he : b' = b
  · exact he ▸ hb0
  · exact (live_not_both hla' hb hl0 he hin' hin).elim

/-- A started worker's thread-local storage: fresh, and in no live block. -/
theorem thr_tls (I : SetupDone rt off S T σ σ' m m' p wp line) {i : Nat} (h0 : 0 < i) (hi : i < T)
    (hq : InRange (scratchCell (σ'.tls i) off) scratchCellBytes q ∨ ThreadWord σ'.tls i q) :
    Fresh σ m.dmem q ∧ ¬ σ'.own q ∧ (m'.dmem.get? q).isSome ∧ ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q := by
  obtain ⟨w1, w2, w3, w4⟩ := I.workers i h0 hi
  rcases hq with hq | hq
  · have hm := w1.2.2.2.2.2.2.2.2.1 _ hq
    rw [eq_add_off] at hm
    exact ⟨(w2 q hq).1, (w2 q hq).2.1, hm, w4 q (.inl hq)⟩
  · exact ⟨(w3 q hq).1, (w3 q hq).2.2.1, (w3 q hq).2.1, w4 q (.inr hq)⟩

/-- The dispatcher's thread-local storage was read before the setup. -/
theorem tls0_reads (I : SetupDone rt off S T σ σ' m m' p wp line)
    (hq : InRange (scratchCell (σ'.tls 0) off) scratchCellBytes q ∨ ThreadWord σ'.tls 0 q) :
    RunReads off σ m.dmem q := by
  rcases hq with hq | hq | ⟨h0, -⟩
  · rw [I.tls0] at hq
    exact .inl (.inr (.inr (.inr (.inr (.inr hq)))))
  · rw [I.tls0] at hq
    exact .inl (.inr (.inr (.inr (.inr (.inl hq)))))
  · exact absurd h0 (Nat.lt_irrefl _)

theorem std_reads (I : SetupDone rt off S T σ σ' m m' p wp line) (hq : StdBytes σ' q) : RunReads off σ m.dmem q :=
  .inr (.inl ⟨T, I.ok.topo, I.T2, by rw [← (of_tls0 (off := off) I.tls0).2.1]; exact hq⟩)

/-- What a worker's start writes: std's statics, its record, its thread-local words. -/
theorem start_cases (h : StartMem σ' T σ'.tls q) : InStatics (spawnStatics (σ'.tls 0)) q ∨
    ∃ i, 0 < i ∧ i < T ∧ (InRange (σ'.thr i) threadBytes q ∨ ThreadWord σ'.tls i q) := by
  rcases h with ⟨i, h0, hi, hq | hq⟩ | ⟨l, hl, hq⟩
  · exact .inr ⟨i, h0, hi, .inl hq⟩
  · exact .inr ⟨i, h0, hi, .inr (.inr ⟨h0, hq⟩)⟩
  · exact .inl ⟨_, List.mem_append_right _ (List.mem_map_of_mem (f := fun l ↦ (addrOf l.1, l.2)) hl), hq⟩

theorem reads_tls (I : SetupDone rt off S T σ σ' m m' p wp line) {i : Nat} (hi : i < T)
    (hq : InRange (scratchCell (σ'.tls i) off) scratchCellBytes q ∨ ThreadWord σ'.tls i q) :
    (RunReads off σ m.dmem q ∨ Fresh σ m.dmem q) ∧ Fine σ' T p wp m'.dmem q := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact ⟨.inl (I.tls0_reads hq), I.fine_old (I.tls0_reads hq)⟩
  · obtain ⟨h1, h2, h3, h4⟩ := I.thr_tls h0 hi hq
    exact ⟨.inr h1, h2, h3, fun b hb hin ↦ absurd hin (h4 b hb)⟩

/-- **The bytes read after the setup** were read before it or fresh, and are as `RunOk` wants them. -/
theorem reads' (I : SetupDone rt off S T σ σ' m m' p wp line) (hq : RunReads off σ' m'.dmem q) :
    (RunReads off σ m.dmem q ∨ Fresh σ m.dmem q) ∧ Fine σ' T p wp m'.dmem q := by
  have old : ∀ {q}, RunReads off σ m.dmem q → (RunReads off σ m.dmem q ∨ Fresh σ m.dmem q) ∧
      Fine σ' T p wp m'.dmem q := fun hq ↦ ⟨.inl hq, I.fine_old hq⟩
  have blk : ∀ {b q}, PoolNeeds σ' T p wp m'.dmem b → InRange b.1 b.2 q →
      (RunReads off σ m.dmem q ∨ Fresh σ m.dmem q) ∧ Fine σ' T p wp m'.dmem q := fun hb hq ↦
    ⟨.inr (I.blk_fresh hb hq), I.fine_blk hb hq⟩
  rcases hq with hq | ⟨_, -, -, hq⟩ | hq
  · exact old (.inl (by rw [← (of_tls0 (off := off) I.tls0).1]; exact hq))
  · exact old (I.std_reads hq)
  · rcases I.onPool.mp hq with ⟨-, hq | hq | ⟨i, hi, ho, hq⟩⟩ | ⟨i, hi, hq⟩ | ⟨i, hi, ⟨-, h0, ho, hq⟩ | hq⟩ |
      ⟨-, hq⟩
    · exact blk (.inl rfl) hq
    · exact blk (.inr (.inl rfl)) hq
    · exact blk (.inr (.inr (.inl ⟨i, hi, ho, rfl⟩))) (inRange_parker hq)
    · exact I.reads_tls hi hq
    · exact blk (.inr (.inr (.inl ⟨i, hi, ho, rfl⟩))) hq
    · exact I.reads_tls hi (.inr (.inl hq))
    · rcases start_cases hq with hq | ⟨i, h0, hi, hq | hq⟩
      · exact old (I.std_reads (.inl hq))
      · exact blk (.inr (.inr (.inr ⟨i, h0, hi, rfl⟩))) hq
      · exact I.reads_tls hi (.inr hq)

/-- The scratches' lines after the setup are the dispatcher's before it: a new worker's scratch holds none. -/
theorem line' (I : SetupDone rt off S T σ σ' m m' p wp line) (hb : RunLine off σ' m'.dmem b) :
    RunLine off σ m.dmem b := by
  have h0 : LineAt m'.dmem (scratchCell (σ'.tls 0) off) b → RunLine off σ m.dmem b := fun hb ↦ by
    rw [I.tls0] at hb
    exact .inl ((lineAt_congr fun q hq ↦ I.same (.inr (.inr (.inr (.inr (.inr hq)))))
      fun hp ↦ (I.lay.poolOff q hp).2.2.2.2 hq).mp hb)
  rcases hb with hb | hb
  · exact h0 hb
  · obtain ⟨i, hi, hb⟩ := I.onPool.mp hb
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact h0 hb
    · obtain ⟨l, g1, g2, hpos, -⟩ := hb
      obtain ⟨⟨-, e1, e2, -⟩, -⟩ := I.workers i hi0 hi
      obtain rfl := line_eq e1 e2 g1 g2
      exact absurd hpos (Nat.lt_irrefl _)

theorem fix_reads (I : SetupDone rt off S T σ σ' m m' p wp line) (hq : DispFix off σ q) :
    (m.dmem.get? q).isSome ∧ ¬ σ.own q :=
  ⟨(I.ok.reads q (.inl hq)).2.1, (I.ok.reads q (.inl hq)).1⟩

/-- `PoolPre` after the setup. -/
theorem pre' (I : SetupDone rt off S T σ σ' m m' p wp line) : PoolPre p wp T (itOf σ') (cellOf σ') σ' m'.dmem := by
  obtain ⟨-, -, eI, eC⟩ := of_tls0 (off := off) I.tls0
  rw [eI, eC]
  refine poolPre_of_live I.align I.closed I.pool I.live I.post.2.2.1
    (fun q hq ↦ (I.mem q (.inl hq)).2.1) fun q hm hq ↦ ?_
  suffices h : (m.dmem.get? q).isSome ∧ ¬ σ.own q from
    (I.mem q (.inl hm)).1.elim h.2 (not_none_of_some h.1)
  rcases hq with (hq | hq | hq) | hq | rfl | ⟨l, hl, i, hi, rfl⟩
  · exact I.fix_reads (.inl (Nat.lt_of_lt_of_le hq (by decide)))
  · exact I.fix_reads (.inr (.inl (Nat.lt_of_lt_of_le hq (by decide))))
  · exact I.fix_reads (.inr (.inr (.inr (.inr (.inl hq)))))
  · exact I.fix_reads (.inr (.inr (.inl hq)))
  · exact I.fix_reads (.inr (.inr (.inr (.inl (inRange_self (by decide))))))
  · exact ⟨(I.got.1 l hl).1.1 i hi, (I.got.1 l hl).2.2 i hi⟩

/-- The scratches' lines after the setup: the dispatcher's, and none. -/
def lines (line : BitVec 64 × Nat) (i : Nat) : BitVec 64 × Nat := if i = 0 then line else scratchEmpty

theorem tbs_eq (I : SetupDone rt off S T σ σ' m m' p wp line) :
    (fun i ↦ if i = 0 then σ.tls 0 else σ'.tls i) = σ'.tls := funext fun i ↦ by
  by_cases hi : i = 0
  · subst hi
    exact (ite_eq_left rfl).trans I.tls0.symm
  · exact ite_eq_right hi

/-- The dispatcher's scratch, cell and line, at the setup's call. -/
theorem scr_ok (I : SetupDone rt off S T σ σ' m m' p wp line) (hq : InScratch (scratchCell (σ.tls 0) off) line q) :
    (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratch m S q ∧
      ¬ (InRange (addrOf poolLabel) 16 q ∨ (2 ≤ T ∧ InStatics (spawnStatics (σ.tls 0)) q)) := by
  rcases hq with hq | hq
  · have hd : DispFix off σ q := .inr (.inr (.inr (.inr (.inr hq))))
    exact ⟨(I.fix_reads hd).1, (I.fix_reads hd).2, I.stk q (.inl hd),
      fun hx ↦ hx.elim (fun hx ↦ (I.lay.poolOff q hx).2.2.2.2 hq) fun hx ↦ I.lay.statOff q hx.2 hd⟩
  · have hpos : 0 < line.2 := Nat.pos_of_ne_zero fun h0 ↦ by
      unfold InRange lineBlock at hq
      rw [h0, Nat.mul_zero] at hq
      exact Nat.not_lt_zero _ hq
    have hl : lineBlock line ∈ σ.live := (I.tls 0 (by decide)).2.1 hpos
    have hf := I.old_live hl hq
    refine ⟨?_, fun ho ↦ hf (.inl ho), I.liveStk _ hl q hq, I.stat _ hl q hq⟩
    cases e : m.dmem.get? q with
    | none => exact absurd (.inr (by rw [e]; rfl)) hf
    | some _ => rfl

theorem tls' (I : SetupDone rt off S T σ σ' m m' p wp line) : TlsScratch σ' T σ'.tls off (lines line) m'.dmem := by
  obtain ⟨hsc, hll, -, hsl, -⟩ := I.tls 0 (by decide)
  have := tlsScratch_of_poolInit (tbs := σ'.tls) (tb := σ.tls 0) (line0 := line) I.post
    (fun i _ ↦ (congrFun I.tbs_eq i).symm) I.keeps I.workers hsc hll (fun q hq ↦ (hsl q hq).2) (fun q hq ↦ I.scr_ok hq)
    (fun q hq ↦ ?_) fun q hq b hb hin ↦ ?_
  · rw [I.tbs_eq] at this
    exact this
  · have hd : DispFix off σ q := .inr (.inr (.inr (.inr (.inl hq))))
    exact ⟨(I.fix_reads hd).1, (I.fix_reads hd).2,
      fun hx ↦ hx.elim (fun hx ↦ (I.lay.poolOff q hx).2.2.2.1 hq) fun hx ↦ I.lay.statOff q hx.2 hd, I.lay.cellOff q hq⟩
  · have hd : RunReads off σ m.dmem q := .inl
      (hq.elim (fun hq ↦ .inr (.inr (.inr (.inr (.inr hq))))) fun hq ↦ .inr (.inr (.inr (.inr (.inl hq)))))
    exact I.old_reads hd (I.blk_fresh ((I.fine_old hd).2.2 b hb hin) hin)

theorem cells' (I : SetupDone rt off S T σ σ' m m' p wp line) : CellsGot T σ'.tls off := by
  have := cellsGot_of_poolInit (tb := σ.tls 0) I.lay.scGot I.lay.cellGot I.got I.workers
  rw [I.tbs_eq] at this
  exact this

/-- **What the pool's threads may write after the setup** is a byte of std's statics, or fresh: a record's, or a started
worker's thread-local word. -/
theorem late_cases (I : SetupDone rt off S T σ σ' m m' p wp line) (hq : LateMem σ' T σ'.tls q) :
    InStatics (spawnStatics (σ.tls 0)) q ∨ ∃ i, 0 < i ∧ i < T ∧ (InRange (σ'.thr i) threadBytes q ∨
      ThreadWord σ'.tls i q) := by
  rcases hq with hq | ⟨i, h0, hi, hq⟩
  · rw [← I.tls0]
    exact start_cases hq
  · exact .inr ⟨i, h0, hi, .inr (.inl hq)⟩

/-- Such a byte is none of the dispatcher's fixed bytes. -/
theorem late_fix (I : SetupDone rt off S T σ σ' m m' p wp line) (hq : LateMem σ' T σ'.tls q) : ¬ DispFix off σ q :=
  fun hf ↦ by
    rcases I.late_cases hq with hs | ⟨i, h0, hi, hr | hr⟩
    · exact I.lay.statOff q hs hf
    · exact I.old_reads (.inl hf) (I.mem q (.inr ⟨i, h0, hi, hr⟩)).1
    · exact I.old_reads (.inl hf) (I.thr_tls h0 hi (.inr hr)).1

/-- Such a byte is in neither the `Pool` nor the workers' array. -/
theorem late_blk (I : SetupDone rt off S T σ σ' m m' p wp line) (hq : LateMem σ' T σ'.tls q) :
    ¬ InRange p poolBytes q ∧ ¬ InRange wp (workerBytes * T) q := by
  have hla' : LiveApart σ' m'.dmem := I.post.2.2.1
  suffices h : ∀ b, (b = (p, poolBytes) ∨ b = (wp, workerBytes * T)) → ¬ InRange b.1 b.2 q from
    ⟨h _ (.inl rfl), h _ (.inr rfl)⟩
  intro b hb hin
  have hn : PoolNeeds σ' T p wp m'.dmem b := hb.imp_right .inl
  have hm : PoolMem p wp T m'.dmem q := by
    rcases hb with rfl | rfl
    · exact ⟨I.T2, .inl hin⟩
    · exact ⟨I.T2, .inr (.inl hin)⟩
  rcases I.late_cases hq with hs | ⟨i, h0, hi, hr | hr⟩
  · refine I.old_reads (I.std_reads (.inl ?_)) (I.mem q (.inl hm)).1
    rw [I.tls0]
    exact hs
  · obtain ⟨hl, hne, -⟩ := I.live.2.2.2 i h0 hi
    refine live_not_both hla' hl (I.blk_new hn).1 (fun e ↦ ?_) hr hin
    rcases hb with rfl | rfl
    · exact absurd (congrArg Prod.snd e : threadBytes = poolBytes) (show threadBytes ≠ poolBytes by decide)
    · exact hne e
  · exact ((I.thr_tls h0 hi (.inr hr)).2.2.2) b (I.blk_new hn).1 hin

/-- `PoolReady` after the setup. -/
theorem ready' (I : SetupDone rt off S T σ σ' m m' p wp line) :
    PoolReady σ' T p wp (cellOf σ') (scOf σ' off (lines line)) m'.dmem := by
  obtain ⟨-, -, -, eC⟩ := of_tls0 (off := off) I.tls0
  have hw : WordAt m'.dmem (cellOf σ') 8 0 := by
    rw [eC]
    exact I.cold.cell.of_agree fun i hi ↦ by
      have hq : InRange (cellOf σ) 8 (cellOf σ + BitVec.ofNat 64 i) := inR hi
      exact I.same (.inr (.inr (.inr (.inr (.inl hq))))) fun hp ↦ (I.lay.poolOff _ hp).2.2.2.1 hq
  have hn : NoWrap (cellOf σ') 8 := by
    rw [eC]
    exact I.lay.cellNw
  refine ⟨⟨I.topo', fun _ ↦ I.pre', hw, I.tls', rfl, hn, fun _ ↦ I.live,
    ProverX64V3Clmul.Runtime.PoolAt.staticMapped I.pool, ProverX64V3Clmul.Runtime.PoolAt.noPanic I.pool⟩, I.cells',
    fun _ q hq ↦ ?_, fun _ ↦ ⟨fun hq ↦ ?_, I.made, fun q hq ↦ ⟨fun hm ↦ ?_, fun hl ↦ ?_⟩⟩⟩
  · have hf := I.late_fix hq
    refine ⟨(I.late_blk hq).1, (I.late_blk hq).2, fun hs ↦ hf ?_, fun hs ↦ hf (.inr (.inr (.inl hs)))⟩
    rcases hs with hs | hs | hs
    · exact .inl (Nat.lt_of_lt_of_le hs (by decide))
    · exact .inr (.inl (Nat.lt_of_lt_of_le hs (by decide)))
    · rw [eC] at hs
      exact .inr (.inr (.inr (.inr (.inl hs))))
  · refine I.late_fix hq (.inr (.inr (.inr (.inl ?_))))
    show InRange (itOf σ) 1 (σ'.tls 0 + addrOf inTaskDtpoffLabel)
    rw [I.tls0]
    exact inRange_self (by decide)
  · exact I.old_reads (I.std_reads (.inr (.inl (threadRo_ro hq)))) (I.mem q (.inl hm)).1
  · have hro := I.std_reads (.inr (.inl (threadRo_ro hq)))
    rcases I.late_cases hl with hs | ⟨i, h0, hi, hr | hr⟩
    · exact (I.lay.roOff q (threadRo_ro hq)).1 hs
    · exact I.old_reads hro (I.mem q (.inr ⟨i, h0, hi, hr⟩)).1
    · exact I.old_reads hro (I.thr_tls h0 hi (.inr hr)).1

/-- **No dispatch after the setup writes std's environment lock**: it is off the other statics and the dispatcher's
fixed bytes (`ColdLayout`), and the rest that a dispatch writes was fresh before the setup. -/
theorem env_off (I : SetupDone rt off S T σ σ' m m' p wp line) (hq : InRange (addrOf envLockLabel) 12 q) :
    ¬ RunWrites off σ' m'.dmem q := by
  have hr : RunReads off σ m.dmem q := env_reads I.ok.topo I.T2 hq
  have hd : ¬ DispFix off σ q := I.lay.statOff q (env_stat hq)
  have old0 : ¬ InRange (scratchCell (σ'.tls 0) off) scratchCellBytes q := fun hq ↦ by
    rw [I.tls0] at hq
    exact hd (.inr (.inr (.inr (.inr (.inr hq)))))
  have fr : ¬ Fresh σ m.dmem q := I.old_reads hr
  rintro (hx | hx | ⟨b, hb, hin⟩ | ⟨_, -, -, hx | ⟨hn, -⟩⟩ | hx)
  · rw [(of_tls0 (off := off) I.tls0).2.2.1] at hx
    exact hd (.inr (.inr (.inr (.inl hx))))
  · exact old0 hx
  · obtain ⟨_, -, -, _, _, hp, -⟩ := (I.ok.reads q hr).2.2 b (I.ok.needs_live (.inl (I.line' hb))) hin
    exact no_pool I.cold.uninit hp
  · exact hd (.inr (.inl hx))
  · exact hn (I.onPool.mpr trivial)
  · rcases I.onPool.mp hx with hx | ⟨i, hi, hx⟩ | (⟨i, h0, hi, hx | hx⟩ | ⟨l, hl, hx⟩) | ⟨i, h0, hi, hx⟩
    · exact fr (I.mem q (.inl hx)).1
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact old0 hx
      · exact fr (I.thr_tls h0 hi (.inl hx)).1
    · exact fr (I.mem q (.inr ⟨i, h0, hi, hx⟩)).1
    · exact fr (I.thr_tls h0 hi (.inr (.inr ⟨h0, hx⟩))).1
    · have he : (addrOf envLockLabel, 12) ∈ spawnStatics (σ.tls 0) := List.mem_append_left _ (by simp)
      have hl : (addrOf l.1, l.2) ∈ spawnStatics (σ.tls 0) :=
        List.mem_append_right _ (List.mem_map_of_mem (f := fun l ↦ (addrOf l.1, l.2)) hl)
      exact not_both_of_apart ((List.pairwise_append.mp I.lay.pair).2.2 (addrOf envLockLabel, 12) (by simp) _
        (List.mem_map_of_mem (f := fun l ↦ (addrOf l.1, l.2)) ‹l ∈ _›)) (I.lay.statics _ he).1
        (I.lay.statics _ hl).1 hq hx
    · exact fr (I.thr_tls h0 hi (.inr hx)).1

/-- **The pool is ready after the setup.** -/
theorem up (I : SetupDone rt off S T σ σ' m m' p wp line) : UpAt off σ' m'.dmem T p wp (lines line) where
  ready := I.ready'
  inTask := by
    rw [(of_tls0 (off := off) I.tls0).2.2.1]
    exact I.cold.inTask.of_agree fun i hi ↦ by
      have hq : InRange (itOf σ) 1 (itOf σ + BitVec.ofNat 64 i) := inR hi
      exact I.same (.inr (.inr (.inr (.inl hq)))) fun hp ↦ (I.lay.poolOff _ hp).2.2.1 hq
  linesOff := fun _ i _ hpos hx ↦ by
    by_cases hi0 : i = 0
    · subst hi0
      exact (I.blk_new hx).2 ((I.tls 0 (by decide)).2.1 hpos)
    · unfold lines at hpos
      rw [ite_eq_right hi0] at hpos
      exact absurd hpos (Nat.lt_irrefl _)
  apart := fun i h0 hi q hq hd ↦ by
    rw [(of_tls0 (off := off) I.tls0).1] at hd
    exact I.old_reads (.inl hd) (I.thr_tls h0 hi hq).1
  start := fun _ ↦ I.start
  fixOff := fun _ q hq b hb hin ↦ by
    rw [(of_tls0 (off := off) I.tls0).1] at hq
    exact I.old_reads (.inl hq) (I.blk_fresh hb hin)
  env := fun _ ↦ ⟨I.std.1, fun _ hq ↦ I.env_off hq⟩

/-- **The bytes a dispatch writes after the setup** were written before it or fresh. -/
theorem writes' (I : SetupDone rt off S T σ σ' m m' p wp line) (hq : RunWrites off σ' m'.dmem q) :
    RunWrites off σ m.dmem q ∨ Fresh σ m.dmem q := by
  have old0 : InRange (scratchCell (σ'.tls 0) off) scratchCellBytes q → RunWrites off σ m.dmem q := fun hq ↦ by
    rw [I.tls0] at hq
    exact .inr (.inl hq)
  have stat : InStatics (spawnStatics (σ'.tls 0)) q → RunWrites off σ m.dmem q := fun hq ↦ by
    rw [I.tls0] at hq
    exact .inr (.inr (.inr (.inl ⟨T, I.ok.topo, I.T2, .inr
      ⟨fun ⟨_, _, _, _, _, hp, _⟩ ↦ no_pool I.cold.uninit hp, hq⟩⟩)))
  rcases hq with hq | hq | ⟨b, hb, hq⟩ | ⟨_, -, -, hq | ⟨-, hq⟩⟩ | hq
  · exact .inl (.inl (by rw [← (of_tls0 (off := off) I.tls0).2.2.1]; exact hq))
  · exact .inl (old0 hq)
  · exact .inl (.inr (.inr (.inl ⟨b, I.line' hb, hq⟩)))
  · exact .inl (.inr (.inr (.inr (.inl ⟨T, I.ok.topo, I.T2, .inl hq⟩))))
  · exact .inl (stat hq)
  · rcases I.onPool.mp hq with hq | ⟨i, hi, hq⟩ | hq | ⟨i, h0, hi, hq⟩
    · exact .inr (I.mem q (.inl hq)).1
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact .inl (old0 hq)
      · exact .inr (I.thr_tls h0 hi (.inl hq)).1
    · rcases start_cases hq with hq | ⟨i, h0, hi, hq | hq⟩
      · exact .inl (stat hq)
      · exact .inr (I.mem q (.inr ⟨i, h0, hi, hq⟩)).1
      · exact .inr (I.thr_tls h0 hi (.inr hq)).1
    · exact .inr (I.thr_tls h0 hi (.inr hq)).1

theorem ok' (I : SetupDone rt off S T σ σ' m m' p wp line) : RunOk off σ' m'.dmem T where
  topo := I.topo'
  reads := fun q hq ↦ by
    obtain ⟨-, h1, h2, h3⟩ := I.reads' hq
    exact ⟨h1, h2, fun b hb hin ↦ (I.onPool (F := fun T p wp ↦ PoolNeeds σ' T p wp m'.dmem b)).mpr (h3 b hb hin)⟩
  pool := .inr ⟨p, wp, lines line, I.up⟩

/-- **From cold to ready**: `runEnv` after `POOL`'s setup, the caller's blocks `bl` untouched. -/
theorem next (I : SetupDone rt off S T σ σ' m m' p wp line) {tb : BitVec 64} (htb : σ.tls 0 = tb)
    (hbl : ∀ b ∈ bl, b ∈ σ.live)
    (hoff : ∀ b ∈ bl, ¬ RunNeeds off σ m.dmem b ∧ ∀ q, RunReads off σ m.dmem q → ¬ InRange b.1 b.2 q) :
    (runEnv tb off).Next T σ σ' m m' bl bl := by
  classical
  have src : ∀ {q}, Fresh σ m.dmem q → (runEnv tb off).Src σ m bl q := fun hf ↦ hf.imp_right .inl
  have hlive : LiveSwap σ σ' (bl ++ []) (bl ++ σ'.live.filter fun b ↦ decide (b ∉ σ.live)) := fun b ↦ by
    rw [List.append_nil, List.mem_append, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hl
      by_cases hb : b ∈ bl
      · exact .inr (.inl hb)
      · by_cases h0 : b ∈ σ.live
        · exact .inl ⟨h0, hb⟩
        · exact .inr (.inr ⟨hl, h0⟩)
    · rintro (⟨h0, -⟩ | hb | ⟨hl, -⟩)
      · exact I.keeps b h0
      · exact I.keeps b (hbl b hb)
      · exact hl
  exact
    { ok := ⟨I.tls0.trans htb, I.ok'⟩
      tls0 := I.tls0
      stays := fun hu ↦ absurd I.cold.uninit hu
      reads := fun q hq ↦ (I.reads' hq).1.imp_right src
      writes := fun q hq ↦ (I.writes' hq).imp_right src
      needs := fun b hb ↦ hb.elim (fun hb ↦ .inl (.inl (I.line' hb)))
        fun hb ↦ .inr fun q hin ↦ src (I.blk_fresh (I.onPool.mp hb) hin)
      line := fun b hb ↦ .inl (I.line' hb)
      own := fun q hq ↦ src (I.noGift q hq)
      late := fun q hq ↦
        have ⟨_, h0, hi, hq⟩ := I.onPool.mp hq
        .inr ⟨I.cold.uninit, src (I.thr_tls h0 hi hq).1⟩
      live := ⟨[], σ'.live.filter fun b ↦ decide (b ∉ σ.live), fun _ hb ↦ absurd hb List.not_mem_nil, hlive,
        fun b hb hl ↦ by
          rw [List.append_nil]
          exact (List.mem_append.mp hb).resolve_right fun hb ↦
            absurd hl (of_decide_eq_true (List.mem_filter.mp hb).2),
        fun b hb ↦ by
          obtain ⟨hl, hn⟩ := List.mem_filter.mp hb
          have hn := of_decide_eq_true hn
          exact ⟨fun hx ↦ hn (hbl b hx), (I.post.2.2.1.2.2 b hl).2.2.2.2.1, fun q hin ↦ src (I.fresh b hl hn q hin)⟩⟩
      off := fun b hb ↦ ⟨fun hn ↦ hn.elim (fun hn ↦ (hoff b hb).1 (.inl (I.line' hn)))
          fun hn ↦ (I.blk_new (I.onPool.mp hn)).2 (hbl b hb),
        fun q hq hin ↦ (I.reads' hq).1.elim (fun hr ↦ (hoff b hb).2 q hr hin) (I.old_live (hbl b hb) hin)⟩ }

end SetupDone

/-- **`POOL`'s setup, from `PoolInitSpec`** (the statement's), on two threads or more: called in a state of `runEnv`
with `POOL` not set up, the bytes read off the call's stack, no live block on it, the direction flag clear and RSP `8`
modulo `16`, it stops, or returns to `runEnv`'s next state, the pool ready, with the caller's blocks `bl` untouched. -/
theorem runEnv_setup [Host] {rt : Runtime} {S off T : Nat} {σ : RtState} {bl : List Region} {tb : BitVec 64}
    (hinit : PoolInitSpec rt S tb off) (hT : 2 ≤ T) :
    SpecOrStop (Kraken.label! poolInitLabel)
      (fun m ↦ RtPre rt S σ m ∧ (runEnv tb off).Ok σ m T ∧ PoolUninit m.dmem ∧
        (∀ q, (runEnv tb off).reads σ m q → ¬ scratchRet m S q) ∧
        (∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet m S q) ∧ (∀ b ∈ bl, b ∈ σ.live) ∧
        (∀ b ∈ bl, ¬ (runEnv tb off).needs σ m b) ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8)
      (fun m m' ↦ ∃ σ', (runEnv tb off).Next T σ σ' m m' bl bl ∧ ¬ PoolUninit m'.dmem ∧
        RtPost rt S { σ with tls := σ'.tls, thr := σ'.thr } σ'
          ((runEnv tb off).writes σ m) m m' ∧ KeepsLive σ σ' ∧
        HoleKept m m') := by
  refine SpecOrStop.weaken (hinit σ T) (fun m hm ↦ ?_) fun m m' hm hq ↦ ?_
  all_goals
    obtain ⟨hrt, hok, hun, hstk, hlst, hbl, hnb, hdf, hal⟩ := hm
    have h : RunOk off σ m.dmem T := hok.2
    have hc : Cold off σ m.dmem T := h.pool.resolve_right fun ⟨p, wp, lines, hu⟩ ↦
      no_pool hun (hu.ready.1.2.1 hT).pool
    obtain ⟨hlt, hsu, lay, img⟩ := hc.std hT
    have hpR : ∀ q, InRange (addrOf poolLabel) 16 q → RunReads off σ m.dmem q := fun q hq ↦ .inl (.inr (.inl hq))
    have hsR : ∀ q, StdBytes σ q → RunReads off σ m.dmem q := fun q hq ↦ .inr (.inl ⟨T, h.topo, hT, hq⟩)
    have hstR : ∀ r ∈ spawnStatics (σ.tls 0), ∀ q, InRange r.1 r.2 q → RunReads off σ m.dmem q :=
      fun r hr q hq ↦ hsR q (.inl ⟨r, hr, hq⟩)
  · -- The image's regions: data memory, none of the runtime's, off the stack and what the setup writes.
    have hro : ∀ r ∈ setupRo, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q →
        ¬ scratchRet m S q ∧ ¬ σ.own q ∧ ¬ InStatics (spawnStatics (σ.tls 0)) q ∧ ¬ InRange (addrOf poolLabel) 16 q :=
      fun r hr ↦
        have hq : ∀ q, InRange r.1 r.2 q → RunReads off σ m.dmem q := fun q hq ↦ hsR q (.inr (.inl ⟨r, hr, hq⟩))
        ⟨fun i hi ↦ (h.reads _ (hq _ (inR hi))).2.1, lay.roNw r hr, fun q hin ↦
          ⟨hstk q (hq q hin), (h.reads q (hq q hin)).1, lay.roOff q ⟨r, hr, hin⟩⟩⟩
    have hfR : ∀ q, DispFix off σ q → ¬ scratchRet m S q ∧ ¬ σ.own q := fun q hq ↦
      ⟨hstk q (.inl hq), (h.reads q (.inl hq)).1⟩
    have hP : ∀ {q}, InRange (addrOf poolLabel) poolStaticBytes q → InRange (addrOf poolLabel) 16 q :=
      fun hq ↦ Nat.lt_of_lt_of_le hq (by decide)
    have hsep : PoolInitSep S σ m := by
      refine ⟨lay.topoNw, fun q hq ↦ ?_, fun q hq ↦ (h.reads q (hpR q (hP hq))).1, fun q hq ↦ ?_⟩
      · have hq : InRange (addrOf topologyLabel) 24 q := Nat.lt_of_lt_of_le hq (by decide)
        exact ⟨(hfR q (.inl hq)).1, (hfR q (.inl hq)).2, fun hp ↦ (lay.poolOff q (hP hp)).1 hq⟩
      · have hf := hfR q (.inr (.inr (.inl hq)))
        exact ⟨hf.1, hf.2, fun hp ↦ (lay.poolOff q (hP hp)).2.1 hq⟩
    have hon : OnceVtable S σ poolOnceVtableLabel poolOnceClosureLabel (addrOf poolLabel + 8#64) m := by
      obtain ⟨-, hnw, hq⟩ := hro _ ro_once
      refine ⟨img.once, hnw, fun q hin ↦ ⟨(hq q hin).1, (hq q hin).2.1, fun hp ↦ (hq q hin).2.2.2 ?_⟩⟩
      have hi : (q - (addrOf poolLabel + 8#64)).toNat < 4 := hp
      have he : addrOf poolLabel + 8#64 + BitVec.ofNat 64 (q - (addrOf poolLabel + 8#64)).toNat = q := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [← he, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inR (by omega)
    have hslots : PoolSlots S σ (σ.tls 0) m := fun l hl ↦
      ⟨img.slots l hl, (hro _ (ro_slot hl)).2.1, (hro _ (ro_slot hl)).2.2⟩
    have himg : PoolImage S σ (σ.tls 0) m := ⟨fun r hr ↦ hro _ (ro_const hr), img.template, img.minStack, img.digits,
      img.widths, img.writeStr, lay.vecAl, lay.errAl⟩
    have hwi : WorkerImage S σ (σ.tls 0) m := ⟨fun r hr ↦ hro _ (ro_worker hr), img.current, img.workerId, img.start,
      img.handle, img.errno, lay.roGot, lay.dtorsAl⟩
    have hhk : SpawnHooksIndex S σ (σ.tls 0) m :=
      ⟨(hro _ ro_hooks).1, (hro _ ro_hooks).2.1, img.hooks, (hro _ ro_hooks).2.2⟩
    have hwid : ∀ q, InRange (tb + addrOf workerIdDtpoffLabel) 8 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧
        ∀ l ∈ startStatics, ¬ InRange (addrOf l.1) l.2 q := fun q hq ↦ by
      have hf : DispFix off σ q := .inr (.inr (.inr (.inr (.inl (by unfold cellOf; rw [hok.1]; exact hq)))))
      exact ⟨(h.reads q (.inl hf)).2.1, (hfR q hf).2, fun l hl hs ↦ lay.statOff q
        ⟨_, List.mem_append_right _ (List.mem_map_of_mem (f := fun l ↦ (addrOf l.1, l.2)) hl), hs⟩ hf⟩
    exact ⟨hrt, hok.1, hc.alone, hwid, h.topo, hlt, hun, hc.noPanic, hsep, hon,
      fun i hi ↦ (h.reads _ (hpR _ (inR hi))).2.1, lay.poolNw,
      fun q hq ↦ ⟨hstk q (hpR q hq), (h.reads q (hpR q hq)).1⟩, lay.poolGot,
      fun _ ↦ ⟨lay.cxa, lay.dtp, hsu, ⟨fun r hr ↦
          ⟨fun i hi ↦ (h.reads _ (hstR r hr _ (inR hi))).2.1, lay.statics r hr⟩, lay.pair,
        fun r hr q hq ↦ ⟨hstk q (hstR r hr q hq), (h.reads q (hstR r hr q hq)).1, fun hx ↦ by
          rcases hx with hx | hx | hx | hx
          · exact lay.statOff q ⟨r, hr, hq⟩ (.inr (.inl hx))
          · exact lay.statOff q ⟨r, hr, hq⟩ (.inl hx)
          · exact lay.statOff q ⟨r, hr, hq⟩ (.inr (.inr (.inl hx)))
          · exact (lay.roOff q ⟨_, ro_once, hx⟩).1 ⟨r, hr, hq⟩⟩⟩, hhk, hslots, himg, hwi⟩,
      ⟨fun i hi ↦ (h.reads _ (hsR _ (.inr (.inr (.inl (inR hi)))))).2.1, lay.slotNw,
        fun i hi ↦ hstk _ (hsR _ (.inr (.inr (.inl (inR hi)))))⟩, lay.poolSlot, hdf, hal⟩
  · obtain ⟨σ', p, wp, hpost, ht0, hng, hkl, hpa, hal', hcl, hstd, hfr, hpl, hwf, ⟨hsa, hmade⟩, hhole, hnew⟩ := hq
    have hsc : ∀ {q}, scratch m S q → scratchRet m S q := fun hx ↦ Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)
    have offB : ∀ b ∈ σ.live, ∀ q, RunReads off σ m.dmem q → ¬ InRange b.1 b.2 q := fun b hb q hq hin ↦ by
      obtain ⟨_, -, -, _, _, hp, -⟩ := (h.reads q hq).2.2 b hb hin
      exact no_pool hun hp
    obtain ⟨line, htls⟩ := hc.tls
    have I : SetupDone rt off S T σ σ' m m' p wp line :=
      { ok := h, cold := hc, lay := lay, tls := htls, T2 := hT, apart := hrt.2.2.1, got := hrt.2.2.2.2.1
        stk := fun q hq hx ↦ hstk q hq (hsc hx)
        liveStk := fun b hb q hin hx ↦ hlst b hb q hin (hsc hx)
        stat := fun b hb q hin hx ↦ hx.elim (fun hx ↦ offB b hb q (hpR q hx) hin)
          fun ⟨_, r, hr, hx⟩ ↦ offB b hb q (hstR r hr q hx) hin
        post := hpost, tls0 := ht0, std := hstd hT, noGift := hng, keeps := hkl, pool := hpa
        align := hal', closed := hcl, mem := hfr, live := hpl
        workers := hwf, start := hsa, made := hmade, fresh := hnew }
    refine ⟨σ', I.next hok.1 hbl fun b hb ↦ ⟨hnb b hb, offB b (hbl b hb)⟩, fun hu ↦ no_pool hu hpa, ?_, hkl, hhole⟩
    · have hG : ∀ q, (InRange (addrOf poolLabel) 16 q ∨ (2 ≤ T ∧ InStatics (spawnStatics (σ.tls 0)) q)) →
          RunWrites off σ m.dmem q := fun q hq ↦ .inr (.inr (.inr (.inl ⟨T, h.topo, hT, hq.imp_right fun h ↦
            ⟨fun ⟨_, _, _, _, _, hp, _⟩ ↦ no_pool hun hp, h.2⟩⟩)))
      obtain ⟨a, b, c, d, -, f, g⟩ := hpost
      exact ⟨a, b, c, fun q hq ↦ d q fun hx ↦ hq (hx.imp_right fun hx ↦ hx.imp_right fun hx ↦ hx.imp_left (hG q)),
        fun q hq ↦ (hng q hq).imp_right .inl, f, g⟩

end

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.runEnv_setup

end ProverX64V3Clmul.Execute.ExecOnce
