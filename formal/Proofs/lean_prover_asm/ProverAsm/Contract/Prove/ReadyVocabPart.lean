module

public import ProverAsm.Contract.Prove.ReadySharedDef
public import ProverAsm.Contract.Prove.TableSharedPart
public import ProverAsm.Contract.Prove.RtMovePart
public import ProverAsm.Heavy

/-!
# Part of `ReadyVocab` (x86-64)

Declarations of `ProverAsm.Contract.Prove.ReadyVocab`:
`VocabSt`, `vocabMem`, `PoolHeld`, `NewBytes`, `vocab_iff`, `live_off`, `line_ne`, `poolHeld_off`, `named`,
`table_of_quiet`, `VocabSt.setup`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove (RtMove Source)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverX64V3Clmul.Hints (DlogTableAt GPowHdr TableMem)

@[expose] public section

/-- **`readyVocab`'s state, its parts named.** -/
structure VocabSt [Kraken.Labels] (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (σ : RtState)
    (d : DataMem) (M : BitVec 64 → Prop)
    (t : Option GPowHdr) : Prop where
  ready : ReadyState σ tb cell off M d
  off : ∀ p, M p ∨ StatByte tb p → (d.get? p).isSome ∧ ¬ σ.own p ∧ GotApart p 1
  cellEq : cell = tb + addrOf workerIdDtpoffLabel
  thr : ThreadsStep σs σ ms { ms with dmem := d }
  table : DlogTableAt σ d t
  tableOff : ∀ p, TableMem t p → (d.get? p).isSome ∧ ¬ σ.own p ∧ GotApart p 1
  apart : ∀ p, M p ∨ StatByte tb p → ¬ TableMem t p

/-- The shared memory of such a state. -/
def vocabMem [Kraken.Labels] (tb : BitVec 64) (M : BitVec 64 → Prop) (t : Option GPowHdr) (p : BitVec 64) : Prop :=
    (M p ∨ StatByte tb p) ∨ TableMem t p

/-- **The pool's bytes**: its memory, the scratches, the threads' words and records. -/
def PoolHeld [Kraken.Labels] (σ : RtState) (T : Nat) (p wp : BitVec 64) (sc : Scratches) (d : DataMem) (q : BitVec 64) :
    Prop :=
  PoolMem p wp T d q ∨ InRegions (sc.regions T) q ∨ (∃ i < T, ThreadWord sc.tbs i q) ∨ 2 ≤ T ∧ LateOwn σ T sc.tbs q

/-- A byte of a block of `σ'` that `σ` had not. -/
def NewBytes (σ σ' : RtState) (q : BitVec 64) : Prop := ∃ b ∈ σ'.live, b ∉ σ.live ∧ InRange b.1 b.2 q

end

public section

section
variable [Kraken.Labels] {tb cell : BitVec 64} {off : Nat} {σs σ : RtState} {ms : MachineData} {d : DataMem}
    {H : BitVec 64 → Prop}

theorem vocab_iff : (readyVocab tb cell off σs ms).Sh.At σ d H ↔ ∃ M t, VocabSt tb cell off σs ms σ d M t ∧
    ∀ p, H p ↔ vocabMem tb M t p := by
  constructor
  · rintro ⟨H₁, H₂, ⟨⟨M, hr, hH₁⟩, h1, h2, h3⟩, ⟨t, h4, h5, h6⟩, ha, hH⟩
    exact ⟨M, t, ⟨hr, fun p hp ↦ h1 p ((hH₁ p).2 hp), h2, h3, h4, fun p hp ↦ h6 p ((h5 p).2 hp), fun p hp ht ↦
        ha p ((hH₁ p).2 hp) ((h5 p).2 ht)⟩,
      fun p ↦ (hH p).trans (or_congr (hH₁ p) (h5 p))⟩
  · rintro ⟨M, t, h, hH⟩
    exact ⟨fun p ↦ M p ∨ StatByte tb p, TableMem t, ⟨⟨M, h.ready, fun _ ↦ Iff.rfl⟩, h.off, h.cellEq, h.thr⟩,
        ⟨t, h.table, fun _ ↦ Iff.rfl, h.tableOff⟩, h.apart, hH⟩

end

section
variable [Kraken.Labels] {rt : Runtime} {σ : RtState} {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {d : DataMem}
    {q : BitVec 64} {b : BitVec 64 × Nat}

/-- A byte of a live block is the program's. -/
theorem live_off (h : RtAt rt σ d) (hb : b ∈ σ.live) (hq : InRange b.1 b.2 q) : (d.get? q).isSome ∧ ¬ σ.own q ∧
    GotApart q 1 := by
  obtain ⟨i, hi, rfl⟩ := range_exists hq
  refine ⟨(h.2.1.2.2 b hb).1 i hi, h.2.1.1 b hb i hi, fun l hl j hj hin ↦ h.2.2.2.1 b hb l hl j hj ?_⟩
  rw [BarFix.one hin]
  exact inRange_add hi

omit [Kraken.Labels] in
/-- A line with a byte is not empty. -/
theorem line_ne {b : BitVec 64 × Nat} (h : InRange (lineBlock b).1 (lineBlock b).2 q) : 0 < b.2 :=
  Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at h

/-- **The pool's bytes are the program's.** -/
theorem poolHeld_off (h : PoolReady σ T p wp cell sc d) (hr : RtAt rt σ d) (hq : PoolHeld σ T p wp sc d q) :
    (d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 := by
  have tls := h.1.2.2.2.1
  have word : ∀ i < T, ThreadWord sc.tbs i q → (d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 := fun i hi hx ↦
    ⟨((tls i hi).2.2.2.2.2.1 q hx).1, ((tls i hi).2.2.2.2.2.1 q hx).2.1, (h.2.1 i hi).2 q hx⟩
  rcases hq with ⟨hT, hq⟩ | ⟨r, hr', hq⟩ | ⟨i, hi, hq⟩ | ⟨hT, ⟨i, h0, hi, hq | ⟨l, hl, hq⟩⟩ | ⟨i, h0, hi, hq⟩⟩
  · obtain ⟨h1, h2, h3, -⟩ := h.1.2.2.2.2.2.2.1 hT
    rcases hq with hq | hq | ⟨i, hi, ho, hq⟩
    · exact live_off hr h1 hq
    · exact live_off hr h2 hq
    · exact live_off hr (h3 i hi ho).1 (inRange_parker hq)
  · obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.1 hr'
    have hi := List.mem_range.1 hi
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact ⟨BarFix.mapped (tls i hi).1.2.2.2.2.2.2.2.2.1 hq, ((tls i hi).2.2.2.1 q hq).1, (h.2.1 i hi).1.at_byte hq⟩
    · rw [List.mem_singleton.1 hr'] at hq
      exact live_off hr ((tls i hi).2.1 (line_ne hq)) hq
  · exact word i hi hq
  · exact live_off hr ((h.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).1 hq
  · exact word i hi (.inr ⟨h0, l, hl, hq⟩)
  · exact word i hi (.inl hq)

end

section
variable [Kraken.Labels] {tb cell : BitVec 64} {off : Nat} {σs σ σ' : RtState} {ms m m' : MachineData}
    {M P W : BitVec 64 → Prop} {t : Option GPowHdr} {rt : Runtime}

omit [Kraken.Labels] in
/-- The same runtime's memory and blocks, with other names of the threads. -/
private abbrev named (σ' σ : RtState) : RtState := { σ' with tls := σ.tls, thr := σ.thr }

/-- `TABLE` after a step that leaves its bytes alone. -/
theorem table_of_quiet (h : DlogTableAt σ m.dmem t) (ho : ∀ p, TableMem t p → (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧
    GotApart p 1)
    (hq : Quiet σ σ' m.dmem m'.dmem (TableMem t)) :
    ∃ t', DlogTableAt σ' m'.dmem t' ∧ (∀ p, TableMem t' p ↔ TableMem t p) ∧ ∀ p, TableMem t' p → (m'.dmem.get? p).isSome
        ∧ ¬ σ'.own p ∧ GotApart p 1 := by
  obtain ⟨t', h1, h2, h3⟩ := tableShared.step (H := TableMem t) ⟨t, h, fun _ ↦ Iff.rfl, ho⟩ hq.threads hq.live hq.same
      hq.own hq.keep hq.new
  exact ⟨t', h1, fun p ↦ (h2 p).symm, fun p hp ↦ h3 p ((h2 p).2 hp)⟩

/-- **The shared memory after a setup** in a process with no pool: the ready state's memory has the new bytes `P` that
the setup's state names, and all blocks that the
setup leaves live. `hW`: the setup writes none of the tables; the other premises are the values that the ready state
asks. -/
theorem VocabSt.setup (h : VocabSt tb cell off σs ms σ m.dmem M t) (hc : PoolUninit m.dmem)
    (mv : RtMove W (fun _ ↦ False) σ m σ' m') (hr : RtAt rt σ' m'.dmem)
    (hW : ∀ q, TableMem t q ∨ InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m.dmem) q → ¬ W q)
    (hP : ∀ q, P q → (m'.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ GotApart q 1) (hPt : ∀ q, P q → ¬ TableMem t q)
    (htop : ProverAsm.Runtime.WordAt m'.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3 ∨ ∃ T < 2 ^ 64, TopologyAt
    T m'.dmem)
    (hpool : PoolCold σ' tb cell off (fun q ↦ M q ∨ P q ∨ NewBytes σ σ' q) m'.dmem ∨ PoolWarm σ' tb cell off (fun q ↦
    M q ∨ P q ∨ NewBytes σ σ' q) m'.dmem)
    (hpan : NoPanic m'.dmem) (henv : ProverAsm.Runtime.WordAt m'.dmem (addrOf envLockLabel) 4 0)
    (hrnd : RandomStatics m'.dmem)
    (hit : ProverAsm.Runtime.WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0) (hmain : σ'.tls 0 = σ.tls 0) :
    ∃ t', VocabSt tb cell off σs ms σ' m'.dmem (fun q ↦ M q ∨ P q ∨ NewBytes σ σ' q) t' ∧ ∀ p, TableMem t' p ↔ TableMem
        t p := by
  have noF : ∀ {q : BitVec 64} (b : HeapBlock), False → ¬ InRange b.1 b.2 q := fun _ hf ↦ hf.elim
  have stay := fun {q} (hq : M q ∨ StatByte tb q) ↦ mv.stay (h.off q hq).1 (h.off q hq).2.1 noF
  have mv' : RtMove W (fun _ ↦ False) σ m (named σ' σ) m' := ⟨mv.kept, mv.same, mv.own, mv.new, mv.live, mv.hole⟩
  have hr' : LiveApart (named σ' σ) m'.dmem := hr.2.1
  have quiet : ∀ {X : BitVec 64 → Prop}, (∀ q, X q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ W q) → Quiet σ (named σ' σ)
      m.dmem m'.dmem X := fun {X} hX ↦
    { threads := ⟨rfl, rfl⟩
      live := hr'
      same := fun q hq ↦ (mv'.stay (hX q hq).1 (hX q hq).2.1 noF).2.2.1 (hX q hq).2.2
      own := fun q hq ↦ (mv'.stay (hX q hq).1 (hX q hq).2.1 noF).2.1
      keep := fun b hb _ ↦ mv'.live b hb id
      new := fun b hb ↦ by
        by_cases hl : b ∈ σ.live
        · exact .inl hl
        · exact .inr fun ⟨q, hq, hin⟩ ↦ hl ((mv'.stay (hX q hq).1 (hX q hq).2.1 noF).2.2.2 b hb hin) }
  obtain ⟨t', t1, t2, t3⟩ := table_of_quiet (σ' := named σ' σ) h.table h.tableOff (quiet fun q hq ↦
      ⟨(h.tableOff q hq).1, (h.tableOff q hq).2.1, hW q (.inl hq)⟩)
  have tab : ∀ q, InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m.dmem) q → M q ∨ StatByte tb q :=
      fun q hq ↦
    hq.symm.imp (h.ready.tablesMem q) (stat_ready (l := (gPowTablesLabel, 56)) (by decide +kernel))
  have qT : Quiet σ (named σ' σ) m.dmem m'.dmem fun q ↦ InRange (addrOf gPowTablesLabel) 56 q ∨
      InRegions (gPowBlocks m.dmem) q :=
    quiet fun q hq ↦ ⟨(h.off q (tab q hq)).1, (h.off q (tab q hq)).2.1, hW q (.inr hq)⟩
  have hgT : GPowTablesAt (named σ' σ) m'.dmem := gPowTables_step h.ready.tables qT (fun _ ↦ .inl) fun _ ↦ .inr
  have hgp : gPowBlocks m'.dmem = gPowBlocks m.dmem := gPowBlocks_same fun _ hi ↦ qT.same _ (.inl (inRange_add hi))
  refine ⟨t', ⟨⟨htop, hpool, ⟨fun l hl i hi ↦ ?_, h.ready.starts.noWrap, fun q hq ↦ ⟨?_, fun b hb hin ↦ ?_⟩⟩, hgT,
    fun q hq ↦ ?_, hpan, henv, hrnd, hit, fun q hq ↦ .inl (h.ready.thread q hq)⟩, fun q hq ↦
        ?_, h.cellEq, ⟨hmain.trans h.thr.1, fun hu ↦ ?_⟩, t1, t3, fun q hq ht ↦ ?_⟩, t2⟩
  · exact (stay (.inr (.inr (.inl ⟨l, hl, inRange_add hi⟩)))).1
  · exact (stay (.inr (.inr (.inl hq)))).2.1
  · exact (h.ready.starts.off q hq).2 b ((stay (.inr (.inr (.inl hq)))).2.2.2 b hb hin) hin
  · rw [hgp] at hq
    exact .inl (h.ready.tablesMem q hq)
  · rcases hq with (hq | hq | ⟨b, hb, -, hin⟩) | hq
    · exact ⟨(stay (.inl hq)).1, (stay (.inl hq)).2.1, (h.off q (.inl hq)).2.2⟩
    · exact hP q hq
    · exact live_off hr hb hin
    · exact ⟨(stay (.inr hq)).1, (stay (.inr hq)).2.1, (h.off q (.inr hq)).2.2⟩
  · exact absurd hc (h.thr.2 hu).2
  · have ht := (t2 q).1 ht
    rcases hq with (hq | hq | ⟨b, hb, hn, hin⟩) | hq
    · exact h.apart q (.inl hq) ht
    · exact hPt q hq ht
    · exact hn ((mv.stay (h.tableOff q ht).1 (h.tableOff q ht).2.1 noF).2.2.2 b hb hin)
    · exact h.apart q (.inr hq) ht

end

end

#guard_axioms vocab_iff

end ProverAsm.Contract.Prove.EntryImage
