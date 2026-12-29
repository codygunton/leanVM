module

public import ProverAsm.Contract.Prove.ReadyAfter
public import ProverAsm.Contract.Prove.TableShared
public import ProverAsm.Contract.Prove.RtMove
import ProverX64V3Clmul.Shim.ProgramNew.Valid.Facts
import ProverAsm.Heavy

/-!
# The pinned prover's shared memory across code that writes it

`readyVocab`'s state is for calls of the library, which leave the shared memory alone. The setups of `TOPOLOGY` and `POOL` and a dispatch write it. Here is the state after
them, from what they do at the real runtime (`RtMove`).

- `VocabSt`: the state with its parts named: the ready state's memory `M`, and `TABLE` at `t`; `vocab_iff`.
- `PoolHeld`: the pool's bytes, its threads' and the scratches'; `poolHeld_off`: they are the program's.
- **`VocabSt.setup`**: after a setup, with the blocks that it leaves live in the shared memory.
- **`VocabSt.dispatched`**: after a dispatch.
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
structure VocabSt [Kraken.Labels] (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (σ : RtState) (d : DataMem) (M : BitVec 64 → Prop)
    (t : Option GPowHdr) : Prop where
  ready : ReadyState σ tb cell off M d
  off : ∀ p, M p ∨ StatByte tb p → (d.get? p).isSome ∧ ¬ σ.own p ∧ GotApart p 1
  cellEq : cell = tb + addrOf workerIdDtpoffLabel
  thr : ThreadsStep σs σ ms { ms with dmem := d }
  table : DlogTableAt σ d t
  tableOff : ∀ p, TableMem t p → (d.get? p).isSome ∧ ¬ σ.own p ∧ GotApart p 1
  apart : ∀ p, M p ∨ StatByte tb p → ¬ TableMem t p

/-- The shared memory of such a state. -/
def vocabMem [Kraken.Labels] (tb : BitVec 64) (M : BitVec 64 → Prop) (t : Option GPowHdr) (p : BitVec 64) : Prop := (M p ∨ StatByte tb p) ∨ TableMem t p

/-- **The pool's bytes**: its memory, the scratches, the threads' words and records. -/
def PoolHeld [Kraken.Labels] (σ : RtState) (T : Nat) (p wp : BitVec 64) (sc : Scratches) (d : DataMem) (q : BitVec 64) : Prop :=
  PoolMem p wp T d q ∨ InRegions (sc.regions T) q ∨ (∃ i < T, ThreadWord sc.tbs i q) ∨ 2 ≤ T ∧ LateOwn σ T sc.tbs q

/-- A byte of a block of `σ'` that `σ` had not. -/
def NewBytes (σ σ' : RtState) (q : BitVec 64) : Prop := ∃ b ∈ σ'.live, b ∉ σ.live ∧ InRange b.1 b.2 q

/-- A scratch's line, a block that a dispatch may free. -/
def LineOf (l : Nat → BitVec 64 × Nat) (T : Nat) (b : HeapBlock) : Prop := ∃ i < T, 0 < (l i).2 ∧ b = lineBlock (l i)

end

public section

section
variable [Kraken.Labels] {tb cell : BitVec 64} {off : Nat} {σs σ : RtState} {ms : MachineData} {d : DataMem} {H : BitVec 64 → Prop}

theorem vocab_iff : (readyVocab tb cell off σs ms).Sh.At σ d H ↔ ∃ M t, VocabSt tb cell off σs ms σ d M t ∧ ∀ p, H p ↔ vocabMem tb M t p := by
  constructor
  · rintro ⟨H₁, H₂, ⟨⟨M, hr, hH₁⟩, h1, h2, h3⟩, ⟨t, h4, h5, h6⟩, ha, hH⟩
    exact ⟨M, t, ⟨hr, fun p hp ↦ h1 p ((hH₁ p).2 hp), h2, h3, h4, fun p hp ↦ h6 p ((h5 p).2 hp), fun p hp ht ↦ ha p ((hH₁ p).2 hp) ((h5 p).2 ht)⟩,
      fun p ↦ (hH p).trans (or_congr (hH₁ p) (h5 p))⟩
  · rintro ⟨M, t, h, hH⟩
    exact ⟨fun p ↦ M p ∨ StatByte tb p, TableMem t, ⟨⟨M, h.ready, fun _ ↦ Iff.rfl⟩, h.off, h.cellEq, h.thr⟩, ⟨t, h.table, fun _ ↦ Iff.rfl, h.tableOff⟩, h.apart, hH⟩

end

/-! ## The program's bytes -/

section
variable [Kraken.Labels] {rt : Runtime} {σ : RtState} {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {d : DataMem} {q : BitVec 64} {b : BitVec 64 × Nat}

/-- A byte of a live block is the program's. -/
theorem live_off (h : RtAt rt σ d) (hb : b ∈ σ.live) (hq : InRange b.1 b.2 q) : (d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 := by
  obtain ⟨i, hi, rfl⟩ := range_exists hq
  refine ⟨(h.2.1.2.2 b hb).1 i hi, h.2.1.1 b hb i hi, fun l hl j hj hin ↦ h.2.2.2.1 b hb l hl j hj ?_⟩
  rw [BarFix.one hin]
  exact inRange_add hi

/-- A block with its first byte. -/
theorem live_self (h : RtAt rt σ d) (hb : b ∈ σ.live) : InRange b.1 b.2 b.1 := inRange_self (h.2.1.2.2 b hb).2.2.2.2.1

omit [Kraken.Labels] in
/-- A line with a byte is not empty. -/
theorem line_ne {b : BitVec 64 × Nat} (h : InRange (lineBlock b).1 (lineBlock b).2 q) : 0 < b.2 :=
  Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at h

/-- **The pool's bytes are the program's.** -/
theorem poolHeld_off (h : PoolReady σ T p wp cell sc d) (hr : RtAt rt σ d) (hq : PoolHeld σ T p wp sc d q) : (d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 := by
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

/-! ## After a setup -/

section
variable [Kraken.Labels] {tb cell : BitVec 64} {off : Nat} {σs σ σ' : RtState} {ms m m' : MachineData} {M P W : BitVec 64 → Prop} {t : Option GPowHdr} {rt : Runtime}

omit [Kraken.Labels] in
/-- The same runtime's memory and blocks, with other names of the threads. -/
private abbrev named (σ' σ : RtState) : RtState := { σ' with tls := σ.tls, thr := σ.thr }

/-- What a step that leaves the program's bytes `X` alone does not change of them. -/
theorem quiet_of_move {Fd : HeapBlock → Prop} {X : BitVec 64 → Prop} (mv : RtMove W Fd σ m σ' m') (hr : RtAt rt σ' m'.dmem) (ht : SameThreads σ σ')
    (hX : ∀ q, X q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ (∀ b, Fd b → ¬ InRange b.1 b.2 q) ∧ ¬ W q) : Quiet σ σ' m.dmem m'.dmem X where
  threads := ht
  live := hr.2.1
  same q hq := (mv.stay (hX q hq).1 (hX q hq).2.1 (hX q hq).2.2.1).2.2.1 (hX q hq).2.2.2
  own q hq := (mv.stay (hX q hq).1 (hX q hq).2.1 (hX q hq).2.2.1).2.1
  keep b hb := fun ⟨q, hq, hin⟩ ↦ mv.live b hb fun hf ↦ (hX q hq).2.2.1 b hf hin
  new b hb := by
    by_cases hl : b ∈ σ.live
    · exact .inl hl
    · exact .inr fun ⟨q, hq, hin⟩ ↦ hl ((mv.stay (hX q hq).1 (hX q hq).2.1 (hX q hq).2.2.1).2.2.2 b hb hin)

/-- `TABLE` after a step that leaves its bytes alone. -/
theorem table_of_quiet (h : DlogTableAt σ m.dmem t) (ho : ∀ p, TableMem t p → (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ GotApart p 1)
    (hq : Quiet σ σ' m.dmem m'.dmem (TableMem t)) :
    ∃ t', DlogTableAt σ' m'.dmem t' ∧ (∀ p, TableMem t' p ↔ TableMem t p) ∧ ∀ p, TableMem t' p → (m'.dmem.get? p).isSome ∧ ¬ σ'.own p ∧ GotApart p 1 := by
  obtain ⟨t', h1, h2, h3⟩ := tableShared.step (H := TableMem t) ⟨t, h, fun _ ↦ Iff.rfl, ho⟩ hq.threads hq.live hq.same hq.own hq.keep hq.new
  exact ⟨t', h1, fun p ↦ (h2 p).symm, fun p hp ↦ h3 p ((h2 p).2 hp)⟩

/-- **The shared memory after a setup** in a process with no pool: the ready state's memory has the new bytes `P` that the setup's state names, and all blocks that the
setup leaves live. `hW`: the setup writes none of the tables; the other premises are the values that the ready state asks. -/
theorem VocabSt.setup (h : VocabSt tb cell off σs ms σ m.dmem M t) (hc : PoolUninit m.dmem) (mv : RtMove W (fun _ ↦ False) σ m σ' m') (hr : RtAt rt σ' m'.dmem)
    (hW : ∀ q, TableMem t q ∨ InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m.dmem) q → ¬ W q)
    (hP : ∀ q, P q → (m'.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ GotApart q 1) (hPt : ∀ q, P q → ¬ TableMem t q)
    (htop : ProverAsm.Runtime.WordAt m'.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3 ∨ ∃ T < 2 ^ 64, TopologyAt T m'.dmem)
    (hpool : PoolCold σ' tb cell off (fun q ↦ M q ∨ P q ∨ NewBytes σ σ' q) m'.dmem ∨ PoolWarm σ' tb cell off (fun q ↦ M q ∨ P q ∨ NewBytes σ σ' q) m'.dmem)
    (hpan : NoPanic m'.dmem) (henv : ProverAsm.Runtime.WordAt m'.dmem (addrOf envLockLabel) 4 0) (hrnd : RandomStatics m'.dmem)
    (hit : ProverAsm.Runtime.WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0) (hmain : σ'.tls 0 = σ.tls 0) :
    ∃ t', VocabSt tb cell off σs ms σ' m'.dmem (fun q ↦ M q ∨ P q ∨ NewBytes σ σ' q) t' ∧ ∀ p, TableMem t' p ↔ TableMem t p := by
  have noF : ∀ {q : BitVec 64} (b : HeapBlock), False → ¬ InRange b.1 b.2 q := fun _ hf ↦ hf.elim
  have stay := fun {q} (hq : M q ∨ StatByte tb q) ↦ mv.stay (h.off q hq).1 (h.off q hq).2.1 noF
  have mv' : RtMove W (fun _ ↦ False) σ m (named σ' σ) m' := ⟨mv.kept, mv.same, mv.own, mv.new, mv.live, mv.hole⟩
  have hr' : LiveApart (named σ' σ) m'.dmem := hr.2.1
  have quiet : ∀ {X : BitVec 64 → Prop}, (∀ q, X q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ W q) → Quiet σ (named σ' σ) m.dmem m'.dmem X := fun {X} hX ↦
    { threads := ⟨rfl, rfl⟩
      live := hr'
      same := fun q hq ↦ (mv'.stay (hX q hq).1 (hX q hq).2.1 noF).2.2.1 (hX q hq).2.2
      own := fun q hq ↦ (mv'.stay (hX q hq).1 (hX q hq).2.1 noF).2.1
      keep := fun b hb _ ↦ mv'.live b hb id
      new := fun b hb ↦ by
        by_cases hl : b ∈ σ.live
        · exact .inl hl
        · exact .inr fun ⟨q, hq, hin⟩ ↦ hl ((mv'.stay (hX q hq).1 (hX q hq).2.1 noF).2.2.2 b hb hin) }
  obtain ⟨t', t1, t2, t3⟩ := table_of_quiet (σ' := named σ' σ) h.table h.tableOff (quiet fun q hq ↦ ⟨(h.tableOff q hq).1, (h.tableOff q hq).2.1, hW q (.inl hq)⟩)
  have tab : ∀ q, InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m.dmem) q → M q ∨ StatByte tb q := fun q hq ↦
    hq.symm.imp (h.ready.tablesMem q) (stat_ready (l := (gPowTablesLabel, 56)) (by decide +kernel))
  have qT : Quiet σ (named σ' σ) m.dmem m'.dmem fun q ↦ InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m.dmem) q :=
    quiet fun q hq ↦ ⟨(h.off q (tab q hq)).1, (h.off q (tab q hq)).2.1, hW q (.inr hq)⟩
  have hgT : GPowTablesAt (named σ' σ) m'.dmem := gPowTables_step h.ready.tables qT (fun _ ↦ .inl) fun _ ↦ .inr
  have hgp : gPowBlocks m'.dmem = gPowBlocks m.dmem := gPowBlocks_same fun _ hi ↦ qT.same _ (.inl (inRange_add hi))
  refine ⟨t', ⟨⟨htop, hpool, ⟨fun l hl i hi ↦ ?_, h.ready.starts.noWrap, fun q hq ↦ ⟨?_, fun b hb hin ↦ ?_⟩⟩, hgT,
    fun q hq ↦ ?_, hpan, henv, hrnd, hit, fun q hq ↦ .inl (h.ready.thread q hq)⟩, fun q hq ↦ ?_, h.cellEq, ⟨hmain.trans h.thr.1, fun hu ↦ ?_⟩, t1, t3, fun q hq ht ↦ ?_⟩, t2⟩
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

/-! ## After a dispatch -/

section
variable [Kraken.Labels] {tb cell : BitVec 64} {off T : Nat} {σs σ σ' : RtState} {ms m m' : MachineData} {M W : BitVec 64 → Prop} {t : Option GPowHdr} {rt : Runtime}
  {p wp : BitVec 64} {sc : Scratches} {l' : Nat → BitVec 64 × Nat}

/-- **The shared memory after a dispatch.** `hown`: the statics and the dispatcher's thread-locals are in no live block; `hW`: the dispatch writes none of the bytes that
`DispStill` names and none of `TABLE`; `hl`: the new lines are of the runtime's memory, unmapped, or of the old lines. -/
theorem VocabSt.dispatched (h : VocabSt tb cell off σs ms σ m.dmem M t) (hn : PoolNames σ tb cell off M m.dmem T p wp sc) (hT : 2 ≤ T)
    (hown : ∀ q, StatByte tb q ∨ OwnThread tb cell off q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q)
    (mv : RtMove W (LineOf sc.lines T) σ m σ' m') (hr : RtAt rt σ' m'.dmem) (ht : SameThreads σ σ')
    (hW : ∀ q, DispStill tb cell m.dmem q ∨ TableMem t q → ¬ W q) (hready : PoolReady σ' T p wp cell { sc with lines := l' } m'.dmem)
    (hpl : PoolPlaces σ' T p wp cell { sc with lines := l' } m'.dmem)
    (hpm : ∀ q, PoolMem p wp T m'.dmem q → PoolMem p wp T m.dmem q ∨ ∃ i, 0 < i ∧ i < T ∧ InRange (σ.thr i) threadBytes q)
    (hl : ∀ q, InLines l' T q → RtMem σ T sc.lines m.dmem q) (hit : ProverAsm.Runtime.WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0) :
    ∃ t', VocabSt tb cell off σs ms σ' m'.dmem (LinesMoved M sc.lines l' T) t' ∧ ∀ q, TableMem t' q ↔ TableMem t q := by
  have hready0 := hn.2.2.1
  have tls := hready0.1.2.2.2.1
  -- a line's bytes are the ready state's, off the tables
  have line : ∀ {i q}, i < T → InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q → M q ∧ ¬ Still tb m.dmem q := fun {i q} hi hq ↦
    hn.2.2.2.2 q (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hq⟩))
  have lineLive : ∀ {i q}, i < T → InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q → lineBlock (sc.lines i) ∈ σ.live := fun {i q} hi hq ↦
    (tls i hi).2.1 (line_ne hq)
  have stat_off : ∀ {q}, StatByte tb q ∨ OwnThread tb cell off q → ∀ b, LineOf sc.lines T b → ¬ InRange b.1 b.2 q := fun hq b ⟨i, hi, _, e⟩ hin ↦ by
    subst e
    exact hown _ hq _ (lineLive hi hin) hin
  have own_mem : ∀ {q}, OwnThread tb cell off q → M q := fun hq ↦ h.ready.thread _ hq
  have still : ∀ q, DispStill tb cell m.dmem q → (M q ∨ StatByte tb q) ∧ ∀ b, LineOf sc.lines T b → ¬ InRange b.1 b.2 q := fun q hq ↦ by
    rcases hq with ⟨l, hl, hq⟩ | hq | hq | hq
    · exact ⟨.inr (.inl ⟨l, hl, hq⟩), stat_off (.inl (.inl ⟨l, hl, hq⟩))⟩
    · exact ⟨.inl (h.ready.tablesMem q hq), fun b ⟨i, hi, _, e⟩ hin ↦ (line hi (e ▸ hin)).2 (.inl hq)⟩
    · exact ⟨.inl (own_mem (.inr (.inl hq))), stat_off (.inr (.inr (.inl hq)))⟩
    · exact ⟨.inl (own_mem (.inr (.inr (.inr hq)))), stat_off (.inr (.inr (.inr (.inr hq))))⟩
  have hq : Quiet σ σ' m.dmem m'.dmem (DispStill tb cell m.dmem) := quiet_of_move mv hr ht fun q hx ↦
    ⟨(h.off q (still q hx).1).1, (h.off q (still q hx).1).2.1, (still q hx).2, hW q (.inl hx)⟩
  have tab_off : ∀ q, TableMem t q → ∀ b, LineOf sc.lines T b → ¬ InRange b.1 b.2 q := fun q hx b ⟨i, hi, _, e⟩ hin ↦
    h.apart q (.inl (line hi (e ▸ hin)).1) hx
  obtain ⟨t', t1, t2, t3⟩ := table_of_quiet h.table h.tableOff (quiet_of_move mv hr ht fun q hx ↦
    ⟨(h.tableOff q hx).1, (h.tableOff q hx).2.1, tab_off q hx, hW q (.inr hx)⟩)
  -- a byte of the program's that is in no line is in no new one
  have new_off : ∀ {q}, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ InLines sc.lines T q → ¬ InLines l' T q := fun h1 h2 h3 hx ↦ by
    rcases hl _ hx with hx | hx | hx
    · exact h2 hx
    · exact isNone_absurd h1 hx
    · exact h3 hx
  have lineOf : ∀ {q}, ¬ InLines sc.lines T q → ∀ b, LineOf sc.lines T b → ¬ InRange b.1 b.2 q := fun hn b ⟨i, hi, _, e⟩ hin ↦ hn ⟨i, hi, e ▸ hin⟩
  have stay : ∀ {q}, M q ∨ StatByte tb q → ¬ InLines sc.lines T q → (m'.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ GotApart q 1 := fun {q} hx hn ↦
    have hs := mv.stay (h.off q hx).1 (h.off q hx).2.1 (lineOf hn)
    ⟨hs.1, hs.2.1, (h.off q hx).2.2⟩
  have statL : ∀ {q}, StatByte tb q → ¬ InLines sc.lines T q := fun hx ⟨i, hi, hin⟩ ↦ hown _ (.inl hx) _ (lineLive hi hin) hin
  have starts : PoolStatics σ' m'.dmem := by
    refine ⟨fun l hl i hi ↦ ?_, h.ready.starts.noWrap, fun q hx ↦ ⟨?_, fun b hb hin ↦ ?_⟩⟩
    · have hx : StatByte tb (addrOf l.1 + BitVec.ofNat 64 i) := .inr (.inl ⟨l, hl, inRange_add hi⟩)
      exact (stay (.inr hx) (statL hx)).1
    · have hx : StatByte tb q := .inr (.inl hx)
      exact (stay (.inr hx) (statL hx)).2.1
    · have hx : StatByte tb q := .inr (.inl hx)
      exact hown q (.inl hx) b ((mv.stay (h.off q (.inr hx)).1 (h.off q (.inr hx)).2.1 (lineOf (statL hx))).2.2.2 b hb hin) hin
  have ready := h.ready.dispatched hn hT hq hready hpl hpm (fun q hx hg ↦ by
    have hM := h.off q (by
      rcases hg with hg | ⟨l, hl, hg⟩ | hg
      · exact .inl (h.ready.tablesMem q hg)
      · exact .inr (.inl ⟨l, hl, hg⟩)
      · exact .inl (h.ready.thread q (.inr (.inr (.inr hg)))))
    exact new_off hM.1 hM.2.1 (fun ⟨i, hi, hy⟩ ↦ (line hi hy).2 hg) hx) (fun q hx ↦ hown q (.inr hx)) starts hit
  refine ⟨t', ⟨ready, fun q hx ↦ ?_, h.cellEq, ⟨(congrFun ht.1 0).trans h.thr.1, fun hu ↦ ?_⟩, t1, t3, fun q hx hy ↦ ?_⟩, t2⟩
  · rcases hx with (⟨hx, hn⟩ | ⟨i, hi, hx⟩) | hx
    · exact stay (.inl hx) hn
    · exact live_off hr ((hready.1.2.2.2.1 i hi).2.1 (line_ne hx)) hx
    · exact stay (.inr hx) (statL hx)
  · obtain ⟨⟨a1, a2⟩, a3⟩ := h.thr.2 hu
    refine ⟨⟨ht.1.trans a1, ht.2.trans a2⟩, fun hn ↦ a3 (WordAt.of_agree hn fun i hi ↦ ?_)⟩
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact (hq.same _ (.inl ⟨(poolLabel, 16), by decide +kernel, inRange_add (by show 8 + i < 16; omega)⟩)).symm
  · have hy := (t2 q).1 hy
    rcases hx with (⟨hx, -⟩ | hx) | hx
    · exact h.apart q (.inl hx) hy
    · exact new_off (h.tableOff q hy).1 (h.tableOff q hy).2.1 (fun ⟨i, hi, hz⟩ ↦ h.apart q (.inl (line hi hz).1) hy) hx
    · exact h.apart q (.inr hx) hy

end

end

#guard_axioms vocab_iff
#guard_axioms VocabSt.setup
#guard_axioms VocabSt.dispatched

end ProverAsm.Contract.Prove.EntryImage
