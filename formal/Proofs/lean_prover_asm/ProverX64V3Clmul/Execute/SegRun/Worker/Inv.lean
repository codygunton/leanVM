module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Ro
public import ProverX64V3Clmul.Execute.WalkMem.RowsMove
public import ProverX64V3Clmul.Hints.DlogUnique

/-!
# The segment worker (x86-64): between two segments

`Between c cc σ' bl d`: segments `lo` to `cc - 1` of the range ran (`SegDone`), each output that is
`Some` owning the blocks `bl c'` (`Heap`); `bounded_dlog`'s `TABLE` in a state its walks reached
from the entry's (`TabNow`), the blocks of the table they built `bl tabIdx`; the runtime at `σ'`
with those blocks live (`Fr.RtNow`); memory as at the entry but in what the runtime may hand out
(`Heapish`), the stack below the entry's RSP, the done segments' writes (`SegW`: their slots and
own cells) and `TABLE`'s memory at the entry (`TabW`).

- `Between.start`: at the entry, with no segment done;
- `Between.read`: a byte the worker reads (`WorkerR`) is as at the entry;
- `TabNow.keep`: `TABLE` stays across writes off the done footprint (`DoneFoot`);
- `done_keepS`: the done segments' results stay across writes off their own footprint
  (`SegFoot`), which leaves `TABLE` out.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun

@[expose] public section

variable {T : Type}

/-- Segment `c'`'s writes outside the frame and the heap: its slot and its own cells. -/
def SegW (c : Call T) (c' : Nat) (q : BitVec 64) : Prop :=
  InRange (SegRun.slot c.E.base c') outBytes q ∨ OwnCells (seg0 c.s c.p c.bs c') c.pg c.n q

/-- The index of the blocks of `TABLE`'s table among the outputs' blocks `bl`: above every
segment's, which are below `2 ^ 64`. -/
def tabIdx : Nat := 2 ^ 64

/-- The blocks of the outputs of segments `lo` to `cc - 1`. -/
def segBlocks (bl : Nat → List Region) (lo cc : Nat) : List Region :=
  (List.range' lo (cc - lo)).flatMap bl

/-- The blocks the worker holds after segments `lo` to `cc - 1`: their outputs' (`segBlocks`) and
those of the table their walks built in `TABLE` (`bl tabIdx`). -/
def doneBlocks (bl : Nat → List Region) (lo cc : Nat) : List Region :=
  segBlocks bl lo cc ++ bl tabIdx

/-- **`TABLE` now**: in the state `tb` (`DlogTableAt`, the runtime at `σ'`), reached from the
entry's `tb0` (`TableStep`), the blocks of the table built since `bl tabIdx` (`tableNew`). -/
def TabNow [Kraken.Labels] (c : Call T) (σ' : RtState) (bl : Nat → List Region)
    (d : MachineData) : Prop :=
  ∃ tb0 tb, Hints.DlogTableAt c.σ c.m0.dmem tb0 ∧ Hints.DlogTableAt σ' d.dmem tb ∧
    Hints.TableStep tb0 tb ∧ bl tabIdx = Hints.tableNew tb0 tb

/-- The cells segment `c'` owns (`Prediction.Owns`, `SegDone`'s), as bytes. -/
def OwnedCells (c : Call T) (c' : Nat) (q : BitVec 64) : Prop :=
  ∃ k, c.p.Owns (c.bs.getD c' 0) (c.bs.getD (c' + 1) 0) k ∧ InRange (cellAddr c.pg k) cellBytes q

/-- **What the done segments' results read**: their slots and owned cells, their outs' blocks, the
shared reads, the kit's read-only data. A write elsewhere keeps them (`done_keepS`). -/
def SegFoot (c : Call T) (cc : Nat) (bl : Nat → List Region) (q : BitVec 64) : Prop :=
  (∃ c', c.lo ≤ c' ∧ c' < cc ∧ (InRange (SegRun.slot c.E.base c') outBytes q ∨ OwnedCells c c' q)) ∨
    InRegions (segBlocks bl c.lo cc) q ∨ c.K.reads q ∨ InRegions c.K.ro q

/-- **What the worker keeps between segments**: the done segments' footprint (`SegFoot`), the
table's blocks (`bl tabIdx`) and `TABLE`'s memory at the entry (`TabW`). A write elsewhere keeps
the done segments and `TABLE` (`Between.keep`). -/
def DoneFoot [Kraken.Labels] (c : Call T) (cc : Nat) (bl : Nat → List Region) (q : BitVec 64) :
    Prop :=
  (∃ c', c.lo ≤ c' ∧ c' < cc ∧ (InRange (SegRun.slot c.E.base c') outBytes q ∨ OwnedCells c c' q)) ∨
    InRegions (doneBlocks bl c.lo cc) q ∨ c.K.reads q ∨ c.TabW q ∨ InRegions c.K.ro q

/-- **Between two segments**: segments `lo` to `cc - 1` done, each `Some` output owning `bl c'`
(`SegRan`); `TABLE` now (`TabNow`); the runtime at `σ'` with their blocks and the table's live;
memory as at the entry but in `Heapish`, the stack below the entry's RSP, the done segments' writes
and `TABLE`'s memory at the entry. -/
structure Between [GPowTable T] [SharedGPowTable T] [Kraken.Labels] (c : Call T) (cc : Nat)
    (σ' : RtState) (bl : Nat → List Region) (d : MachineData) : Prop where
  rt : c.fr.RtNow σ' (doneBlocks bl c.lo cc) d
  kept : Kept c.m0.dmem d.dmem
  frame : SameOutside c.m0.dmem d.dmem fun q =>
    c.fr.Heapish q ∨ scratch c.m0 (c.S + workerFrame) q ∨
      (∃ c', c.lo ≤ c' ∧ c' < cc ∧ SegW c c' q) ∨ c.TabW q
  done : ∀ c', c.lo ≤ c' → c' < cc → SegRanL c.K c.plan c.s c.p c.bs c' c.E.base c.pg (bl c') c.pcs d.dmem
  table : TabNow c σ' bl d
  /-- The outputs' blocks apart from the table's: the walks write the table's. -/
  tabApart : ∀ q, InRegions (segBlocks bl c.lo cc) q → ¬InRegions (bl tabIdx) q
  /-- The outputs' blocks pairwise apart, within an output and between two (`WorkerPost`'s last
  clause). -/
  segDisj : ProverAsm.Statement.TranscriptTier.Disjoint (segBlocks bl c.lo cc)

end

public section

variable {T : Type}

/-- Two blocks of a pairwise apart list, not one, are apart. -/
theorem pw_apart {l : List Region} (h : l.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) {a b : Region}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : Apart a.1 a.2 b.1 b.2 := by
  induction h with
  | nil => cases ha
  | cons hr _ ih =>
    rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · subst h1; exact hr _ h2
    · subst h2; exact Apart.symm' (hr _ h1)
    · exact ih h1 h2

/-- A word whose bytes are unchanged. -/
theorem wordAt_of_same {d d' : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' a n v := by
  refine ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [he i (List.mem_range.mp hi)]

theorem mem_segBlocks {bl : Nat → List Region} {lo cc : Nat} {b : Region} :
    b ∈ segBlocks bl lo cc ↔ ∃ c', lo ≤ c' ∧ c' < cc ∧ b ∈ bl c' := by
  simp only [segBlocks, List.mem_flatMap, List.mem_range'_1]
  constructor
  · rintro ⟨c', ⟨h1, h2⟩, h3⟩; exact ⟨c', h1, by omega, h3⟩
  · rintro ⟨c', h1, h2, h3⟩; exact ⟨c', ⟨h1, by omega⟩, h3⟩

theorem mem_doneBlocks {bl : Nat → List Region} {lo cc : Nat} {b : Region} :
    b ∈ doneBlocks bl lo cc ↔ (∃ c', lo ≤ c' ∧ c' < cc ∧ b ∈ bl c') ∨ b ∈ bl tabIdx := by
  rw [doneBlocks, List.mem_append, mem_segBlocks]

theorem mem_doneBlocks_tab {bl : Nat → List Region} {lo cc : Nat} {b : Region} (h : b ∈ bl tabIdx) :
    b ∈ doneBlocks bl lo cc :=
  mem_doneBlocks.mpr (.inr h)

theorem doneBlocks_self (bl : Nat → List Region) (lo : Nat) : doneBlocks bl lo lo = bl tabIdx := by
  simp [doneBlocks, segBlocks]

/-- A segment of the range is not `tabIdx`. -/
theorem ne_tabIdx {c : Call T} {c' : Nat} (h : c' < c.hi) : c' ≠ tabIdx := by
  have := (reg c.m0 .rdx).isLt
  unfold tabIdx Call.hi at *
  omega

/-- The range's end is at most `tabIdx`. -/
theorem hi_le_tabIdx {c : Call T} : c.hi ≤ tabIdx := by
  have := (reg c.m0 .rdx).isLt
  unfold tabIdx Call.hi at *
  omega

/-- Two steps of `TABLE` are one. -/
theorem tableStep_trans {tb0 tb tb' : Option Hints.GPowHdr} (h1 : Hints.TableStep tb0 tb)
    (h2 : Hints.TableStep tb tb') : Hints.TableStep tb0 tb' := fun hs ↦ by
  rw [h2 (by rw [h1 hs]; exact hs), h1 hs]

/-- The table's blocks two steps built are those one step built. -/
theorem tableNew_trans {tb0 tb tb' : Option Hints.GPowHdr} (h1 : Hints.TableStep tb0 tb)
    (h2 : Hints.TableStep tb tb') :
    Hints.tableNew tb0 tb ++ Hints.tableNew tb tb' = Hints.tableNew tb0 tb' := by
  cases tb0 with
  | some g0 =>
    obtain rfl : tb = some g0 := h1 rfl
    obtain rfl : tb' = some g0 := h2 rfl
    rfl
  | none =>
    cases tb with
    | none => rfl
    | some g =>
      obtain rfl : tb' = some g := h2 rfl
      simp [Hints.tableNew]

/-- The table's blocks grown by `tn`. -/
def tabGrow (bl : Nat → List Region) (tn : List Region) : Nat → List Region :=
  Function.update bl tabIdx (bl tabIdx ++ tn)

theorem tabGrow_tab {bl : Nat → List Region} {tn : List Region} :
    tabGrow bl tn tabIdx = bl tabIdx ++ tn := by
  simp [tabGrow]

theorem tabGrow_ne {bl : Nat → List Region} {tn : List Region} {c' : Nat} (h : c' ≠ tabIdx) :
    tabGrow bl tn c' = bl c' := by
  simp [tabGrow, h]

/-- The segments' blocks are not the table's. -/
theorem segBlocks_tabGrow {bl : Nat → List Region} {tn : List Region} {lo cc : Nat}
    (hcc : cc ≤ tabIdx) : segBlocks (tabGrow bl tn) lo cc = segBlocks bl lo cc := by
  unfold segBlocks
  refine List.flatMap_congr fun c' hc' ↦ tabGrow_ne ?_
  rw [List.mem_range'_1] at hc'
  omega

theorem mem_doneBlocks_tabGrow {bl : Nat → List Region} {tn : List Region} {lo cc : Nat}
    (hcc : cc ≤ tabIdx) {b : Region} :
    b ∈ doneBlocks (tabGrow bl tn) lo cc ↔ b ∈ doneBlocks bl lo cc ∨ b ∈ tn := by
  rw [doneBlocks, doneBlocks, segBlocks_tabGrow hcc, tabGrow_tab]
  simp only [List.mem_append, or_assoc]

/-- The done segments' footprint is the worker's. -/
theorem SegFoot.done [Kraken.Labels] {c : Call T} {cc : Nat} {bl : Nat → List Region}
    {q : BitVec 64} (h : SegFoot c cc bl q) : DoneFoot c cc bl q := by
  rcases h with h | ⟨b, hb, hin⟩ | h | h
  · exact .inl h
  · exact .inr (.inl ⟨b, List.mem_append_left _ hb, hin⟩)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr h)))

variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

omit [GPowTable T] [SharedGPowTable T] [Kraken.Labels] in
/-- A segment's writes are the worker's. -/
theorem segW_workerW {c' : Nat} (h1 : c.lo ≤ c') (h2 : c' < c.hi) {q : BitVec 64}
    (h : SegW c c' q) : WorkerW c.s c.p c.bs c.E.base c.lo c.hi c.pg c.n q := by
  rcases h with h | h
  · exact .inl ⟨c', h1, h2, h⟩
  · exact .inr ⟨c', h1, h2, h⟩

omit [GPowTable T] [SharedGPowTable T] in
/-- **`TABLE`'s memory now** (`TableMem` of its state) is in the worker's footprint. -/
theorem TabNow.foot {cc : Nat} {bl : Nat → List Region}
    {tb0 tb : Option Hints.GPowHdr} (h0 : Hints.DlogTableAt c.σ c.m0.dmem tb0)
    (hst : Hints.TableStep tb0 tb) (hnew : bl tabIdx = Hints.tableNew tb0 tb) {q : BitVec 64}
    (hq : Hints.TableMem tb q) : DoneFoot c cc bl q := by
  rcases hq with hin | ⟨g, rfl, b, hb, hin⟩
  · exact .inr (.inr (.inr (.inl ⟨tb0, h0, .inl hin⟩)))
  · cases tb0 with
    | none =>
      exact .inr (.inl ⟨b, mem_doneBlocks_tab (by rw [hnew]; exact hb), hin⟩)
    | some g0 =>
      obtain rfl : g = g0 := Option.some.inj (hst rfl)
      exact .inr (.inr (.inr (.inl ⟨some g, h0, .inr ⟨g, rfl, b, hb, hin⟩⟩)))

omit [GPowTable T] [SharedGPowTable T] in
/-- **`TABLE` stays** across writes off the worker's footprint (`DoneFoot`), the runtime then at
`σ''` with the done blocks live. -/
theorem TabNow.keep {cc : Nat} {σ' σ'' : RtState} {bl : Nat → List Region} {xb : List Region}
    {d d' : MachineData} (h : TabNow c σ' bl d)
    (hrt : c.fr.RtNow σ'' (xb ++ doneBlocks bl c.lo cc) d') (hk : Kept d.dmem d'.dmem)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ q, R q → ¬DoneFoot c cc bl q) : TabNow c σ'' bl d' := by
  obtain ⟨tb0, tb, h0, h1, hst, hnew⟩ := h
  have h1' : Hints.DlogTableAt σ' d'.dmem tb :=
    Hints.DlogTableAt.of_agree h1 hk fun p hp ↦ hs p fun hr ↦ hR p hr (TabNow.foot h0 hst hnew hp)
  have hno : ProverAsm.Statement.TranscriptTier.NotOwned σ''
      [(addrOf Hints.tableLabel, Hints.tableBytes)] := by
    rintro p ⟨r, hr, hin⟩ ho
    rw [List.mem_singleton.mp hr] at hin
    obtain ⟨hm, -, hno, -, -⟩ := h0
    rcases hrt.own p ho with ho0 | hu
    · exact hno p ⟨_, List.mem_singleton_self _, hin⟩ ho0
    · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
      have hm' := hm i hi
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at hm'
      cases hm'
  have hlive : ∀ g, tb = some g → ∀ b ∈ g.blocks ProverAsm.Model.Hints.babyTable, b ∈ σ''.live := by
    intro g hg b hb
    refine (hrt.live b).mpr ?_
    cases tb0 with
    | none =>
      exact .inl (List.mem_append_right _ (mem_doneBlocks_tab (by rw [hnew, hg]; exact hb)))
    | some g0 =>
      obtain rfl : g = g0 := Option.some.inj (hg.symm.trans (hst rfl))
      obtain ⟨-, -, -, -, -, -, -, hbl, -⟩ := h0
      exact .inr (hbl b hb).1
  refine ⟨tb0, tb, h0, ?_, hst, hnew⟩
  obtain ⟨hm, hnw, -, hgot, hw⟩ := h1'
  refine ⟨hm, hnw, hno, hgot, ?_⟩
  cases tb with
  | none => exact hw
  | some g =>
    obtain ⟨hw0, hg, hgi, hbl, hdj, hco⟩ := hw
    exact ⟨hw0, hg, hgi, fun b hb ↦ ⟨hlive g rfl b hb, (hbl b hb).2⟩, hdj, hco⟩

omit [GPowTable T] [SharedGPowTable T] in
/-- `TabNow` reads `bl` at `tabIdx` only. -/
theorem TabNow.congr {σ' : RtState} {bl bl' : Nat → List Region} {d : MachineData}
    (h : TabNow c σ' bl d) (e : bl' tabIdx = bl tabIdx) : TabNow c σ' bl' d :=
  let ⟨tb0, tb, h0, h1, hst, hnew⟩ := h
  ⟨tb0, tb, h0, h1, hst, e.trans hnew⟩

omit [GPowTable T] [SharedGPowTable T] in
/-- **The worker's footprint after the table grew by `tn`**: the old one, or a byte of `tn`. -/
theorem DoneFoot.tabGrow {cc : Nat} (hcc : cc ≤ tabIdx) {bl : Nat → List Region}
    {tn : List Region} {q : BitVec 64} (h : DoneFoot c cc (tabGrow bl tn) q) :
    DoneFoot c cc bl q ∨ InRegions tn q := by
  rcases h with h | ⟨b, hb, hin⟩ | h
  · exact .inl (.inl h)
  · rcases (mem_doneBlocks_tabGrow hcc).mp hb with hb | hb
    · exact .inl (.inr (.inl ⟨b, hb, hin⟩))
    · exact .inr ⟨b, hb, hin⟩
  · exact .inl (.inr (.inr h))

/-- **At the entry**, no segment done. -/
theorem Between.start (he : c.Entry) : Between c c.lo c.σ (fun _ ↦ []) c.m0 where
  rt := by rw [doneBlocks_self]; exact he.ok.rtNow
  kept := Kept.refl _
  frame := SameOutside.refl _ _
  done _ h1 h2 := absurd h2 (by omega)
  tabApart _ h := by
    obtain ⟨b, hb, -⟩ := h
    simp [segBlocks] at hb
  segDisj := by
    have e : segBlocks (fun _ ↦ []) c.lo c.lo = [] := by simp [segBlocks]
    rw [e]
    exact ⟨fun _ h ↦ (List.not_mem_nil h).elim, List.Pairwise.nil⟩
  table := by
    obtain ⟨tb0, h0, -⟩ := he.table
    exact ⟨tb0, tb0, h0, h0, fun _ ↦ rfl, by cases tb0 <;> rfl⟩

/-- **A byte the worker reads is as at the entry.** -/
theorem Between.read (he : c.Entry) {cc : Nat} (hcc : cc ≤ max c.lo c.hi) {σ' : RtState}
    {bl : Nat → List Region} {d : MachineData} (hb : Between c cc σ' bl d) {q : BitVec 64}
    (hq : WorkerR c.K c.s c.p c.bs c.E c.hc c.hd c.ha c.hp c.hs c.lo c.hi c.pg c.n q) :
    d.dmem.get? q = c.m0.dmem.get? q := by
  obtain ⟨hmap, hown, hscr⟩ := he.rOk q hq
  refine hb.frame q fun h => ?_
  rcases h with (h | h) | h | ⟨c', h1, h2, h⟩ | h
  · exact hown h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hmap
    cases hmap
  · refine hscr ?_
    unfold scratch at h
    unfold scratchRet InRange at *
    omega
  · exact (he.wOk q (segW_workerW h1 (by omega) h)).1 hq
  · exact he.read_notTab hq h

omit [GPowTable T] [SharedGPowTable T] [Kraken.Labels] in
/-- A cell whose bytes are unchanged. -/
theorem cellAt_of_same {d d' : DataMem} {a : BitVec 64} {x : ProverAsm.Model.Execute.Cell}
    (h : CellAt d a x) (he : ∀ i < cellBytes, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    CellAt d' a x := by
  have w : ∀ (o n v : Nat), o + n ≤ cellBytes → WordAt d (a + BitVec.ofNat 64 o) n v →
      WordAt d' (a + BitVec.ofNat 64 o) n v := fun o n v ho hw ↦ by
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [addr_add, he _ (by omega), ← addr_add]; exact hw.1 i hi
    · rw [← hw.2]
      unfold wordOf
      congr 1
      exact List.map_congr_left fun i hi ↦ by
        rw [addr_add, he _ (by have := List.mem_range.mp hi; omega), ← addr_add]
  have z : ∀ (n v : Nat), WordAt d a n v → WordAt d (a + BitVec.ofNat 64 0) n v := fun _ _ h ↦ by
    rwa [BitVec.add_zero]
  have z' : ∀ (n v : Nat), WordAt d' (a + BitVec.ofNat 64 0) n v → WordAt d' a n v := fun _ _ h ↦ by
    rwa [BitVec.add_zero] at h
  exact ⟨z' _ _ (w 0 8 _ (by decide) (z _ _ h.c0)), w 8 8 _ (by decide) h.c1, w 16 8 _ (by decide) h.c2,
    w 24 4 _ (by decide) h.count, w 28 1 _ (by decide) h.state⟩

omit [Kraken.Labels] in
/-- **The done segments' results stay** under writes off their footprint (`SegFoot`). -/
theorem done_keepS {cc : Nat} {bl : Nat → List Region} {d d' : MachineData}
    (hdone : ∀ c', c.lo ≤ c' → c' < cc →
      SegRanL c.K c.plan c.s c.p c.bs c' c.E.base c.pg (bl c') c.pcs d.dmem)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ q, R q → ¬SegFoot c cc bl q) :
    ∀ c', c.lo ≤ c' → c' < cc → SegRanL c.K c.plan c.s c.p c.bs c' c.E.base c.pg (bl c') c.pcs d'.dmem := by
  intro c' h1 h2
  have eq : ∀ q, SegFoot c cc bl q → d'.dmem.get? q = d.dmem.get? q := fun q hq ↦
    hs q fun h ↦ hR q h hq
  have sl : ∀ q, InRange (SegRun.slot c.E.base c') outBytes q → d'.dmem.get? q = d.dmem.get? q :=
    fun q hq ↦ eq q (.inl ⟨c', h1, h2, .inl hq⟩)
  have blk : ∀ q, InRegions (bl c') q → d'.dmem.get? q = d.dmem.get? q := fun q ⟨b, hb', hq⟩ ↦
    eq q (.inr (.inl ⟨b, mem_segBlocks.mpr ⟨c', h1, h2, hb'⟩, hq⟩))
  obtain ⟨⟨r, hw, hsl, hcells, hheap, hnone, hpos, hown, hrows⟩, hlen⟩ := hdone c' h1 h2
  have sl8 : ∀ {o n v : Nat}, o + n ≤ outBytes → WordAt d.dmem (SegRun.slot c.E.base c' + BitVec.ofNat 64 o) n v →
      WordAt d'.dmem (SegRun.slot c.E.base c' + BitVec.ofNat 64 o) n v := fun ho hw ↦
    wordAt_of_same hw fun i hi ↦ by rw [addr_add]; exact sl _ (inRange_of_lt _ (by omega))
  refine ⟨⟨r, hw, ?_, fun x g hxg k hk ↦ cellAt_of_same (hcells x g hxg k hk) fun i hi ↦
      eq _ (.inl ⟨c', h1, h2, .inr ⟨k, hk, inRange_of_lt _ hi⟩⟩), fun g hg ↦ ⟨?_, ?_⟩, hnone, hpos,
    fun k hk ↦ (hown k hk).imp fun _ hy ↦ cellAt_of_same hy fun i hi ↦
      eq _ (.inl ⟨c', h1, h2, .inr ⟨k, hk, inRange_of_lt _ hi⟩⟩), fun g hg ↦ ?_⟩, fun hne ↦ ?_⟩
  · revert hheap hsl
    generalize (ProverAsm.Model.Segments.segOut (ProverAsm.Model.Segments.segMachine c.plan) r).map
      (·.2) = o
    intro hsl hheap
    match o, hsl with
    | none, hsl => exact wordAt_of_same hsl fun i hi ↦ sl _ (inRange_of_lt _ (by
        simp only [outBytes]; omega))
    | some g, ⟨x, hx⟩ =>
      refine ⟨x, c.K.out_frame _ _ _ x g (bl c') (hheap g rfl).1 hx (fun p hp ↦ ?_)
        fun p hp ↦ eq p (.inr (.inr (.inr hp)))⟩
      rcases hp with hp | hp | hp
      · exact sl p hp
      · exact blk p hp
      · exact eq p (.inr (.inr (.inl hp)))
  · refine c.K.heap_move _ _ _ _ _ _ _ _ _ _ _ _ (hheap g hg).1 (fun i hi ↦ sl _ ?_)
      (fun i hi ↦ sl _ ?_) (fun i hi ↦ sl _ ?_) blk fun p hp ↦ eq p (.inr (.inr (.inr hp)))
    · exact inRange_of_lt _ (by simp only [runBytes, outBytes] at hi ⊢; omega)
    · rw [addr_add]; exact inRange_of_lt _ (by simp only [segBytes, outBytes] at hi ⊢; omega)
    · rw [addr_add]; exact inRange_of_lt _ (by simp only [outBytes] at hi ⊢; omega)
  · obtain ⟨v, hv, hlt⟩ := (hheap g hg).2
    exact ⟨v, wordAt_of_same hv fun i hi ↦ sl _ (inRange_of_lt _ (by
      simp only [outBytes]; omega)), hlt⟩
  · refine (hrows g hg).move (fun i hi ↦ ?_) blk
    rw [addr_add]
    exact sl _ (inRange_of_lt _ (by simp only [outBytes]; omega))
  · refine sl8 (o := 40) (by decide) (hlen fun h ↦ hne ?_)
    have := sl8 (o := 0) (n := 8) (by decide) (by rw [BitVec.add_zero]; exact h)
    rwa [BitVec.add_zero] at this

/-- **The done segments' results stay** under writes off the worker's footprint (`DoneFoot`). -/
theorem done_keep {cc : Nat} {bl : Nat → List Region} {d d' : MachineData}
    (hdone : ∀ c', c.lo ≤ c' → c' < cc →
      SegRanL c.K c.plan c.s c.p c.bs c' c.E.base c.pg (bl c') c.pcs d.dmem)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ q, R q → ¬DoneFoot c cc bl q) :
    ∀ c', c.lo ≤ c' → c' < cc → SegRanL c.K c.plan c.s c.p c.bs c' c.E.base c.pg (bl c') c.pcs d'.dmem :=
  done_keepS hdone hs fun q hq hf ↦ hR q hq hf.done

/-- **The done segments' results stay**, for `Between`. -/
theorem Between.keep_done {cc : Nat} {σ' : RtState} {bl : Nat → List Region} {d d' : MachineData}
    (hb : Between c cc σ' bl d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ q, R q → ¬DoneFoot c cc bl q) :
    ∀ c', c.lo ≤ c' → c' < cc → SegRanL c.K c.plan c.s c.p c.bs c' c.E.base c.pg (bl c') c.pcs d'.dmem :=
  done_keep hb.done hs hR

omit [GPowTable T] [SharedGPowTable T] in
/-- **A cell a segment owns is one of its own cells in the pages.** -/
theorem owned_own (he : c.Entry) {c' : Nat} (h1 : c.lo ≤ c') (h2 : c' < c.hi) {q : BitVec 64}
    (h : OwnedCells c c' q) : OwnCells (seg0 c.s c.p c.bs c') c.pg c.n q := by
  obtain ⟨k, hk, hq⟩ := h
  refine ⟨k, he.owned c' h1 h2 k hk, ?_, hq⟩
  simp only [SegRun.segOwn, seg0, ProverAsm.Model.Segments.segInit,
    ProverAsm.Model.Segments.inRange, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
  exact hk

omit [GPowTable T] [SharedGPowTable T] in
/-- A byte on the worker's stack is none of what it reads, writes outside its frame, or what the
runtime may hand out. -/
theorem stack_apart (he : c.Entry) {q : BitVec 64} (hq : scratchRet c.m0 (c.S + workerFrame) q) :
    ¬c.W q ∧ ¬WorkerR c.K c.s c.p c.bs c.E c.hc c.hd c.ha c.hp c.hs c.lo c.hi c.pg c.n q ∧
      ¬c.fr.Heapish q :=
  ⟨fun hw ↦ (he.wOk q hw).2.2 hq, fun hr ↦ (he.rOk q hr).2.2 hq,
    fun hh ↦ he.ok.not_scratchRet_of_heapish hh hq⟩

/-- **A byte on the worker's stack is off the done segments' footprint.** -/
theorem Between.stack_foot (he : c.Entry) {cc : Nat} (hcc : cc ≤ max c.lo c.hi) {σ' : RtState}
    {bl : Nat → List Region} {d : MachineData} (hb : Between c cc σ' bl d) {q : BitVec 64}
    (hq : scratchRet c.m0 (c.S + workerFrame) q) : ¬DoneFoot c cc bl q := by
  obtain ⟨hw, hr, hh⟩ := stack_apart he hq
  rintro (⟨c', h1, h2, hs | ho⟩ | ⟨b, hbm, hin⟩ | hk | hk | hk)
  · exact hw (.inl ⟨c', h1, by omega, hs⟩)
  · exact hw (.inr ⟨c', h1, by omega, owned_own he h1 (by omega) ho⟩)
  · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
    exact hh (hb.rt.heapish hbm i hi)
  · exact hr (.inr (.inl hk))
  · exact (he.tabW hk).2.2.1 hq
  · exact (kitRo_safe he hk).2.2.1 hq

/-- **Between, after writes** the runtime allows (`ByteSafe`), off the done segments' footprint, into
what the runtime may hand out or the stack below the entry's RSP. -/
theorem Between.keep {cc : Nat} {σ' : RtState} {bl : Nat → List Region} {d d' : MachineData}
    (hb : Between c cc σ' bl d) (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hsafe : ∀ q, R q → ByteSafe σ' q)
    (hfoot : ∀ q, R q → ¬DoneFoot c cc bl q)
    (hR : ∀ q, R q → c.fr.Heapish q ∨ scratch c.m0 (c.S + workerFrame) q)
    (hRm : ∀ q, R q → (d.dmem.get? q).isSome) :
    Between c cc σ' bl d' where
  rt := hb.rt.keep hs hk hsafe hRm
  kept := hb.kept.trans hk
  frame := (hb.frame.trans hs).mono fun q h ↦ by
    rcases h with h | h
    · exact h
    · rcases hR q h with h | h
      · exact .inl h
      · exact .inr (.inl h)
  done := hb.keep_done hs hfoot
  table := hb.table.keep (xb := []) (hb.rt.keep hs hk hsafe hRm) hk hs hfoot
  tabApart := hb.tabApart
  segDisj := hb.segDisj

end

end ProverX64V3Clmul.Execute.SegRun.Worker
