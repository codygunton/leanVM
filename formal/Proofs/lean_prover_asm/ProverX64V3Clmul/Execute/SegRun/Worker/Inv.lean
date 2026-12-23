module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Call

/-!
# The segment worker (x86-64): between two segments

`Between c cc σ' bl d`: segments `lo` to `cc - 1` of the range ran (`SegDone`), each output that is
`Some` owning the blocks `bl c'` (`Heap`); the runtime at `σ'` with those blocks live
(`Fr.RtNow`); memory as at the entry but in what the runtime may hand out (`Heapish`), the stack
below the entry's RSP, and the done segments' writes (`SegW`: their slots and own cells).

- `Between.start`: at the entry, with no segment done;
- `Between.read`: a byte the worker reads (`WorkerR`) is as at the entry;
- `Between.post`: after the last segment, a return as `WorkerPost` says.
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

/-- The blocks of the outputs of segments `lo` to `cc - 1`. -/
def doneBlocks (bl : Nat → List Region) (lo cc : Nat) : List Region :=
  (List.range' lo (cc - lo)).flatMap bl

/-- The cells segment `c'` owns (`Prediction.Owns`, `SegDone`'s), as bytes. -/
def OwnedCells (c : Call T) (c' : Nat) (q : BitVec 64) : Prop :=
  ∃ k, c.p.Owns (c.bs.getD c' 0) (c.bs.getD (c' + 1) 0) k ∧ InRange (cellAddr c.pg k) cellBytes q

/-- **What the done segments' results read**: their slots and owned cells, their outs' blocks, the
shared reads. A write elsewhere keeps them (`Between.keep`). -/
def DoneFoot (c : Call T) (cc : Nat) (bl : Nat → List Region) (q : BitVec 64) : Prop :=
  (∃ c', c.lo ≤ c' ∧ c' < cc ∧ (InRange (SegRun.slot c.E.base c') outBytes q ∨ OwnedCells c c' q)) ∨
    InRegions (doneBlocks bl c.lo cc) q ∨ c.K.reads q

/-- **Between two segments**: segments `lo` to `cc - 1` done, each `Some` output owning `bl c'`
(`SegRan`); the runtime at `σ'` with their blocks live; memory as at the entry but in `Heapish`, the
stack below the entry's RSP and the done segments' writes. -/
structure Between [GPowTable T] [SharedGPowTable T] [Kraken.Labels] (c : Call T) (cc : Nat)
    (σ' : RtState) (bl : Nat → List Region) (d : MachineData) : Prop where
  rt : c.fr.RtNow σ' (doneBlocks bl c.lo cc) d
  kept : Kept c.m0.dmem d.dmem
  frame : SameOutside c.m0.dmem d.dmem fun q =>
    c.fr.Heapish q ∨ scratch c.m0 (c.S + workerFrame) q ∨ ∃ c', c.lo ≤ c' ∧ c' < cc ∧ SegW c c' q
  done : ∀ c', c.lo ≤ c' → c' < cc → SegRan c.K c.plan c.s c.p c.bs c' c.E.base c.pg (bl c') d.dmem

end

public section

variable {T : Type}

/-- A word whose bytes are unchanged. -/
theorem wordAt_of_same {d d' : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' a n v := by
  refine ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [he i (List.mem_range.mp hi)]

theorem mem_doneBlocks {bl : Nat → List Region} {lo cc : Nat} {b : Region} :
    b ∈ doneBlocks bl lo cc ↔ ∃ c', lo ≤ c' ∧ c' < cc ∧ b ∈ bl c' := by
  simp only [doneBlocks, List.mem_flatMap, List.mem_range'_1]
  constructor
  · rintro ⟨c', ⟨h1, h2⟩, h3⟩; exact ⟨c', h1, by omega, h3⟩
  · rintro ⟨c', h1, h2, h3⟩; exact ⟨c', ⟨h1, by omega⟩, h3⟩

theorem doneBlocks_self (bl : Nat → List Region) (lo : Nat) : doneBlocks bl lo lo = [] := by
  simp [doneBlocks]

variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

omit [GPowTable T] [SharedGPowTable T] [Kraken.Labels] in
/-- A segment's writes are the worker's. -/
theorem segW_workerW {c' : Nat} (h1 : c.lo ≤ c') (h2 : c' < c.hi) {q : BitVec 64}
    (h : SegW c c' q) : WorkerW c.s c.p c.bs c.E.base c.lo c.hi c.pg c.n q := by
  rcases h with h | h
  · exact .inl ⟨c', h1, h2, h⟩
  · exact .inr ⟨c', h1, h2, h⟩

/-- **At the entry**, no segment done. -/
theorem Between.start (he : c.Entry) : Between c c.lo c.σ (fun _ ↦ []) c.m0 where
  rt := by rw [doneBlocks_self]; exact he.ok.rtNow
  kept := Kept.refl _
  frame := SameOutside.refl _ _
  done _ h1 h2 := absurd h2 (by omega)

/-- **A byte the worker reads is as at the entry.** -/
theorem Between.read (he : c.Entry) {cc : Nat} (hcc : cc ≤ max c.lo c.hi) {σ' : RtState}
    {bl : Nat → List Region} {d : MachineData} (hb : Between c cc σ' bl d) {q : BitVec 64}
    (hq : WorkerR c.K c.s c.p c.bs c.E c.hc c.hd c.ha c.hp c.hs c.lo c.hi c.pg c.n q) :
    d.dmem.get? q = c.m0.dmem.get? q := by
  obtain ⟨hmap, hown, hscr⟩ := he.rOk q hq
  refine hb.frame q fun h => ?_
  rcases h with (h | h) | h | ⟨c', h1, h2, h⟩
  · exact hown h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hmap
    cases hmap
  · refine hscr ?_
    unfold scratch at h
    unfold scratchRet InRange at *
    omega
  · exact (he.wOk q (segW_workerW h1 (by omega) h)).1 hq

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
/-- **The done segments' results stay** under writes off their footprint (`DoneFoot`). -/
theorem done_keep {cc : Nat} {bl : Nat → List Region} {d d' : MachineData}
    (hdone : ∀ c', c.lo ≤ c' → c' < cc →
      SegRan c.K c.plan c.s c.p c.bs c' c.E.base c.pg (bl c') d.dmem)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ q, R q → ¬DoneFoot c cc bl q) :
    ∀ c', c.lo ≤ c' → c' < cc → SegRan c.K c.plan c.s c.p c.bs c' c.E.base c.pg (bl c') d'.dmem := by
  intro c' h1 h2
  have eq : ∀ q, DoneFoot c cc bl q → d'.dmem.get? q = d.dmem.get? q := fun q hq ↦
    hs q fun h ↦ hR q h hq
  have sl : ∀ q, InRange (SegRun.slot c.E.base c') outBytes q → d'.dmem.get? q = d.dmem.get? q :=
    fun q hq ↦ eq q (.inl ⟨c', h1, h2, .inl hq⟩)
  have blk : ∀ q, InRegions (bl c') q → d'.dmem.get? q = d.dmem.get? q := fun q ⟨b, hb', hq⟩ ↦
    eq q (.inr (.inl ⟨b, mem_doneBlocks.mpr ⟨c', h1, h2, hb'⟩, hq⟩))
  obtain ⟨r, hw, hsl, hcells, hheap, hnone, hpos⟩ := hdone c' h1 h2
  refine ⟨r, hw, ?_, fun x g hxg k hk ↦ cellAt_of_same (hcells x g hxg k hk) fun i hi ↦
      eq _ (.inl ⟨c', h1, h2, .inr ⟨k, hk, inRange_of_lt _ hi⟩⟩), fun g hg ↦ ⟨?_, ?_⟩, hnone, hpos⟩
  · revert hheap hsl
    generalize (ProverAsm.Model.Segments.segOut (ProverAsm.Model.Segments.segMachine c.plan) r).map
      (·.2) = o
    intro hsl hheap
    match o, hsl with
    | none, hsl => exact wordAt_of_same hsl fun i hi ↦ sl _ (inRange_of_lt _ (by
        simp only [outBytes]; omega))
    | some g, ⟨x, hx⟩ =>
      exact ⟨x, c.K.out_frame _ _ _ x g (bl c') (hheap g rfl).1 hx fun p hp ↦ by
        rcases hp with hp | hp | hp
        · exact sl p hp
        · exact blk p hp
        · exact eq p (.inr (.inr hp))⟩
  · refine c.K.heap_move _ _ _ _ _ _ _ _ _ _ _ _ (hheap g hg).1 (fun i hi ↦ sl _ ?_)
      (fun i hi ↦ sl _ ?_) (fun i hi ↦ sl _ ?_) blk
    · exact inRange_of_lt _ (by simp only [runBytes, outBytes] at hi ⊢; omega)
    · rw [addr_add]; exact inRange_of_lt _ (by simp only [segBytes, outBytes] at hi ⊢; omega)
    · rw [addr_add]; exact inRange_of_lt _ (by simp only [outBytes] at hi ⊢; omega)
  · obtain ⟨v, hv, hlt⟩ := (hheap g hg).2
    exact ⟨v, wordAt_of_same hv fun i hi ↦ sl _ (inRange_of_lt _ (by
      simp only [outBytes]; omega)), hlt⟩

/-- **The done segments' results stay**, for `Between`. -/
theorem Between.keep_done {cc : Nat} {σ' : RtState} {bl : Nat → List Region} {d d' : MachineData}
    (hb : Between c cc σ' bl d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ q, R q → ¬DoneFoot c cc bl q) :
    ∀ c', c.lo ≤ c' → c' < cc → SegRan c.K c.plan c.s c.p c.bs c' c.E.base c.pg (bl c') d'.dmem :=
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
  ⟨fun hw ↦ (he.wOk q hw).2.2.1 hq, fun hr ↦ (he.rOk q hr).2.2 hq,
    fun hh ↦ he.ok.not_scratchRet_of_heapish hh hq⟩

/-- **A byte on the worker's stack is off the done segments' footprint.** -/
theorem Between.stack_foot (he : c.Entry) {cc : Nat} (hcc : cc ≤ max c.lo c.hi) {σ' : RtState}
    {bl : Nat → List Region} {d : MachineData} (hb : Between c cc σ' bl d) {q : BitVec 64}
    (hq : scratchRet c.m0 (c.S + workerFrame) q) : ¬DoneFoot c cc bl q := by
  obtain ⟨hw, hr, hh⟩ := stack_apart he hq
  rintro (⟨c', h1, h2, hs | ho⟩ | ⟨b, hbm, hin⟩ | hk)
  · exact hw (.inl ⟨c', h1, by omega, hs⟩)
  · exact hw (.inr ⟨c', h1, by omega, owned_own he h1 (by omega) ho⟩)
  · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
    exact hh (hb.rt.heapish hbm i hi)
  · exact hr (.inr (.inl hk))

/-- **Between, after writes** the runtime allows (`Safe`), off the done segments' footprint, into
what the runtime may hand out or the stack below the entry's RSP. -/
theorem Between.keep {cc : Nat} {σ' : RtState} {bl : Nat → List Region} {d d' : MachineData}
    (hb : Between c cc σ' bl d) (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hsafe : ∀ q, R q → Safe σ' q)
    (hfoot : ∀ q, R q → ¬DoneFoot c cc bl q)
    (hR : ∀ q, R q → c.fr.Heapish q ∨ scratch c.m0 (c.S + workerFrame) q) :
    Between c cc σ' bl d' where
  rt := hb.rt.keep hs hk hsafe
  kept := hb.kept.trans hk
  frame := (hb.frame.trans hs).mono fun q h ↦ by
    rcases h with h | h
    · exact h
    · rcases hR q h with h | h
      · exact .inl h
      · exact .inr (.inl h)
  done := hb.keep_done hs hfoot

end

end ProverX64V3Clmul.Execute.SegRun.Worker
