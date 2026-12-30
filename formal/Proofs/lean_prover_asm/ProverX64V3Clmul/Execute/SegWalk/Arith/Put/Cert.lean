module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Kit
public import ProverX64V3Clmul.Execute.SegWalk.Ranges
public import ProverX64V3Clmul.Execute.SegWalk.RunCallees

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `put` under a run: the cuts' regions

Each cut of an inlined `put` is within the bytes of the run `ρ`: the frame and the segment (`cut0`); the page's slot, which the code only reads (`cut_pg`); the
slot's cell, own or in the overlay (`cut_cell`); the new event (`cut_ev`). `s1_ranges` to `s3_ranges`: the machine's ranges along the cuts.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

theorem s0_ranges (X : PCtx) : SegMem.SameRanges X.s (s0 X) := SegMem.ensure_ranges _ _

theorem s1_ranges (X : PCtx) : SegMem.SameRanges X.s (s1 X) := (s0_ranges X).trans (SegMem.slot_ranges (s0 X) X.t)

theorem s2_ranges (X : PCtx) : SegMem.SameRanges X.s (s2 X) := (s1_ranges X).trans (SegMem.setSlot_ranges _ _ _)

theorem s3_ranges (X : PCtx) : SegMem.SameRanges X.s (s3 X) := by
  unfold s3
  split
  · exact s2_ranges X
  · exact (s2_ranges X).trans (SegMem.event_ranges _ _)

/-- The stored cell pushes no event. -/
theorem s2_events {X : PCtx} : (s2 X).seg.events.size = X.s.seg.events.size :=
  congrArg Array.size (((ProverAsm.Model.Segments.SegMem.setSlot_rest (s1 X) X.t (newCell X)).2.2.2.1).trans (ProverAsm.Model.Segments.SegMem.slot_events (s0 X) X.t))

/-- The machine before `spread` has the room that the machine before the `put` has. -/
theorem s3_room [Kraken.Labels] {ρ : RunCfg} {X : PCtx} (hr : Room ρ X.s 1 1) (hc : X.t < 2 ^ 28) (hw : (cx X).state ≠ .written) : Room ρ (s3 X) 1 1 :=
  hr.uses (ProverAsm.Model.Segments.Uses.stored X.s hc X.v hw)

variable [Host] {ρ : RunCfg} {X : PCtx} {B : Cut2} {g : Nat → BitVec 64}

/-- **A cut of the piece is within the run's bytes**: region `2 + j` is `rest[j]`, which the run may read, and write unless the cut reads it only. -/
theorem cut_in (hR : ρ.Ok) (hI : HIn ρ (pctx X)) {rest : List (Nat × Nat)} (hrs : B.rs = rs ++ rest) (hg : Gh X g) {d : DataMem}
    (hm : ∀ j q, rest[j]? = some q → ∀ i < q.2, ρ.Rd d (g q.1 + BitVec.ofNat 64 i) ∧ (2 + j ∉ B.ro → ρ.Wr d (g q.1 + BitVec.ofNat 64 i))) :
    B.In (ρ.Rd d) (ρ.Wr d) g := by
  intro j b n hb i hi
  have hb' : (B.envAt 0 g X.m).regions[j]? = some (b, n) := hb
  rw [regions_eq hrs hg] at hb'
  match j with
  | 0 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb'
    have := hR.stk d _ (hI.frame _ (ProverAsm.Runtime.inRange_at _ hi))
    exact ⟨this.1, fun _ ↦ this.2⟩
  | 1 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb'
    have := hI.seg d _ (ProverAsm.Runtime.inRange_at _ hi)
    exact ⟨this.1, fun _ ↦ this.2⟩
  | j + 2 =>
    obtain ⟨q, hq, he⟩ : ∃ q, rest[j]? = some q ∧ (g q.1, q.2) = (b, n) := by simpa using hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [Nat.add_comm j 2]
    exact hm j q hq i hi

/-- The frame and the segment. -/
theorem cut0 (hR : ρ.Ok) (hI : HIn ρ (pctx X)) (hrs : B.rs = rs ++ []) (hg : Gh X g) (d : DataMem) : B.In (ρ.Rd d) (ρ.Wr d) g :=
  cut_in hR hI hrs hg fun _ _ h ↦ by simp at h

/-- One more region, which the run may write. -/
theorem cut_one (hR : ρ.Ok) (hI : HIn ρ (pctx X)) {j n : Nat} (hrs : B.rs = rs ++ [(j, n)]) (hg : Gh X g) {d : DataMem} (hm : Has ρ d (g j) n) :
    B.In (ρ.Rd d) (ρ.Wr d) g := cut_in hR hI hrs hg fun i q hq ↦ by
  match i with
  | 0 =>
    obtain rfl : (j, n) = q := by simpa using hq
    exact fun i hi ↦ (hm i hi).imp_right fun h _ ↦ h
  | i + 1 => simp at hq

/-- **The page's slot**, in the page table. -/
theorem cut_pg_of (hR : ρ.Ok) (hI : HIn ρ (pctx X)) (hrs : B.rs = rs ++ [(21, 8)]) (hg : Gh X g) (hn : X.t / pageCells < X.c.n)
    (h21 : g 21 = X.c.pgt + BitVec.ofNat 64 (8 * (X.t / pageCells))) (hro : 2 ∈ B.ro) (d : DataMem) : B.In (ρ.Rd d) (ρ.Wr d) g := by
  refine cut_in hR hI hrs hg fun j q hq i hi ↦ ?_
  match j with
  | 0 =>
    obtain rfl : (21, 8) = q := by simpa using hq
    refine ⟨?_, fun h ↦ absurd hro h⟩
    dsimp only at hi ⊢
    rw [h21, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hI.pgt _ _ (ProverAsm.Runtime.inRange_at _ (by show _ < 8 * X.c.n; omega))
  | j + 1 => simp at hq

theorem cut_pg (hR : ρ.Ok) (hI : HIn ρ (pctx X)) (hrs : B.rs = rs ++ [(21, 8)]) {d : MachineData} (hP : PP X g d) (hro : 2 ∈ B.ro := by decide) :
    B.In (ρ.Rd d.dmem) (ρ.Wr d.dmem) g := by
  obtain ⟨hg, -, -, -, -, -, -, hn, h21, -⟩ := hP
  exact cut_pg_of hR hI hrs hg hn h21 hro _

/-- A block of the tables at a cut is the run's. -/
theorem step_has (hR : ρ.Ok) (hI : HIn ρ (pctx X)) {fr : List (Nat × Nat)} {σ2 : RtState} {h2 : SegHdrs} {s' : SegMem GPow} {tb2 : Option GPowHdr} {d : MachineData}
    (hs : SegStep X.c.rt (X.c.S + 8) X.σ1 X.c.sa X.h1 X.s X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh X.tb1 (WP X fr) σ2 h2 s' tb2 X.m d) {b : Region} (hb : b ∈ h2.blocks) :
    Has ρ d.dmem b.1 b.2 := hI.has_block hR hs.frame.2.1 hs.frame.2.2.1 hs.held hs.g hb

/-- **The slot's cell**: an own cell, or a bucket's in the overlay's block. -/
theorem cut_cell_of (hR : ρ.Ok) (hI : HIn ρ (pctx X)) (hrs : B.rs = rs ++ [(22, 32)]) (hg : Gh X g) {fr : List (Nat × Nat)} {σ2 : RtState} {h2 : SegHdrs}
    {s' : SegMem GPow} {tb2 : Option GPowHdr} {d : MachineData}
    (hs : SegStep X.c.rt (X.c.S + 8) X.σ1 X.c.sa X.h1 X.s X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh X.tb1 (WP X fr) σ2 h2 s' tb2 X.m d) (hp : SlotPlace X h2 (g 22)) :
    B.In (ρ.Rd d.dmem) (ρ.Wr d.dmem) g := by
  refine cut_one hR hI hrs hg ?_
  rcases hp with ⟨ho, h22, hn⟩ | ⟨-, i, hi, hf, -, h22⟩
  · rw [h22]
    exact hI.has_cell hn ho _
  · obtain ⟨b, hb, o, ho, he⟩ := hs.held.overCell_at hi hf
    rw [h22, he]
    exact (step_has hR hI hs hb).sub ho

theorem cut_cell (hR : ρ.Ok) (hI : HIn ρ (pctx X)) (hrs : B.rs = rs ++ [(22, 32)]) {d : MachineData} (hP : PC X g d) :
    B.In (ρ.Rd d.dmem) (ρ.Wr d.dmem) g := by
  obtain ⟨hg, -, σ2, h2, tb2, hs, -, hp, -⟩ := hP
  exact cut_cell_of hR hI hrs hg hs hp

/-- **The new event's place**, in the events' block. -/
theorem cut_ev_of (hR : ρ.Ok) (hI : HIn ρ (pctx X)) (hrs : B.rs = rs ++ [(23, 32)]) (hg : Gh X g) {fr : List (Nat × Nat)} {σ2 : RtState} {h2 : SegHdrs}
    {s' : SegMem GPow} {tb2 : Option GPowHdr} {d : MachineData}
    (hs : SegStep X.c.rt (X.c.S + 8) X.σ1 X.c.sa X.h1 X.s X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh X.tb1 (WP X fr) σ2 h2 s' tb2 X.m d)
    (hlt : s'.seg.events.size < h2.x.events.cap.toNat) (h23 : g 23 = h2.x.events.ptr + BitVec.ofNat 64 (32 * s'.seg.events.size)) :
    B.In (ρ.Rd d.dmem) (ρ.Wr d.dmem) g := by
  refine cut_one hR hI hrs hg ?_
  rw [h23]
  exact (step_has hR hI hs (events_block hlt)).sub (by dsimp only; omega)

theorem cut_ev (hR : ρ.Ok) (hI : HIn ρ (pctx X)) (hrs : B.rs = rs ++ [(23, 32)]) {d : MachineData} (hP : PV X g d) :
    B.In (ρ.Rd d.dmem) (ρ.Wr d.dmem) g := by
  obtain ⟨hg, -, σ2, h2, tb2, hs, -, -, -, -, hlt, -, h23⟩ := hP
  exact cut_ev_of hR hI hrs hg hs hlt h23

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Put
