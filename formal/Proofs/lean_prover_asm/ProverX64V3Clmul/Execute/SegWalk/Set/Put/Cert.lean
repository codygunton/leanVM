module

public import ProverX64V3Clmul.Execute.SegWalk.Set.Put.Kit
public import ProverX64V3Clmul.Execute.SegWalk.RunCallees
public import ProverX64V3Clmul.Execute.SegWalk.Ranges

/-!
# `walk::<Segment>`'s `Set` handler, `put`, under a run (x86-64): the cuts' regions

`cut0`, `cut_pg`, `cut_cell`, `cut_ev`: the cuts are within the bytes of the run `ρ`: the frame and the segment; the page's slot, which the code only reads; the slot's
cell, own or in the overlay; the new event.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {ρ : RunCfg} {X : PCtx}

/-- **A cut over the frame, the segment and `rest`** is within the run's bytes: region `2 + j` is `rest[j]`, which the run may read, and write unless the cut reads it
only. -/
theorem cut_in (hR : ρ.Ok) (hI : HIn ρ (pctx X)) {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = rs ++ rest) {g : Nat → BitVec 64} (hg : Gh X g) {d : DataMem}
    (hm : ∀ j q, rest[j]? = some q → ∀ i < q.2, ρ.Rd d (g q.1 + BitVec.ofNat 64 i) ∧ (2 + j ∉ B.ro → ρ.Wr d (g q.1 + BitVec.ofNat 64 i))) :
    B.In (ρ.Rd d) (ρ.Wr d) g := by
  intro j b n hb i hi
  have hb' : (B.envAt 0 g X.m).regions[j]? = some (b, n) := hb
  rw [regions_eq hrs hg] at hb'
  match j with
  | 0 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb'
    exact (hR.stk d _ (hI.frame _ (ProverAsm.Runtime.inRange_at _ hi))).imp_right fun h _ ↦ h
  | 1 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb'
    exact (hI.seg d _ (ProverAsm.Runtime.inRange_at _ hi)).imp_right fun h _ ↦ h
  | j + 2 =>
    obtain ⟨q, hq, he⟩ : ∃ q, rest[j]? = some q ∧ (g q.1, q.2) = (b, n) := by simpa using hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [Nat.add_comm j 2]
    exact hm j q hq i hi

theorem cut0 (hR : ρ.Ok) (hI : HIn ρ (pctx X)) {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64} (hg : Gh X g) (d : DataMem) : B.In (ρ.Rd d) (ρ.Wr d) g :=
  cut_in hR hI (rest := []) (by rw [hrs, List.append_nil]) hg fun _ _ hq ↦ by simp at hq

/-- One region that the run may write. -/
theorem cut_one (hR : ρ.Ok) (hI : HIn ρ (pctx X)) {B : Cut2} {j n : Nat} (hrs : B.rs = rs ++ [(j, n)]) {g : Nat → BitVec 64} (hg : Gh X g) {d : DataMem}
    (hm : Has ρ d (g j) n) : B.In (ρ.Rd d) (ρ.Wr d) g :=
  cut_in hR hI hrs hg fun i q hq ↦ by
    match i with
    | 0 => obtain rfl : (j, n) = q := by simpa using hq
           exact fun i hi ↦ (hm i hi).imp_right fun h _ ↦ h
    | i + 1 => simp at hq

/-- **The page's slot**, in the page table. -/
theorem cut_pg (hR : ρ.Ok) (hI : HIn ρ (pctx X)) {g : Nat → BitVec 64} {d : MachineData} (hP : PP X g d) : pgSlot.In (ρ.Rd d.dmem) (ρ.Wr d.dmem) g := by
  obtain ⟨hg, -, -, -, -, -, -, hn, h21, -⟩ := hP
  refine cut_in hR hI (rest := [(21, 8)]) rfl hg fun j q hq i hi ↦ ?_
  match j with
  | 0 =>
    obtain rfl : (21, 8) = q := by simpa using hq
    refine ⟨?_, fun h ↦ absurd (by decide) h⟩
    dsimp only at hi ⊢
    rw [h21, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hI.pgt _ _ (ProverAsm.Runtime.inRange_at _ (show _ < 8 * X.c.n by omega))
  | j + 1 => simp at hq

/-- **The slot's cell**: an own cell, or a bucket's in the overlay's block. -/
theorem cut_cell (hR : ρ.Ok) (hI : HIn ρ (pctx X)) {g : Nat → BitVec 64} {d : MachineData} (hP : PC X g d) : cell.In (ρ.Rd d.dmem) (ρ.Wr d.dmem) g := by
  obtain ⟨hg, -, σ2, h2, tb2, hs, -, hp, -⟩ := hP
  refine cut_one hR hI (j := 22) (n := 32) rfl hg ?_
  rcases hp with ⟨ho, he, hn⟩ | ⟨-, i, hi, hf, -, he⟩
  · rw [he]
    exact hI.has_cell hn (by rw [← ho]; rfl) _
  · obtain ⟨b, hb, o, ho, he'⟩ := hs.held.overCell_at hi hf
    rw [he, he']
    exact (hI.has_block hR hs.frame.2.1 hs.frame.2.2.1 hs.held hs.g hb).sub ho

/-- **The new event's place**, in the events' block. -/
theorem cut_ev (hR : ρ.Ok) (hI : HIn ρ (pctx X)) {g : Nat → BitVec 64} {d : MachineData} (hP : PV X g d) : evSlot.In (ρ.Rd d.dmem) (ρ.Wr d.dmem) g := by
  obtain ⟨hg, -, σ2, h2, tb2, hs, -, -, -, -, hlt, -, h23⟩ := hP
  refine cut_one hR hI (j := 23) (n := 32) rfl hg ?_
  rw [h23]
  exact (hI.has_block hR hs.frame.2.1 hs.frame.2.2.1 hs.held hs.g (events_block hlt)).sub (by dsimp only; omega)

end

end ProverX64V3Clmul.Execute.SegWalk.Set.Put
