module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Leaves

/-!
# An inlined `put` under a run (x86-64): the cuts' regions

`cut0`, `cut_pg`, `cut_cell`, `cut_ev`: the kit's cuts are within the bytes of the run `E`: the frame and the segment; the page's slot, which the code only reads; the
slot's cell, own or in the overlay; the new event.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PutKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {E : RunCfg} {k : Nat} {X : PCtx} {fr : List (Nat × Nat)} {os : List Nat}

/-- **A cut of the kit is within the run's bytes**: region `2 + j` is `rest[j]`, which the run may read, and write unless the cut reads it only. -/
theorem cut_in (hR : E.Ok) (hI : HIn E X.d) {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = rs ++ rest) {g : Nat → BitVec 64} (hg : Gh X g) {d : DataMem}
    (hm : ∀ j q, rest[j]? = some q → ∀ i < q.2, E.Rd d (g q.1 + BitVec.ofNat 64 i) ∧ (2 + j ∉ B.ro → E.Wr d (g q.1 + BitVec.ofNat 64 i))) :
    B.In (E.Rd d) (E.Wr d) g := by
  intro j b n hb i hi
  have hb' : (B.envAt 0 g X.d.m0).regions[j]? = some (b, n) := hb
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

/-- A cut over the frame and the segment, from their two ghosts. -/
theorem cut_rs (hR : E.Ok) (hI : HIn E X.d) {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64} (h17 : g 17 = X.d.R - 8#64) (h20 : g 20 = X.d.sa) (d : DataMem) :
    B.In (E.Rd d) (E.Wr d) g := by
  intro j b n hb i hi
  have hb' : (B.envAt 0 g X.d.m0).regions[j]? = some (b, n) := hb
  rw [regions_rs (k := 0) (B := B) (rest := []) (by rw [hrs, List.append_nil]), h17, h20] at hb'
  match j with
  | 0 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb'
    have := hR.stk d _ (hI.frame _ (ProverAsm.Runtime.inRange_at _ hi))
    exact ⟨this.1, fun _ ↦ this.2⟩
  | 1 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb'
    have := hI.seg d _ (ProverAsm.Runtime.inRange_at _ hi)
    exact ⟨this.1, fun _ ↦ this.2⟩
  | j + 2 => simp at hb'

/-- One region that the run may write. -/
theorem cut_one (hR : E.Ok) (hI : HIn E X.d) {B : Cut2} {j n : Nat} (hrs : B.rs = rs ++ [(j, n)]) {g : Nat → BitVec 64} (hg : Gh X g) {d : DataMem}
    (hm : Has E d (g j) n) : B.In (E.Rd d) (E.Wr d) g :=
  cut_in hR hI hrs hg fun i q hq ↦ by
    match i with
    | 0 => obtain rfl : (j, n) = q := by simpa using hq
           exact fun i hi ↦ (hm i hi).imp_right fun h _ ↦ h
    | i + 1 => simp at hq

theorem cut0 (hR : E.Ok) (hI : HIn E X.d) {B : Cut2} (hS : Shape B [] os) {g : Nat → BitVec 64} (hg : Gh X g) (d : DataMem) :
    B.In (E.Rd d) (E.Wr d) g := cut_in hR hI hS.rs hg fun _ _ hq ↦ by simp at hq

/-- **The page's slot**, in the page table. -/
theorem cut_pg (hR : E.Ok) (hI : HIn E X.d) {B : Cut2} (hS : Shape B [(21, 8)] os) (hro : 2 ∈ B.ro) {b : SegMem GPow} {g : Nat → BitVec 64} {d : MachineData}
    (hP : PPb X fr b g d) : B.In (E.Rd d.dmem) (E.Wr d.dmem) g := by
  obtain ⟨hg, -, -, -, -, -, -, hn, h21, -⟩ := hP
  refine cut_in hR hI hS.rs hg fun j q hq i hi ↦ ?_
  match j with
  | 0 =>
    obtain rfl : (21, 8) = q := by simpa using hq
    refine ⟨?_, fun h ↦ absurd hro h⟩
    dsimp only at hi ⊢
    rw [h21, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hI.pgt _ _ (ProverAsm.Runtime.inRange_at _ (by omega))
  | j + 1 => simp at hq

/-- **The slot's cell is the run's**: an own cell, or a bucket's in the overlay's block. -/
theorem slot_has (hR : E.Ok) (hI : HIn E X.d) {σ2 : RtState} {h2 : SegHdrs} {s' : SegMem GPow} {tb2 : Option GPowHdr} {d : MachineData}
    (hs : SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h X.d.s X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh X.d.tb (WP X fr) σ2 h2 s' tb2 X.d.m0 d) {a : BitVec 64}
    (hp : SlotPlace X h2 a) : Has E d.dmem a 32 := by
  rcases hp with ⟨ho, rfl, hn⟩ | ⟨-, i, hi, hf, -, rfl⟩
  · exact hI.has_cell hn (by rw [← ho]; rfl) _
  · obtain ⟨b, hb, o, ho, he⟩ := hs.held.overCell_at hi hf
    rw [he]
    exact (hI.has_block hR hs.frame.2.1 hs.frame.2.2.1 hs.held hs.g hb).sub ho

theorem cut_cell (hR : E.Ok) (hI : HIn E X.d) {B : Cut2} (hS : Shape B [(22, 32)] os) {b : SegMem GPow} {g : Nat → BitVec 64} {d : MachineData}
    (hP : PCb X fr b g d) : B.In (E.Rd d.dmem) (E.Wr d.dmem) g := by
  obtain ⟨hg, -, σ2, h2, tb2, hs, -, hp, -⟩ := hP
  exact cut_one hR hI hS.rs hg (slot_has hR hI hs hp)

/-- **The new event's place**, in the events' block. -/
theorem cut_ev (hR : E.Ok) (hI : HIn E X.d) {B : Cut2} (hS : Shape B [(23, 32)] os) {g : Nat → BitVec 64} {d : MachineData}
    (hP : PV X fr g d) : B.In (E.Rd d.dmem) (E.Wr d.dmem) g := by
  obtain ⟨hg, -, σ2, h2, tb2, hs, -, -, -, -, hlt, -, h23⟩ := hP
  refine cut_one hR hI hS.rs hg ?_
  rw [h23]
  exact (hI.has_block hR hs.frame.2.1 hs.frame.2.2.1 hs.held hs.g (Arith.Put.events_block hlt)).sub (by dsimp only; omega)

end

end ProverX64V3Clmul.Execute.SegWalk.PutKit
