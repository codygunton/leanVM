module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Call

/-!
# An opcode handler's row piece under a run (x86-64): the cuts' regions

`RC.cut`: a cut over the frame, the segment, `malloc`'s GOT slot and `more` is within the bytes of the run `E`, given each region of `more` (`Has`).
`Seg.has`: a block of the segment's tables is the run's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {E : RunCfg} {r : RC}

namespace RC

/-- **A cut of the piece is within the run's bytes**: region `3 + j` is `more[j]`, which the run may read, and write unless the cut reads it only. -/
theorem cut_ro (hR : E.Ok) (hI : HIn E r.ctx) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rs0 ++ more) (h2 : 2 ∈ B.ro) {g : Nat → BitVec 64} (hg : r.Gh g)
    {d : DataMem} (hm : ∀ j q, more[j]? = some q → ∀ i < q.2, E.Rd d (g q.1 + BitVec.ofNat 64 i) ∧ (3 + j ∉ B.ro → E.Wr d (g q.1 + BitVec.ofNat 64 i))) :
    B.In (E.Rd d) (E.Wr d) g := by
  intro j b n hb i hi
  have hb' : (B.envAt 0 g r.m).regions[j]? = some (b, n) := hb
  rw [regions_gh hrs hg] at hb'
  match j with
  | 0 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb'
    have := hR.stk d _ (hI.frame _ (inRange_at _ hi))
    exact ⟨this.1, fun _ ↦ this.2⟩
  | 1 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb'
    have := hI.seg d _ (inRange_at _ hi)
    exact ⟨this.1, fun _ ↦ this.2⟩
  | 2 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb'
    exact ⟨hR.got d "malloc" malloc_mem (by decide) _ (inRange_at _ hi), fun h ↦ absurd h2 h⟩
  | j + 3 =>
    obtain ⟨q, hq, he⟩ : ∃ q, more[j]? = some q ∧ (g q.1, q.2) = (b, n) := by simpa using hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [Nat.add_comm j 3]
    exact hm j q hq i hi

/-- `cut_ro` where the run may write each region of `more`. -/
theorem cut (hR : E.Ok) (hI : HIn E r.ctx) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rs0 ++ more) (h2 : 2 ∈ B.ro) {g : Nat → BitVec 64} (hg : r.Gh g)
    {d : DataMem} (hm : ∀ q ∈ more, Has E d (g q.1) q.2) : B.In (E.Rd d) (E.Wr d) g :=
  cut_ro hR hI hrs h2 hg fun _ q hq i hi ↦ (hm q (List.mem_of_getElem? hq) i hi).imp_right fun h _ ↦ h

/-- **A block of the segment's tables is the run's.** -/
theorem Seg.has (hR : E.Ok) (hI : HIn E r.ctx) {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow} {tbc : Option GPowHdr} {d : MachineData}
    (hS : r.Seg σc hc sc tbc d) {b : Region} (hb : b ∈ hc.blocks) : Has E d.dmem b.1 b.2 :=
  hI.has_block hR hS.step.frame.2.1 hS.step.frame.2.2.1 hS.step.held hS.step.g hb

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
