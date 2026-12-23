module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.DrainPlan

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the drain's start

- `held_frame`: a leaf's writes to the frame and to the segment: the machine held after them
  from a lemma about the segment's writes alone (memory with the frame's bytes restored, `patch`);
- `tag_next`: the table's drain start (`tagCut`), the pending counts' length set `0`: to the
  drain's end (`qDrained`, nothing to drain) or its head (`qLoop`, pass `0`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads eq64)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

/-- The frame's 2808 bytes from `R - 8`. -/
abbrev Fr (r : RC) : BitVec 64 → Prop := InRange (r.c.R - 8#64) 2808

/-- **A leaf's writes to the frame and the segment's machine**: memory changed in `X` and the
frame; with the frame's bytes restored (`patch`), memory changed only in `X`; the machine held
there in tables of the old footprint is held after the leaf. -/
theorem held_frame (P : r.Pre) {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow}
    {tbc : Option GPowHdr} {d : MachineData} (hS : r.Seg σc hc sc tbc d) {d' : DataMem}
    (hk : Kept d.dmem d') {X : BitVec 64 → Prop}
    (hw : SameOutside d.dmem d' fun a ↦ X a ∨ r.Fr a) :
    Kept d.dmem (SegWalk.patch d.dmem d' (r.c.R - 8#64) 2808) ∧
      SameOutside d.dmem (SegWalk.patch d.dmem d' (r.c.R - 8#64) 2808) X ∧
      (∀ a, ¬ r.Fr a → (SegWalk.patch d.dmem d' (r.c.R - 8#64) 2808).get? a = d'.get? a) ∧
      ∀ {sc' : SegMem GPow}, sc'.mem.g = sc.mem.g →
        SegHeld σc (SegWalk.patch d.dmem d' (r.c.R - 8#64) 2808) r.c.sa hc sc' r.c.pg r.c.pgt
          r.c.ga r.c.n r.c.gh tbc →
        SegHeld σc d' r.c.sa hc sc' r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc := by
  obtain ⟨hk1, hk2⟩ := patch_kept (a := r.c.R - 8#64) (n := 2808) hk
  have hF := (Seg.frameOk P hS).1
  refine ⟨hk1, fun a ha ↦ ?_, fun a ha ↦ patch_out ha, fun {sc'} hg H ↦ H.agree hk2 fun a hf ↦ ?_⟩
  · by_cases h : r.Fr a
    · exact patch_in h
    · rw [patch_out h]; exact hw a fun h' ↦ h'.elim ha h
  · by_cases h : r.Fr a
    · exfalso
      have hf' : Foot r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc a := by
        unfold Foot at hf ⊢; rw [← hg]; exact hf
      exact foot_not_frame hS.step.held hF hf' h
    · exact (patch_out h).symm

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
