module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Room
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Inv

/-!
# The room that `walk::<Segment>`'s loop keeps

`Grow.segCnt`: a step that raises no count keeps `segCnt`. `hintsFold_grow`: a pc's hints raise no count. `CountsFit.of_grow`, `CountsFit.of_grow0`, `CountsFit.mono`: the room for bumps after a step that takes some of it.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open ProverAsm.Model.Execute ProverAsm.Model.Execute.Machine
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- **`Grow 0` keeps every count** (`segCnt`). -/
theorem Grow.segCnt {T : Type} {s s' : SegMem T} (h : Grow 0 s s') : ProverAsm.Model.Segments.segCnt s' = ProverAsm.Model.Segments.segCnt s := funext fun k ↦ by
  have := h k
  unfold ProverAsm.Model.Segments.segCnt
  rw [ProverAsm.Model.Segments.SegMem.slot_fst, ProverAsm.Model.Segments.SegMem.slot_fst]
  omega

/-- **The hints of a list raise no count.** -/
theorem hintsFold_grow (hs : List (RHint × Nat)) (r : Run) : GrowS 0 (hs.foldlM hintStepS r : MachineM (SegMem GPow) Run) :=
  GrowS.foldlM0 (f := hintStepS) (fun r x ↦ runHintS_grow r x.1 x.2) hs r

/-- **Room for `j` more bumps from room for `j + i` and `i` bumps.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.CountsFit.of_grow {i j : Nat} {s s' : SegMem GPow} (h : CountsFit (j + i) s) (hg : Grow i s s') :
    CountsFit j s' := fun k ↦ by
  have h1 := h k
  have h2 := hg k
  rw [ProverAsm.Model.Segments.SegMem.slot_fst] at h1 ⊢
  omega

theorem _root_.ProverX64V3Clmul.Execute.SegWalk.CountsFit.of_grow0 {j : Nat} {s s' : SegMem GPow} (h : CountsFit j s) (hg : Grow 0 s s') : CountsFit j s' :=
  CountsFit.of_grow (i := 0) h hg

theorem _root_.ProverX64V3Clmul.Execute.SegWalk.CountsFit.mono {i j : Nat} {s : SegMem GPow} (h : CountsFit j s) (hij : i ≤ j) : CountsFit i s := fun k ↦ by
  have := h k; omega

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
