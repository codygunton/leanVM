module

public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverAsm.Model.Segments.E3Facts
public import ProverAsm.Model.Execute.Arms

/-!
# `segments::run`'s dispatch (x86-64): the predicted starts fit their words

`Pass.fit`: for the prediction `p` a pass dispatches, at every bound `b`: the arguments fit
(`ArgsFit`), and `start(b)`'s frame and `next_free` are below `2 ^ 32` (`StartsFit`). The
frames lie below the heap's start when the loop started (`Reserved`), the heaps below
`reach < MAX_CELLS` (`qualifies`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount bound reach Reserved prep_ready
  qualifies_eq_true prep_segs prep_args prep_args_nodup bound_le_last firstIter_le_bound)

public section

/-- **At every bound the dispatched prediction's first frame and heap lie below `2 ^ 28`.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Pass.start_lt [Kraken.Labels] {c : Ctx}
    {s t v : WalkState GPow} {p : Prediction Arg} {n : Nat} (hp : Pass c s t p n v) :
    ∀ b ∈ Pass.bs n c.threads,
      (p.start b).fp + p.stride < 2 ^ 28 ∧ (p.start b).nextFree < 2 ^ 28 := by
  obtain ⟨u, _, hsu, -, hat2, hq, -⟩ := prep_ready hp.prep
  obtain ⟨hs, hres, -, hreach⟩ := qualifies_eq_true.mp hq
  have hres' : Reserved p n t.2.1.nextFree := hres
  have hreach' : reach p n < 2 ^ 28 := hreach
  have hnf : t.2.1.nextFree ≤ p.at2.nextFree := by
    rw [hat2]
    exact ProverAsm.Model.Segments.Reaches.nextFree_le (ProverAsm.Model.Execute.arms GPow) hsu
  have hrn : p.at2.nextFree ≤ reach p n := Nat.le_add_right _ _
  have hn : 5 < n := (prep_segs hp.prep).2
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  have hle := bound_le_last (n := n) (Nat.lt_of_lt_of_le (by decide : 0 < 2) hs) hn
    (Nat.le_of_lt_succ (List.mem_range.mp hi))
  have h5 : 5 ≤ bound n (segmentCount n c.threads) i := firstIter_le_bound n _ i
  generalize bound n (segmentCount n c.threads) i = b at hle h5
  have hf := ProverAsm.Model.Segments.Prediction.start_fp_add_stride_le hres' (k := b) (by omega) (by omega)
  have hh := ProverAsm.Model.Segments.Prediction.start_nextFree_le_reach p (n := n) (k := b) (by omega)
  omega

/-- **The dispatched prediction's arguments and starts fit `u32`**. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Pass.fit [Kraken.Labels] {c : Ctx}
    {s t v : WalkState GPow} {p : Prediction Arg} {n : Nat} (hp : Pass c s t p n v) :
    ArgsFit p (Pass.bs n c.threads) ∧ StartsFit p (Pass.bs n c.threads) := by
  have key := hp.start_lt
  refine ⟨⟨prep_args_nodup hp.prep, fun b hb a ha ↦ ?_⟩, fun b hb ↦ ?_⟩
  · have h1 := (key b hb).1
    have h2 := (prep_args hp.prep a ha).1
    omega
  · have h1 := key b hb
    omega

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
