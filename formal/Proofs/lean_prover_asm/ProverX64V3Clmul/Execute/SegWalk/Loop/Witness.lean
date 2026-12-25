module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Inv
public import ProverX64V3Clmul.Execute.SegRun.Own.Entry

/-!
# `walk::<Segment>`'s loop invariant is satisfiable

The invariant's model part (`ModelOk`) holds at the walk's entry, for any start whose run is in
memory (`RunAt`, as `SegWalkPre`'s `ObjsAt` gives it) and whose segment is fresh (`Fresh`, as
`segInit` builds it): the loop's state the start's (`modelOk_entry`). The machine part (`On`,
`Acc`) is the prologue's obligation (`EntryOk`), from `SegWalkPre`.

`modelOk_segInit`: a concrete start, `segInit`'s segment on any run, meets it.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Run WalkState maxSteps cellBumps)
open ProverAsm.Model.Segments (SegOut Prediction Arg segInit)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun

public section

/-- A `u32` word's value is below `2^32`. -/
theorem lt_of_wordAt4 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 4 v) : v < 2 ^ 32 := by
  rw [← h.2]; exact Own.wordOf_lt d a 4

/-- **The model part at the entry**: the loop's state `s` the start's (its machine the start's
memory and segment, its run and Keccak steps the segment's), the run in memory, the segment
fresh, the run's counts at most its steps (`SegWalkPre.countsLe`), room for `cellBumps` bumps per
step left (`SegWalkPre.countsRoom`). -/
theorem modelOk_entry {c : Ctx} {a : Start} {s : LS} (hm : s.mem = ⟨a.x0.1.1, a.x0.2.2.1⟩)
    (hr : s.r = a.x0.2.1) (hk : s.ks = a.x0.2.2.2) (hf : Fresh a.x0)
    (hcnt : ∀ i, a.x0.2.1.bytecodeCount i ≤ a.x0.2.1.steps)
    (hroom : CountsFit (cellBumps * (maxSteps - a.x0.2.1.steps)) ⟨a.x0.1.1, a.x0.2.2.1⟩)
    {d : DataMem} {ra : BitVec 64}
    {hs hc : VecHdr} {es : Nat → BitVec 64 × Nat} {pcs : Nat} (hrun : RunAt d ra hs es hc pcs a.x0.2.1)
    (hown : ∀ k, segOwn a.x0.2.2.1 k = true → k < pageCells * c.n) :
    ModelOk c a s where
  rel r h := by
    have hx : xOf a s = a.x0 := by unfold xOf; rw [hm, hr, hk]
    rwa [hx] at h
  own := by rw [hm]
  rows t := by rw [hm, hf.1]; exact Nat.zero_le _
  drained := by rw [Drained, hm]; exact hf.2
  pcLt := by rw [hr]; exact lt_of_wordAt4 hrun.pc
  fpLt := by rw [hr]; exact lt_of_wordAt4 hrun.fp
  counts i := by rw [hr]; exact hcnt i
  room := by rw [hm, hr]; exact hroom
  ownPaged := hown

/-- `segInit`'s segment is fresh. -/
theorem fresh_segInit (x : WalkState GPow) (p : Prediction Arg) (bs : List Nat) (i : Nat) :
    Fresh (segInit x p bs i) :=
  ⟨rfl, rfl, rfl⟩

/-- **A concrete witness**: the loop's state of `segInit`'s start on any run, its pc and `fp` in
`u32`s, its cells' counts with room for `cellBumps` bumps per step, meets the model part. -/
theorem modelOk_segInit (c : Ctx) (σ : RtState) (x : WalkState GPow) (p : Prediction Arg)
    (bs : List Nat) (i : Nat) (hpc : (segInit x p bs i).2.1.pc < 2 ^ 32)
    (hfp : (segInit x p bs i).2.1.fp < 2 ^ 32)
    (hroom : CountsFit (cellBumps * maxSteps) ⟨(segInit x p bs i).1.1, (segInit x p bs i).2.2.1⟩)
    (s : LS)
    (hm : s.mem = ⟨(segInit x p bs i).1.1, (segInit x p bs i).2.2.1⟩)
    (hr : s.r = (segInit x p bs i).2.1) (hk : s.ks = (segInit x p bs i).2.2.2)
    (hown : ∀ k, segOwn (segInit x p bs i).2.2.1 k = true → k < pageCells * c.n) :
    ModelOk c ⟨σ, segInit x p bs i, [], none⟩ s where
  rel r h := by
    have hx : xOf ⟨σ, segInit x p bs i, [], none⟩ s = segInit x p bs i := by
      unfold xOf; rw [hm, hr, hk]
    rwa [hx] at h
  own := by rw [hm]
  rows t := by rw [hm, (fresh_segInit x p bs i).1]; exact Nat.zero_le _
  drained := by rw [Drained, hm]; exact (fresh_segInit x p bs i).2
  pcLt := by rw [hr]; exact hpc
  fpLt := by rw [hr]; exact hfp
  -- `segInit`'s run counts no pc.
  counts j := by rw [hr]; exact Nat.zero_le _
  -- and takes no step.
  room := by rw [hm, hr]; exact hroom
  ownPaged := hown

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
