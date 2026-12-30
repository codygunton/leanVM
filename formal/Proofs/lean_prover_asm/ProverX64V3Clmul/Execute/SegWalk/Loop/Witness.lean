module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Inv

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
  have := LoopEnv.lt_of_wordAt h; simpa using this

/-- **The model part at the entry**: the loop's state `s` the start's (its machine the start's
memory and segment, its run and Keccak steps the segment's), the run in memory, the segment
fresh, the run's counts at most its steps (`SegWalkPre.countsLe`), room for `cellBumps` bumps per
step left (`SegWalkPre.countsRoom`). -/
theorem modelOk_entry {c : Ctx} {a : Start} {s : LS} (hm : s.mem = ⟨a.x0.1.1, a.x0.2.2.1⟩)
    (hr : s.r = a.x0.2.1) (hk : s.ks = a.x0.2.2.2) (hf : Fresh a.x0)
    (hcnt : ∀ i, a.x0.2.1.bytecodeCount i ≤ a.x0.2.1.steps)
    (hroom : CountsFit (cellBumps * (maxSteps - a.x0.2.1.steps)) ⟨a.x0.1.1, a.x0.2.2.1⟩)
    (hcache : a.x0.2.2.1.cache = fun _ ↦ none) (hg : a.x0.1.1.g.Inv)
    {d : DataMem} {ra : BitVec 64}
    {hs hc : VecHdr} {es : Nat → BitVec 64 × Nat} {pcs : Nat} (hrun : RunAt d ra hs es hc pcs a.x0.2.1)
    (hown : ∀ k, segOwn a.x0.2.2.1 k = true → k < pageCells * c.n) :
    ModelOk c a s where
  rel := by
    have hx : xOf a s = a.x0 := by unfold xOf; rw [hm, hr, hk]
    unfold Rel
    rw [hx]
    exact ⟨.refl _, fun _ h ↦ h⟩
  own := by rw [hm]
  mem := by rw [hm, hr]; exact MemOk.start hcache hg
  rows t := by rw [hm, hf.1]; exact Nat.zero_le _
  drained := by rw [Drained, hm]; exact hf.2
  pcLt := by rw [hr]; exact lt_of_wordAt4 hrun.pc
  fpLt := by rw [hr]; exact lt_of_wordAt4 hrun.fp
  counts i := by rw [hr]; exact hcnt i
  room := by rw [hm, hr]; exact hroom
  ownPaged := hown

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
