module

public import ProverX64V3Clmul.Execute.SegRun.Outs.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.HeldLk

/-!
# The merge's links in `segments::run` (x86-64): the blocks output `j` gives back

Moving the segment's links frees its links' table and each of its `Vec`s, blocks of output `j`. They leave
the output's list and the function's blocks `own` together:

- `outsBlocks_sub`: the outputs' blocks, each output's list a sublist of the one before;
- `OutsHeld.shrink`: `OutsHeld` with the shorter lists, `own'` the function's blocks but those that left.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverX64V3Clmul.Execute.SegRun.Outs (outsBlocks_zero outsBlocks_succ)

public section

/-- **The outputs' blocks, each list a sublist of the one before.** -/
theorem outsBlocks_sub {obl obl' : Nat → List Region} : ∀ {L : Nat},
    (∀ i < L, (obl' i).Sublist (obl i)) → (outsBlocks obl' L).Sublist (outsBlocks obl L)
  | 0, _ => by rw [outsBlocks_zero, outsBlocks_zero]
  | L + 1, h => by
    rw [outsBlocks_succ, outsBlocks_succ]
    exact (outsBlocks_sub fun i hi ↦ h i (Nat.lt_succ_of_lt hi)).append (h L (Nat.lt_succ_self L))

variable [Kraken.Labels] {c : Ctx} {yp : WalkState GPow} {own own' : List Region} {ob : BitVec 64}
  {obl obl' : Nat → List Region} {L : Nat} {d : DataMem}

/-- **The outputs held with fewer blocks**: each output's list a sublist of the one before (`hs`), the
function's blocks those before but the ones that left their output (`hm`). Memory is the same. -/
theorem OutsHeld.shrink (h : OutsHeld c yp own ob obl L d) (hs : ∀ i < L, (obl' i).Sublist (obl i))
    (hm : ∀ b, b ∈ own' ↔ b ∈ own ∧ ((∃ i < L, b ∈ obl i) → ∃ i < L, b ∈ obl' i)) :
    OutsHeld c yp own' ob obl' L d where
  sub := fun i hi b hb ↦ (hm b).mpr ⟨h.sub i hi ((hs i hi).subset hb), fun _ ↦ ⟨i, hi, hb⟩⟩
  fresh := fun i hi x hx ↦ h.fresh i hi x ((hs i hi).subset hx)
  apart := ⟨fun r hr ↦ h.apart.1 r ((outsBlocks_sub hs).subset hr),
    h.apart.2.sublist (outsBlocks_sub hs)⟩
  kitOff := fun i hi q hq ⟨r, hr, hin⟩ ↦ h.kitOff i hi q hq ⟨r, (hs i hi).subset hr, hin⟩
  table := by
    obtain ⟨hg, h1, h2, h3⟩ := h.table
    exact ⟨hg, h1, fun b hb ↦ (hm b).mpr ⟨h2 hb, fun ⟨i, hi, hbi⟩ ↦ absurd hb (h3 i hi b hbi)⟩,
      fun i hi x hx ↦ h3 i hi x ((hs i hi).subset hx)⟩
  cap := h.cap
  held := by
    obtain ⟨hh, buf, H, e1, e2⟩ := h.held
    refine ⟨hh, buf, H.sub (fun b ↦ ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩) fun b ⟨i, hi, hb⟩ ↦
      H.off b ⟨i, hi, (hs i hi).subset hb⟩, e1, e2⟩
    · obtain ⟨h1, h2⟩ := (hm b).mp hb
      exact ((H.mem b).mp h1).imp_right h2
    · rcases hb with hb | ⟨i, hi, hb⟩
      · exact (hm b).mpr ⟨(H.mem b).mpr (.inl hb), fun h' ↦ absurd hb (H.off b h')⟩
      · exact (hm b).mpr ⟨(H.mem b).mpr (.inr ⟨i, hi, (hs i hi).subset hb⟩), fun _ ↦ ⟨i, hi, hb⟩⟩
  counts := h.counts

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
