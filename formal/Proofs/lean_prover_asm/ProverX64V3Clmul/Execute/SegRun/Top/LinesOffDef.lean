module

public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write

/-!
# Part of `LinesOff` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.LinesOff`:
`apart_of_pairwise`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

variable {σ : RtState} {T : Nat} {lines lines' : Nat → BitVec 64 × Nat} {lv : List Region}
  {d : DataMem}

/-- Two blocks of a list pairwise apart, distinct, are apart. -/
private theorem apart_of_pairwise {l : List Region}
    (hd : l.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) {b b' : Region}
    (hb : b ∈ l) (hb' : b' ∈ l) (hne : b ≠ b') : Apart b.1 b.2 b'.1 b'.2 := by
  induction l with
  | nil => simp at hb
  | cons y t ih =>
    rw [List.pairwise_cons] at hd
    rcases List.mem_cons.1 hb with rfl | hb1
    · rcases List.mem_cons.1 hb' with rfl | hb1'
      · exact absurd rfl hne
      · exact hd.1 _ hb1'
    · rcases List.mem_cons.1 hb' with rfl | hb1'
      · exact Or.symm (hd.1 _ hb1)
      · exact ih hd.2 hb1 hb1'

end

end ProverX64V3Clmul.Execute.SegRun.Top
