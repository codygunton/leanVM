module

public import ProverX64V3Clmul.Mle.C1.PackedStatement

/-!
# One turn of `fill_eq_doubling`'s four-lane loop

`c102_packed` proves `C102Packed` from `block_turn`: the invariant after `q + 1` blocks says what the entries
`4 q + j` and `half + 4 q + j` hold.
-/

namespace Deployment.C1

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Mle.FillDbl

public section

/-- **One turn of the four-lane loop**, with its eight stores. -/
theorem c102_packed [Host] : C102Packed := by
  intro k old rk O half B q d0 st hp hB hq hnw hpc hI
  refine (block_turn (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) hp hB hq hnw (fun _ _ ↦ ⟨trivial, trivial⟩) hpc hI).step1.mono fun s ⟨hbr, hI'⟩ ↦ ⟨?_, hI', fun j ↦ ⟨?_, ?_⟩⟩
  · rcases hbr with ⟨h, hlt⟩ | ⟨h, heq⟩
    · rw [ite_eq_left hlt]
      exact h
    · rw [ite_eq_right (by omega)]
      exact h
  · have hj := j.isLt
    have h := hI'.part (half + (4 * q + j.val)) (.inr (by omega))
    rwa [levelPartial_hi old rk (by omega) (by omega), Nat.add_sub_cancel_left] at h
  · have hj := j.isLt
    have h := hI'.part (4 * q + j.val) (.inl (by omega))
    rwa [levelPartial_lo old rk (by omega)] at h

end

#guard_axioms c102_packed

end Deployment.C1
