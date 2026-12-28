module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.InsFinal
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.InsFinal

/-!
# A level of the climb: the half's last walk writes the half alone

`okXW pi`: the walk from `XL pi` to the climb writes the frame, the half `X` (region `sxr pi`), the
right half and `X`'s children only (`insLim`), not the other half. One `decide +kernel` per parent
index (rule 14).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The walk from `XL` writes within `insLim`. -/
def okXW (pi : Nat) : Bool :=
  m3 (wXL pi) fun _ l1 _ ↦ writesWithin l1.S (insLim (sxr pi) 12 14 (sxlen pi - sidx pi))

theorem okXW_0 : okXW 0 = true := by decide +kernel
theorem okXW_1 : okXW 1 = true := by decide +kernel
theorem okXW_2 : okXW 2 = true := by decide +kernel
theorem okXW_3 : okXW 3 = true := by decide +kernel
theorem okXW_4 : okXW 4 = true := by decide +kernel
theorem okXW_5 : okXW 5 = true := by decide +kernel
theorem okXW_6 : okXW 6 = true := by decide +kernel
theorem okXW_7 : okXW 7 = true := by decide +kernel
theorem okXW_8 : okXW 8 = true := by decide +kernel
theorem okXW_9 : okXW 9 = true := by decide +kernel
theorem okXW_10 : okXW 10 = true := by decide +kernel
theorem okXW_11 : okXW 11 = true := by decide +kernel

/-- **The half's last walk writes within `insLim`**, for every index. -/
theorem okXW_all : ∀ pi < 12, okXW pi = true := by
  intro pi h
  interval_cases pi
  · exact okXW_0
  · exact okXW_1
  · exact okXW_2
  · exact okXW_3
  · exact okXW_4
  · exact okXW_5
  · exact okXW_6
  · exact okXW_7
  · exact okXW_8
  · exact okXW_9
  · exact okXW_10
  · exact okXW_11

/-- A region no range of `lim` names: the writes within `lim` miss it. -/
theorem findWrite_none {S : SState} {lim : List (Nat × Nat × Nat)} (h : writesWithin S lim = true)
    {r : Nat} (hr : ∀ q ∈ lim, q.1 ≠ r) (t : Nat) : findWrite r t S.mem = none := by
  unfold writesWithin at h
  generalize S.mem = ws at h ⊢
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [findWrite]
    have hw : w.r ≠ r := by
      obtain ⟨q, hq, hq'⟩ := List.any_eq_true.mp h.1
      simp only [Bool.and_eq_true, beq_iff_eq] at hq'
      exact hq'.1.1 ▸ hr q hq
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hw h.1)]
    exact ih h.2

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
