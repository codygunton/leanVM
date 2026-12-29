module

public import ProverX64V3Clmul.Execute.LoopEnvPart
public import ProverX64V3Clmul.Execute.SegRun.WordMove
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Model.Execute.CountBound
public import ProverAsm.Model.Segments.CountBound
public import ProverX64V3Clmul.Execute.SegWalk.StepDef

/-!
# Part of `Basic` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.Ends.Basic`:
`not_mem_eraseAll`, `eraseAll_sublist`.
-/

namespace ProverX64V3Clmul.Execute.Ends

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.KeccakGkr (eraseAll)

public section

/-- Giving back blocks leaves a sublist. -/
theorem eraseAll_sublist : ∀ (ds l : List Region), List.Sublist (eraseAll ds l) l
  | [], _ => List.Sublist.refl _
  | x :: ds, l => (eraseAll_sublist ds (l.erase x)).trans List.erase_sublist

/-- After giving back `ds` in turn, a block of `ds` is no longer live, if it was live at most once. -/
theorem not_mem_eraseAll {b : Region} : ∀ {ds l : List Region}, l.count b ≤ 1 → b ∈ ds →
    b ∉ eraseAll ds l
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: ds, l, hc, h => by
    change b ∉ eraseAll ds (l.erase x)
    have hc' : (l.erase x).count b ≤ 1 :=
      le_trans ((List.erase_sublist (l := l) (a := x)).count_le b) hc
    by_cases hx : b = x
    · subst hx
      have h0 : (l.erase b).count b = 0 := by
        rw [List.count_erase_self]; omega
      intro hm
      have := (eraseAll_sublist ds (l.erase b)).count_le b
      have h1 := List.count_pos_iff.mpr hm
      omega
    · exact not_mem_eraseAll hc' ((List.mem_cons.mp h).resolve_left hx)

end

end ProverX64V3Clmul.Execute.Ends
