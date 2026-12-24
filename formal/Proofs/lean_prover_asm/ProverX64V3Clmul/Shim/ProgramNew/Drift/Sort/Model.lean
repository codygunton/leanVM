module

public import Std

/-!
# `drift::sort`'s runs, on lists

`drift::sort` keeps the slice's entries before the scan as a stack of runs, each encoded
`2 len + sorted` (`DriftsortRun`). `RunsAt k eager rs ws`: `ws` is the concatenation of the runs
`rs`, bottom first, each `RunOk`: of `r / 2` entries; when its encoding is even (unsorted), at most
`k` (the scratch's) and the sort lazy. Only the entries' multiset matters to the contract
(`DriftSpec` promises a permutation), so a run claims nothing about its order.

- A logical merge of two unsorted runs that fit the scratch is unsorted (`runOk_logical`); a
  physical one is a sorted run of their entries, in any order (`runOk_sorted`).
-/

@[expose] public section

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

variable {α : Type} {k : Nat} {eager : Bool}

/-- The entries `a` of one run, encoded `r`: `r / 2` of them; when `r` is even, at most `k` and the
sort lazy. -/
def RunOk (k : Nat) (eager : Bool) (r : Nat) (a : List α) : Prop :=
  a.length = r / 2 ∧ (r % 2 = 0 → a.length ≤ k ∧ eager = false)

/-- `ws` is the concatenation of the runs encoded `rs`, bottom first, each `RunOk`. -/
def RunsAt (k : Nat) (eager : Bool) : List Nat → List α → Prop
  | [], ws => ws = []
  | r :: rs, ws => ∃ a b, ws = a ++ b ∧ RunOk k eager r a ∧ RunsAt k eager rs b

theorem runsAt_append : ∀ {rs rs' : List Nat} {ws : List α},
    RunsAt k eager (rs ++ rs') ws ↔
      ∃ a b, ws = a ++ b ∧ RunsAt k eager rs a ∧ RunsAt k eager rs' b
  | [], rs', ws => by
    simp only [List.nil_append, RunsAt]
    exact ⟨fun h => ⟨[], ws, rfl, rfl, h⟩, fun ⟨a, b, h1, h2, h3⟩ => by subst h2; rw [h1, List.nil_append]; exact h3⟩
  | r :: rs, rs', ws => by
    simp only [List.cons_append, RunsAt]
    constructor
    · rintro ⟨a, b, rfl, ha, hb⟩
      obtain ⟨b1, b2, rfl, h1, h2⟩ := runsAt_append.mp hb
      exact ⟨a ++ b1, b2, by simp, ⟨a, b1, rfl, ha, h1⟩, h2⟩
    · rintro ⟨_, b, rfl, ⟨a, b1, rfl, ha, h1⟩, h2⟩
      exact ⟨a, b1 ++ b, by simp, ha, runsAt_append.mpr ⟨b1, b, rfl, h1, h2⟩⟩

theorem runsAt_one {r : Nat} {ws : List α} : RunsAt k eager [r] ws ↔ RunOk k eager r ws := by
  simp only [RunsAt]
  exact ⟨fun ⟨a, b, h1, h2, h3⟩ => by subst h3; rw [h1, List.append_nil]; exact h2,
    fun h => ⟨ws, [], (List.append_nil ws).symm, h, rfl⟩⟩

theorem runsAt_two {l r : Nat} {ws : List α} :
    RunsAt k eager [l, r] ws ↔ ∃ x y, ws = x ++ y ∧ RunOk k eager l x ∧ RunOk k eager r y := by
  simp only [RunsAt]
  exact ⟨fun ⟨a, b, h1, h2, c, d, h3, h4, h5⟩ => ⟨a, c, by subst h5; rw [h1, h3, List.append_nil], h2, h4⟩,
    fun ⟨x, y, h1, h2, h3⟩ => ⟨x, y, h1, h2, y, [], (List.append_nil y).symm, h3, rfl⟩⟩

/-- **A sorted run**, encoded `2 len + 1`. -/
theorem runOk_sorted (a : List α) : RunOk k eager (2 * a.length + 1) a :=
  ⟨by omega, fun h => absurd h (by omega)⟩

/-- **An unsorted run** of at most `k` entries, the sort lazy, encoded `2 len`. -/
theorem runOk_unsorted {a : List α} (hk : a.length ≤ k) : RunOk k false (2 * a.length) a :=
  ⟨by omega, fun _ => ⟨hk, rfl⟩⟩

/-- **A logical merge** of two unsorted runs that fit the scratch: one unsorted run. -/
theorem runOk_logical {l r : Nat} {x y : List α} (hx : RunOk k eager l x)
    (hy : RunOk k eager r y) (hl : l % 2 = 0) (hk : x.length + y.length ≤ k) :
    RunOk k eager (2 * (l / 2 + r / 2)) (x ++ y) := by
  obtain ⟨hxl, hxu⟩ := hx
  obtain ⟨hyl, -⟩ := hy
  obtain ⟨-, he⟩ := hxu hl
  subst he
  rw [← hxl, ← hyl, ← List.length_append]
  exact runOk_unsorted (by simpa using hk)

/-- An unsorted run's length fits the scratch, the sort lazy. -/
theorem RunOk.unsorted {r : Nat} {a : List α} (h : RunOk k eager r a) (hr : r % 2 = 0) :
    a.length ≤ k ∧ eager = false := h.2 hr

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

end
