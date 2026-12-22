module

public import ProverAsm.Model.Execute.GPow

/-!
# `heap_base::<Mem>`'s model facts

The model's `heapBase` (`Model.Execute.Model`) on a `Mem` over `GPow`: on a word in `K` its result
is `GPow::log`'s, the table after it `heapG`'s (`HeapModelFacts`); an `Ok` keeps the `Mem` but its
table (`heapBase_ok`), given `HeapModelFacts`.
-/

namespace ProverX64V3Clmul.Execute.HeapBase

open ProverAsm.Model.Hints
open ProverAsm.Model.Execute (Mem Fault heapBase inK)

@[expose] public section

/-- The table after `heap_base` on the `in_k` result `e`, `L` the logarithm: `L`'s on a word in `K`,
else `g`. (`L` a parameter, so that no equation about it unfolds `GPow.log`.) -/
def gAfter (L : LeanVM.Parameters.K → Option Nat × GPow) (g : GPow) :
    Except Fault LeanVM.Parameters.K → GPow
  | .ok y => (L y).2
  | .error _ => g

/-- The `GPow` after `heap_base` on cell `c`: `GPow::log`'s on a word in `K`, else unchanged. -/
def heapG (mm : Mem GPow) (c : Nat) : GPow := gAfter mm.g.log mm.g (inK (mm.word c))

/-- `g_log_or`'s result from the logarithm's `r`: `Ok` of the exponent and the `Mem` with `r`'s table,
or the fault `f`. -/
def okOr (mm : Mem GPow) (r : Option Nat × GPow) (f : Fault) : Except Fault (Nat × Mem GPow) :=
  match r.1 with
  | some k => .ok (k, { mm with g := r.2 })
  | none => .error f

/-- **The model's `heap_base` on the `in_k` result**, stated for the main theorem: on a word `y` in
`K` the table is `GPow::log`'s and the result its exponent or `NotAGPower`; on a fault `f` the table
is unchanged and the result `f`. (Its kernel proof is pending: the kernel evaluates `GPow.log` on
the forms tried so far.) -/
def HeapModelFacts : Prop :=
  ∀ (mm : Mem GPow) (c : Nat),
    (∀ y, inK (mm.word c) = .ok y → heapG mm c = (mm.g.log y).2 ∧
      heapBase mm c = okOr mm (mm.g.log y) (.notAGPower y)) ∧
    ∀ f, inK (mm.word c) = .error f → heapG mm c = mm.g ∧ heapBase mm c = .error f

end

public section

/-- **`heap_base`'s `Ok` keeps the `Mem` but its `GPow`**, which is `heapG`'s. -/
theorem heapBase_ok (hF : HeapModelFacts) {mm mm' : Mem GPow} {c k : Nat}
    (h : heapBase mm c = .ok (k, mm')) : mm' = { mm with g := heapG mm c } := by
  rcases hk : inK (mm.word c) with f | y
  · rw [((hF mm c).2 f hk).2] at h
    cases h
  · obtain ⟨hg, hb⟩ := (hF mm c).1 y hk
    rw [hb] at h
    rw [hg]
    revert h
    generalize mm.g.log y = r
    rcases r with ⟨_ | k', g'⟩
    · intro h; cases h
    · intro h; cases h; rfl

theorem word_of_lt {mm : Mem GPow} {c : Nat} (hc : c < mm.used) : mm.word c = (mm.cells c).word := by
  unfold Mem.word Mem.covered; simp only [hc, ↓reduceIte]

theorem word_of_ge {mm : Mem GPow} {c : Nat} (hc : ¬ c < mm.used) : mm.word c = 0 := by
  unfold Mem.word Mem.covered; simp only [hc, ↓reduceIte]

/-- `GPow::log` on a key the index finds below `MAX_CELLS`: its exponent, the table unchanged. -/
theorem log_of_found {t : GPow} {y : LeanVM.Parameters.K} {kk : Nat} (hf : t.index.find y = some kk)
    (hlt : kk < 2 ^ 28) : t.log y = (some kk, t) := by
  show t.logBelow y maxCells = _
  unfold GPow.logBelow GPow.lookup
  rw [hf]
  show ((some kk).filter (fun j ↦ decide (j < maxCells)), t) = _
  rw [Option.filter_some, show decide (kk < maxCells) = true from decide_eq_true hlt]
  rfl

/-- `GPow::log` on a key the index finds at or past `MAX_CELLS`: none, the table unchanged. -/
theorem log_of_big {t : GPow} {y : LeanVM.Parameters.K} {kk : Nat} (hf : t.index.find y = some kk)
    (hge : ¬ kk < 2 ^ 28) : t.log y = (none, t) := by
  show t.logBelow y maxCells = _
  unfold GPow.logBelow GPow.lookup
  rw [hf]
  show ((some kk).filter (fun j ↦ decide (j < maxCells)), t) = _
  rw [Option.filter_some, show decide (kk < maxCells) = false from decide_eq_false hge]
  rfl

end

end ProverX64V3Clmul.Execute.HeapBase
