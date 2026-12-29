module

public import ProverAsm.Model.Execute.Model

/-!
# The model's `Cell` mode, in the order the handler takes its checks

`Mem::derefCell(a2, a3)` (`execute.rs:708`): `put(a3, word(a2))` when `a2` is written
(`derefCell_put2`), `put(a2, word(a3))` when only `a3` is (`derefCell_put3`). The handler first
covers the target cell (`Mem::grow`; `put_ensure`), then reads it: written with another word, a
conflict (`put_conflict`); else stored, and spread if it was linked (`put_store`, `put_spread`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open ProverAsm.Model.Execute
open LeanVM.Parameters (E)

@[expose] public section

variable {T : Type} {x : Mem T} {a a2 a3 : Nat} {v : E}

/-- A covered cell's `isWritten`: its state. -/
theorem isWritten_of_lt (h : a < x.used) : x.isWritten a = ((x.cells a).state == .written) := by
  simp only [Mem.isWritten, Mem.covered, h, ↓reduceIte]

/-- A covered cell's `word`. -/
theorem word_of_lt (h : a < x.used) : x.word a = (x.cells a).word := by
  simp only [Mem.word, Mem.covered, h, ↓reduceIte]

/-- `ensure` of a covered cell. -/
theorem ensure_lt (h : a < x.used) : x.ensure a = x := by
  unfold Mem.ensure; simp [Nat.not_le.mpr h]

/-- `ensure` of a cell at or past `used`: `grow`. -/
theorem ensure_ge (h : x.used ≤ a) : x.ensure a = x.grow a := by
  unfold Mem.ensure; simp [h]

/-- `grow a` covers `a`. -/
theorem grow_used : (x.grow a).used = a + 1 := rfl

/-- `ensure` twice. -/
theorem ensure_ensure : (x.ensure a).ensure a = x.ensure a := by
  by_cases h : x.used ≤ a
  · rw [ensure_ge h, ensure_lt (by rw [grow_used]; omega)]
  · have hx : x.ensure a = x := ensure_lt (by omega)
    rw [hx, hx]

/-- **`put` covers its cell first**: `put` of the covered machine. -/
theorem put_ensure : (x.ensure a).put a v = x.put a v := by
  simp only [Mem.put, Mem.store, ensure_ensure]

/-- **`a2` written**: `put(a3, word(a2))`. -/
theorem derefCell_put2 (h : x.isWritten a2 = true) : x.derefCell a2 a3 = x.put a3 (x.word a2) := by
  simp only [Mem.derefCell, h, ↓reduceIte]

/-- **`a2` not written, `a3` written**: `put(a2, word(a3))`. -/
theorem derefCell_put3 (h2 : x.isWritten a2 = false) (h3 : x.isWritten a3 = true) :
    x.derefCell a2 a3 = x.put a2 (x.word a3) := by
  simp only [Mem.derefCell, h2, h3, Bool.false_eq_true, ↓reduceIte]

/-- The stored cell: the word, written. -/
abbrev stored (x : Mem T) (a : Nat) (v : E) : Mem T :=
  x.setCell a { x.cells a with word := v, state := .written }

/-- **A conflict**: the covered cell written with another word. -/
theorem put_conflict (h : a < x.used) (hc : (x.cells a).state = .written ∧ (x.cells a).word ≠ v) :
    x.put a v = .error (.conflict a (x.word a) v) := by
  simp only [Mem.put, Mem.store, ensure_lt h]
  simp only [hc, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
  rfl

/-- **Stored, not linked**. -/
theorem put_store (h : a < x.used) (hc : ¬ ((x.cells a).state = .written ∧ (x.cells a).word ≠ v))
    (hl : (x.cells a).state ≠ .linked) : x.put a v = .ok (stored x a v) := by
  simp only [Mem.put, Mem.store, ensure_lt h]
  simp only [hc, ↓reduceIte]
  simp [hl, bind, Except.bind, pure, Except.pure]

/-- **Stored, linked**: then spread. -/
theorem put_spread (h : a < x.used) (hc : ¬ ((x.cells a).state = .written ∧ (x.cells a).word ≠ v))
    (hl : (x.cells a).state = .linked) : x.put a v = (stored x a v).spread a v := by
  simp only [Mem.put, Mem.store, ensure_lt h]
  simp only [hc, ↓reduceIte]
  simp [hl, bind, Except.bind, pure, Except.pure]

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
