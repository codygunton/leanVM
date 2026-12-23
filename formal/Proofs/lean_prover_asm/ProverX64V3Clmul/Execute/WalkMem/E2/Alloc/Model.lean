module

public import ProverX64V3Clmul.Execute.WalkMem.E1.Model
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.PowNote

/-!
# `walk::<Mem>`'s `Alloc*` hints (x86-64): the allocation's model, as the code meets it

The allocation's tail (`allocate`, `E1.allocate_eq`) in the code's order: `g_grow(next_free +
size)` is `GPow::extend` when the strides do not cover it, else nothing (`gGrow_of_covers`); the
strides then cover it (`covers_gGrow`) and every smaller index (`covers_of_le`), `next_free` among
them; `ensure` keeps the g-power table (`ensure_g`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Alloc

open ProverAsm.Model.Execute (Mem Run Fault allocate maxCells)
open LeanVM.Parameters (ofK)
open ProverAsm.Model.Hints (GPow stride)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes (growTo_covers growTo_of_covers)

@[expose] public section

variable {x : Mem GPow} {K K' : Nat}

/-- **A covered index**: `g_grow` keeps the `Mem`. -/
theorem gGrow_of_covers (h : x.g.covers K = true) : x.gGrow K = x := by
  show { x with g := x.g.growTo K } = x
  rw [growTo_of_covers h]

/-- **`g_grow` covers** its index. -/
theorem covers_gGrow (x : Mem GPow) (K : Nat) : (x.gGrow K).g.covers K = true :=
  decide_eq_true (growTo_covers x.g K)

/-- **A covered index covers the smaller ones.** -/
theorem covers_of_le {t : GPow} (h : t.covers K = true) (hle : K' ≤ K) : t.covers K' = true := by
  unfold GPow.covers at h ⊢
  have h := of_decide_eq_true h
  exact decide_eq_true (lt_of_le_of_lt (Nat.div_le_div_right hle) h)

/-- **`ensure` keeps the g-power table.** -/
theorem ensure_g {T : Type} (x : Mem T) (i : Nat) : (x.ensure i).g = x.g := by
  unfold Mem.ensure Mem.grow Mem.reserve
  split <;> rfl

/-- **`grow` keeps the g-power table.** -/
theorem grow_g {T : Type} (x : Mem T) (i : Nat) : (x.grow i).g = x.g := rfl

/-- **`g_note` covers** its index. -/
theorem covers_gNote (x : Mem GPow) (K : Nat) : (x.gNote K).g.covers K = true := by
  have h := covers_gGrow x K
  show GPow.covers (GPow.note x.g K) K = true
  unfold GPow.note
  dsimp only
  split <;> exact h

/-- **The allocation's last step**, from the `Mem` `x` past `ensure`: `g^nf` put in the cell, the
run's `next_free` `e`. -/
def tailRes (x : Mem GPow) (r : Run) (cell nf e : Nat) : Except Fault (Mem GPow × Run) := do
  let m' ← x.put cell (ofK (x.gPow nf))
  pure (m', { r with nextFree := e })

/-- The `Mem` the allocation puts into: `g_grow`, `g_note`, then `ensure` of the last cell. -/
def ensMem (x : Mem GPow) (nf e : Nat) : Mem GPow :=
  if nf < e then x.ensure (e - 1) else x

/-- **The allocation** within `MAX_CELLS`: `tailRes` from the grown, noted, ensured `Mem`. -/
theorem allocate_tail (x : Mem GPow) (r : Run) (p size : Nat) (hp : r.fp + p < maxCells)
    (hs : r.nextFree + size ≤ maxCells) :
    allocate x r p size = tailRes (ensMem ((x.gGrow (r.nextFree + size)).gNote r.nextFree)
      r.nextFree (r.nextFree + size)) r (r.fp + p) r.nextFree (r.nextFree + size) := by
  rw [E1.allocate_eq]
  simp only [hp, hs, ↓reduceIte]
  rfl

/-- **The allocation past `MAX_CELLS`**: `OutOfMemory`. -/
theorem allocate_oom (x : Mem GPow) (r : Run) (p size : Nat) (hp : r.fp + p < maxCells)
    (hs : ¬ r.nextFree + size ≤ maxCells) : allocate x r p size = .error .outOfMemory := by
  rw [E1.allocate_eq]
  simp only [hp, hs, ↓reduceIte]

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Alloc
