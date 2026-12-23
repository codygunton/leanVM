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

open ProverAsm.Model.Execute (Mem)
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

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Alloc
