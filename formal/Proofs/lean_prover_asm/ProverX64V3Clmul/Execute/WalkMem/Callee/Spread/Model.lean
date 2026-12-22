module

public import ProverAsm.Model.Segments.MemInv

/-!
# `Mem::spread`: the model as the machine runs it

`Mem::spread` (`execute.rs:622`) pops a cell off its stack, takes the cell's links out of the
table, and stores `v` in each, pushing those that were linked, until the stack is empty. The
model's `spread` bounds its passes by `used + 1`; the machine has no bound. With every linked cell
below `used` (`MemFullAt.linkedLt`) the bound is never reached: `spread_spreadsTo` gives the loop
without a bound (`Mem.SpreadsTo`), on which the machine's proof is an induction.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open LeanVM LeanVM.Parameters ProverAsm.Model.Execute

public section

variable {T : Type}

/-- **`spread` is its loop without a bound**, every linked cell below `used`. -/
theorem spread_spreadsTo {x : Mem T} (hl : ∀ c, (x.cells c).state = .linked → c < x.used)
    (c : Nat) (v : E) : Mem.SpreadsTo v [c] x (x.spread c v) :=
  Mem.spreadLoop_spreadsTo (x.used + 1) hl (by
    simp only [List.length_singleton]
    have := linkedCount_le_self x.cells x.used
    omega)

/-- A cell's links set to what they are: the same memory. -/
theorem setLinks_self (x : Mem T) (c : Nat) : x.setLinks c (x.links c) = x := by
  cases x
  simp only [Mem.setLinks, Mem.mk.injEq, true_and, and_true]
  funext i
  split <;> simp_all

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
