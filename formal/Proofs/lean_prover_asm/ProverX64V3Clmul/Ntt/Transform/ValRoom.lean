module

public import ProverAsm.Runtime.Counter
public import ProverX64V3Clmul.Ntt.Transform.Steps2
public import ProverX64V3Clmul.Ntt.Transform.ValTpWin

/-!
# The pool's counter has room at `transform`'s dispatches

`Pre.counterRoom`: `DrainSpecMachine`'s premise on the counter (`CounterRoom`) for a job of at most the window's rows,
from the entry alone: the window does not wrap around, so it has at most `2^61` rows, and the thread count is below
`2^60` (`Pre.T_lt`). The hand-over's and the deep pass's jobs have a task for a block of rows (`Pre.counterRoom_blocks`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open ProverAsm.Runtime

@[expose] public section

variable [NativeRustcX64.Host] {c : Call}

/-- The window has at most `2^61` rows: its words, `8` bytes each and one or more a row, do not wrap around. -/
theorem Pre.rows_le (h : Pre c) : c.a.windowRows ≤ 2 ^ 61 := by
  have hnw := h.win_noWrap
  have hle := Nat.le_mul_of_pos_right c.a.windowRows h.num_pos
  unfold NoWrap at hnw
  omega

/-- **The pool's counter has room** for a job of at most the window's rows. -/
theorem Pre.counterRoom (h : Pre c) {n : Nat} (hn : n ≤ c.a.windowRows) : CounterRoom c.T n 0 := by
  have hr := h.rows_le
  have hT := h.T_lt
  exact ⟨Nat.zero_le _, by omega⟩

/-- `Pre.counterRoom` for a job with a task for each `d` rows of the window. -/
theorem Pre.counterRoom_blocks (h : Pre c) (d : Nat) : CounterRoom c.T (c.a.windowRows / d) 0 :=
  h.counterRoom (Nat.div_le_self _ _)

end

#guard_axioms Pre.counterRoom
#guard_axioms Pre.counterRoom_blocks

end ProverX64V3Clmul.Ntt.Transform
