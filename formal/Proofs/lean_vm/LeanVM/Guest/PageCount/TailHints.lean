module

public import LeanVM.Guest.Mode.Hints
public import Spec.Data.AdviceHints
import all Spec.Data.AdviceHints
import Mathlib.Data.Nat.Notation

/-!
# The guest's hints from `main`'s last call on

`MainTail` gives the pcs of a halting run from `main`'s last call on. Two facts of the hint table at these pcs:

- **`call_hints`**: pc 12028 has one hint, the reservation of the callee's frame.
- **`tail_hints`**: no hint at these pcs pops a witness stream.

Both read the table in the kernel, so the file reads the table's bodies (`import all`); no other file has to.
-/

namespace LeanVM.Guest

open LeanVM.Prover.Exec (Hint)

/-- The pcs from `main`'s last call on, and the halting slot. -/
private def inTail (pc : ℕ) : Bool :=
  Nat.ble 12027 pc && Nat.blt pc 12048 || Nat.ble 46572 pc && Nat.blt pc 46760 || Nat.beq pc 524287

/-- The hint pops a witness stream. -/
private def pops : Hint → Bool
  | .witnessStack .. | .witnessHeap .. => true
  | _ => false

private theorem fns_tail : Data.adviceFns.all (fun f ↦ f.2.2.all fun e ↦ !inTail e.1 || e.2.all fun h ↦ !pops h) = true := by decide +kernel

private theorem tail_pops {pc : ℕ} (hpc : inTail pc = true) {h : Hint} (hh : h ∈ Mode.hintsAt Data.adviceHints pc) : pops h = false := by
  unfold Mode.hintsAt at hh
  split at hh
  · rename_i e he
    have hm := List.mem_of_find?_eq_some he
    have hp : e.1 = pc := by simpa using List.find?_some he
    rw [Data.adviceHints, List.mem_flatten] at hm
    obtain ⟨l, hl, hm⟩ := hm
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hl
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp fns_tail f hf) e hm
    rw [hp, hpc, Bool.not_true, Bool.false_or] at h1
    simpa using List.all_eq_true.mp h1 h hh
  · cases hh

public section

/-- **The one hint at pc 12028**: the callee's frame. -/
theorem call_hints : Mode.hintsAt Data.adviceHints 12028 = [.alloc 131 271] := by decide +kernel

/-- **No hint from `main`'s last call on pops a stream**: not in `main`'s last 21 instructions, not in `statement_digest`, not at the halting slot. -/
theorem tail_hints {pc : ℕ} (hpc : (12027 ≤ pc ∧ pc < 12048 ∨ 46572 ≤ pc ∧ pc < 46760) ∨ pc = 2 ^ 19 - 1) {h : Hint} (hh : h ∈ Mode.hintsAt Data.adviceHints pc) :
    (∀ s b n, h ≠ .witnessStack s b n) ∧ ∀ s p lo n, h ≠ .witnessHeap s p lo n := by
  have ht : inTail pc = true := by
    rcases hpc with hpc | rfl
    · simp only [inTail, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
      exact Or.inl hpc
    · rfl
  have hp := tail_pops ht hh
  constructor
  · rintro s b n rfl
    exact (Bool.false_ne_true hp.symm).elim
  · rintro s p lo n rfl
    exact (Bool.false_ne_true hp.symm).elim

end

end LeanVM.Guest
