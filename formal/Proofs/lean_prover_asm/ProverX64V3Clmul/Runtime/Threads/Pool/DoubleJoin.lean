import ProverX64V3Clmul.Runtime.Threads.Pool.Balance

/-!
# One worker, two joins of one dispatch: the pool's balance allows it (threads, step 2)

A worker can join one dispatch twice (`Pool/SiteFeet.lean`): it reads the generation before the opening's bump lands,
joins once the opening's `0` has landed on the entry word, drains, exits, reads the new generation and joins again
while the entry word is still open. `double_join`: with one worker (`T = 2`), the entry word counting `0, 1, 1, 2, 2`
joins and `exited` `0, 0, 1, 1, 2` along the join, the exit, the second join and the second exit, the balance
(`Balance`) holds at each state, and at the end `exited` is the joins, `2`, more than the one worker. So neither the
pool's invariant nor the wait's end (`exited = joins`) bounds the joins by the workers; the bound the pool line proves
is `4 (T - 1)` (`joinsBounded_of`).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime

/-- **One worker joins one dispatch twice**, and the balance holds throughout. -/
theorem double_join {P : BitVec 64} {B G : Type} {S₀ S₁ S₂ S₃ S₄ : Sys MachineState DataMem B G}
    (e₀ : (wordsAt S₀.mem P).entry = 0) (x₀ : (wordsAt S₀.mem P).exited = 0)
    (e₁ : (wordsAt S₁.mem P).entry = 1) (x₁ : (wordsAt S₁.mem P).exited = 0)
    (e₂ : (wordsAt S₂.mem P).entry = 1) (x₂ : (wordsAt S₂.mem P).exited = 1)
    (e₃ : (wordsAt S₃.mem P).entry = 2) (x₃ : (wordsAt S₃.mem P).exited = 1)
    (e₄ : (wordsAt S₄.mem P).entry = 2) (x₄ : (wordsAt S₄.mem P).exited = 2) :
    Balance (fun _ ↦ False) 2 P S₀ ∧ Balance (· = 1) 2 P S₁ ∧ Balance (fun _ ↦ False) 2 P S₂ ∧
      Balance (· = 1) 2 P S₃ ∧ Balance (fun _ ↦ False) 2 P S₄ ∧
      (wordsAt S₄.mem P).exited = joins (wordsAt S₄.mem P).entry ∧ joins (wordsAt S₄.mem P).entry = 2 := by
  have hc : ∀ e, e < 3 → e < closedBit := fun e he ↦ by unfold closedBit; omega
  have hj : ∀ e, e < 3 → joins e = e := fun e he ↦ Nat.mod_eq_of_lt (hc e he)
  have b₀ : Balance (fun _ ↦ False) 2 P S₀ := by
    unfold Balance joinedAny joinedSet
    rw [e₀, x₀, hj 0 (by decide)]
    simp
  have same : ∀ j, j ≠ 1 → ((j = 1) ↔ False) := fun j h ↦ ⟨h, False.elim⟩
  have b₁ : Balance (· = 1) 2 P S₁ :=
    balance_join b₀ (i := 1) (by decide) (by decide) id rfl same (by rw [e₁, e₀]) (by rw [e₀]; exact hc 1 (by decide))
      (by rw [x₁, x₀])
  have b₂ : Balance (fun _ ↦ False) 2 P S₂ :=
    balance_exit b₁ (i := 1) (by decide) (by decide) rfl id (fun j h ↦ (same j h).symm) (by rw [e₂, e₁])
      (by rw [x₂, x₁])
  have b₃ : Balance (· = 1) 2 P S₃ :=
    balance_join b₂ (i := 1) (by decide) (by decide) id rfl same (by rw [e₃, e₂]) (by rw [e₂]; exact hc 2 (by decide))
      (by rw [x₃, x₂])
  have b₄ : Balance (fun _ ↦ False) 2 P S₄ :=
    balance_exit b₃ (i := 1) (by decide) (by decide) rfl id (fun j h ↦ (same j h).symm) (by rw [e₄, e₃])
      (by rw [x₄, x₃])
  exact ⟨b₀, b₁, b₂, b₃, b₄, by rw [e₄, x₄, hj 2 (by decide)], by rw [e₄, hj 2 (by decide)]⟩

end ProverAsm.Threads.Pool
