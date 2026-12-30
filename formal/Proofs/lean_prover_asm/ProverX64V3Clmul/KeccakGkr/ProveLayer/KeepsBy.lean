module

public import ProverX64V3Clmul.Runtime.Publish

/-!
# What a walk leaves of a large frame, by its writes (x86-64)

`Runtime.keepsOff` asks each byte of a region for a write over it. `prove_layer`'s frame has `74480` bytes and its walks some hundred writes, so `keepsBy` asks each write whether it is in one of the ranges. `keepsBy_none` is `keepsOff_none` for it.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym

public section

/-- **The writes `mem` touch the first `n` bytes of region `r` only in the ranges `ws`**, a check: each write is whole in one of them. -/
@[expose] def keepsBy (r n : Nat) (ws : List (Nat × Nat)) (mem : List Write) : Bool :=
  mem.all fun w ↦ w.r != r || decide (n ≤ w.off) || ws.any fun ab ↦ decide (ab.1 ≤ w.off ∧ w.off + w.n ≤ ab.2)

theorem keepsBy_none {r n : Nat} {ws : List (Nat × Nat)} {mem : List Write} (h : keepsBy r n ws mem = true)
    {i : Nat} (hi : i < n) (hw : ∀ ab ∈ ws, ¬ (ab.1 ≤ i ∧ i < ab.2)) : findWrite r i mem = none := by
  induction mem with
  | nil => rfl
  | cons w mem ih =>
    simp only [keepsBy, List.all_cons, Bool.and_eq_true] at h
    rw [findWrite, ite_eq_right_of_eq_false _ _ (eq_false ?_)]
    · exact ih h.2
    · rintro ⟨hr, h1, h2⟩
      have h' := h.1
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, List.any_eq_true] at h'
      rcases h' with (h' | h') | ⟨ab, hab, h3, h4⟩
      · exact h' hr
      · omega
      · exact hw ab hab ⟨by omega, by omega⟩

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
