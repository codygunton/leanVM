import ProverX64V3Clmul.Runtime.Threads.Design.Run

/-!
# A state reached is a moment of a run

The start ghost's invariant is proved along runs (`∀ r k, InvR r k`: a worker's start is a prefix fact of the run,
`start_move`), and the state invariant is its corollary: a state reached from `S0` is the state at some moment `k` of
some run from `S0`, every moment before `k` a state of the path (`reachPre_run`).

- `exists_next`: every state has a next one as `Run.next` asks (a step, a flush, or nothing enabled, every buffer
  empty, the state kept);
- `reachPre_path`: a path to `S` is a finite prefix of such moves, its states before `S` not stopped;
- `reachPre_run`: the prefix goes on for ever by `exists_next`.
-/

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G}

/-- **A move of the run** from `S` to `S'` by the thread `w`: `Run.next`'s three cases. -/
def Nx (A : Arch L M B G) (w : Nat) (S S' : Sys L M B G) : Prop :=
  Step A w S S' ∨ Flush A w S S' ∨ (∀ i, ¬ Enabled A i S) ∧ (∀ i, S.buf i = []) ∧ S' = S

/-- **Every state has a next one**: a thread that can step steps, else a nonempty buffer flushes, else the state
stays. -/
theorem exists_next (S : Sys L M B G) : ∃ w S', Nx A w S S' := by
  by_cases he : ∃ i, Enabled A i S
  · obtain ⟨i, _, -, -, S', hs⟩ := he
    exact ⟨i, S', .inl hs⟩
  · by_cases hb : ∃ i, S.buf i ≠ []
    · obtain ⟨i, hi⟩ := hb
      exact ⟨i, _, .inr (.inl (.head hi))⟩
    · exact ⟨0, S, .inr (.inr ⟨fun i h ↦ he ⟨i, h⟩, fun i ↦ Classical.byContradiction (fun h ↦ hb ⟨i, h⟩),
        rfl⟩)⟩

/-- **A path to `S` is a finite prefix of moves**, each from a state not stopped. -/
theorem reachPre_path {Stp : L → Prop} {S0 S : Sys L M B G} (h : ReachPre A Stp S0 S) :
    ∃ (f : Nat → Sys L M B G) (w : Nat → Nat) (k : Nat), f 0 = S0 ∧ f k = S ∧
      ∀ n < k, NoStop Stp (f n) ∧ Nx A (w n) (f n) (f (n + 1)) := by
  induction h with
  | refl => exact ⟨fun _ ↦ S0, fun _ ↦ 0, 0, rfl, rfl, fun n hn ↦ absurd hn (Nat.not_lt_zero n)⟩
  | @tail S' S'' i _ hns hs ih =>
    obtain ⟨f, w, k, h0, hk, hf⟩ := ih
    refine ⟨fun n ↦ if n ≤ k then f n else S'', fun n ↦ if n < k then w n else i, k + 1,
      by simp only [Nat.zero_le, ↓reduceIte, h0], by simp only [show ¬ k + 1 ≤ k by omega, ↓reduceIte],
      fun n hn ↦ ?_⟩
    by_cases hnk : n < k
    · simp only [Nat.le_of_lt hnk, ↓reduceIte, hnk, show n + 1 ≤ k by omega]
      exact hf n hnk
    · obtain rfl : n = k := by omega
      simp only [Nat.le_refl, ↓reduceIte, Nat.lt_irrefl, show ¬ n + 1 ≤ n by omega, hk]
      exact ⟨hns, .inl hs⟩
  | @flush S' S'' i _ hns hs ih =>
    obtain ⟨f, w, k, h0, hk, hf⟩ := ih
    refine ⟨fun n ↦ if n ≤ k then f n else S'', fun n ↦ if n < k then w n else i, k + 1,
      by simp only [Nat.zero_le, ↓reduceIte, h0], by simp only [show ¬ k + 1 ≤ k by omega, ↓reduceIte],
      fun n hn ↦ ?_⟩
    by_cases hnk : n < k
    · simp only [Nat.le_of_lt hnk, ↓reduceIte, hnk, show n + 1 ≤ k by omega]
      exact hf n hnk
    · obtain rfl : n = k := by omega
      simp only [Nat.le_refl, ↓reduceIte, Nat.lt_irrefl, show ¬ n + 1 ≤ n by omega, hk]
      exact ⟨hns, .inr (.inl hs)⟩

open Classical in
/-- The run's continuation from `S`: each moment's next one by `exists_next`. -/
noncomputable def cont (A : Arch L M B G) (S : Sys L M B G) : Nat → Nat × Sys L M B G
  | 0 => (0, S)
  | n + 1 => let X := (cont A S n).2; (choose (exists_next (A := A) X), choose (choose_spec (exists_next (A := A) X)))

open Classical in
theorem cont_next (S : Sys L M B G) (n : Nat) : Nx A (cont A S (n + 1)).1 (cont A S n).2 (cont A S (n + 1)).2 :=
  choose_spec (choose_spec (exists_next (A := A) (cont A S n).2))

/-- **A state reached from `S0` before a stop is a moment of a run from `S0`**: the path, then on for ever; the
moments before it not stopped. -/
theorem reachPre_run {Stp : L → Prop} {S0 S : Sys L M B G} (h : ReachPre A Stp S0 S) :
    ∃ (r : Run A) (k : Nat), r.s 0 = S0 ∧ r.s k = S ∧ ∀ n < k, NoStop Stp (r.s n) := by
  obtain ⟨f, w, k, h0, hk, hf⟩ := reachPre_path h
  let s : Nat → Sys L M B G := fun n ↦ if n ≤ k then f n else (cont A S (n - k)).2
  let who : Nat → Nat := fun n ↦ if n < k then w n else (cont A S (n - k + 1)).1
  have hnx : ∀ n, Nx A (who n) (s n) (s (n + 1)) := fun n ↦ by
    by_cases hnk : n < k
    · simp only [s, who, Nat.le_of_lt hnk, ↓reduceIte, hnk, show n + 1 ≤ k by omega]
      exact (hf n hnk).2
    · have e : n + 1 - k = n - k + 1 := by omega
      have hsn : s n = (cont A S (n - k)).2 := by
        by_cases hn : n ≤ k
        · obtain rfl : n = k := by omega
          simp only [s, Nat.le_refl, ↓reduceIte, Nat.sub_self, hk]
          rfl
        · simp only [s, hn, ↓reduceIte]
      simp only [who, hnk, ↓reduceIte, hsn, s, show ¬ n + 1 ≤ k by omega, e]
      exact cont_next S (n - k)
  refine ⟨⟨s, who, fun n ↦ ?_⟩, k, by simp [s, h0], by simp [s, hk], fun n hn ↦ ?_⟩
  · rcases hnx n with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · simp only [s, Nat.le_of_lt hn, ↓reduceIte]
    exact (hf n hn).1

end ProverAsm.Threads.Inv.Gen
