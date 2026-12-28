module

public import ProverAsm.Contract.Prove.ReplayRowsOf
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The sizes of a published run

`layout_of`'s contract asks for a memory of at most `2^32` cells and tables of at most `2^30` rows. The serial observation of the run gives them (`run_sizes`): it covers at most
`2^28` cells and has at most `2^27` steps, one row each.
-/

namespace ProverAsm.Contract.Prove

open LeanVM LeanVM.Prover
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Segments (toExecution)
open ProverAsm.Model.Trace (Emit RowSet Rows Rec record)

/-- Each table holds at most `n` rows. -/
private def Few (n : Nat) (r : RowSet) : Prop :=
  (∃ l, r.xor.Holds l ∧ l.length ≤ n) ∧ (∃ l, r.mul.Holds l ∧ l.length ≤ n) ∧ (∃ l, r.set.Holds l ∧ l.length ≤ n) ∧ (∃ l, r.deref.Holds l ∧ l.length ≤ n) ∧
    (∃ l, r.jump.Holds l ∧ l.length ≤ n) ∧ ∃ l, r.keccak.Holds l ∧ l.length ≤ n

private theorem few_push {α : Type} {n : Nat} {r : Rows α} (v : α) : (∃ l, r.Holds l ∧ l.length ≤ n) → ∃ l, (r.push v).Holds l ∧ l.length ≤ n + 1 :=
  fun ⟨l, h, hl⟩ ↦ ⟨l ++ [v], h.push v, by simpa using hl⟩

private theorem few_succ {α : Type} {n : Nat} {r : Rows α} : (∃ l, r.Holds l ∧ l.length ≤ n) → ∃ l, r.Holds l ∧ l.length ≤ n + 1 := fun ⟨l, h, hl⟩ ↦ ⟨l, h, by omega⟩

private theorem few_step {n : Nat} (s : Rec) (e : Emit) (h : Few n s.rows) : Few (n + 1) (s.step e).rows := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨rows, bc, mc⟩ := s
  obtain ⟨pc, fp, ins, cells, fill, placed⟩ := e
  cases ins
  · exact ⟨few_push _ h1, few_succ h2, few_succ h3, few_succ h4, few_succ h5, few_succ h6⟩
  · exact ⟨few_succ h1, few_push _ h2, few_succ h3, few_succ h4, few_succ h5, few_succ h6⟩
  · exact ⟨few_succ h1, few_succ h2, few_push _ h3, few_succ h4, few_succ h5, few_succ h6⟩
  · exact ⟨few_succ h1, few_succ h2, few_succ h3, few_push _ h4, few_succ h5, few_succ h6⟩
  · exact ⟨few_succ h1, few_succ h2, few_succ h3, few_succ h4, few_push _ h5, few_succ h6⟩
  · exact ⟨few_succ h1, few_succ h2, few_succ h3, few_succ h4, few_succ h5, few_push _ h6⟩

private theorem few_record : ∀ (es : List Emit) (s : Rec) (n : Nat), Few n s.rows → Few (n + es.length) (record es s).rows
  | [], _, _, h => h
  | e :: es, s, n, h => by
    have := few_record es (s.step e) (n + 1) (few_step s e h)
    rw [List.length_cons, show n + (es.length + 1) = n + 1 + es.length by omega]
    exact this

private theorem few_new : Few 0 RowSet.new :=
  ⟨⟨[], Rows.holds_new, Nat.le_refl _⟩, ⟨[], Rows.holds_new, Nat.le_refl _⟩, ⟨[], Rows.holds_new, Nat.le_refl _⟩, ⟨[], Rows.holds_new, Nat.le_refl _⟩,
    ⟨[], Rows.holds_new, Nat.le_refl _⟩, ⟨[], Rows.holds_new, Nat.le_refl _⟩⟩

private theorem few_size {α β : Type} {n : Nat} {r : Rows α} (f : α → β) : (∃ l, r.Holds l ∧ l.length ≤ n) → ((r.toList.map f).toArray).size ≤ n :=
  fun ⟨l, h, hl⟩ ↦ by simpa [h.toList_eq] using hl

public section

variable {x : Input} {program : ProverAsm.Model.Shim.Program} {m : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}

/-- **The sizes that `layout_of` asks for.** -/
theorem run_sizes (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : SerialRun x program m y es) (bc mc : Array UInt32) :
    (toExecution y).mem.len.log2 ≤ 32 ∧ ∀ (t : ProverAsm.Model.Witness.Tables.Trace), t = (record es ⟨RowSet.new, bc, mc⟩).rows.toTables →
      ∀ n ∈ [t.xor.size, t.mul.size, t.set.size, t.deref.size, t.jump.size, t.keccak.size], n ≤ 2 ^ 30 := by
  obtain ⟨h1, h2, h3⟩ := prog_size hv hsp
  obtain ⟨b1, -⟩ := ProverAsm.Model.Segments.walk_end_bounds x.prog h3 h.frame h.start h.walk
  constructor
  · have hl : (toExecution y).mem.len = y.1.used.nextPowerOfTwo := rfl
    have h28 : y.1.used.nextPowerOfTwo ≤ 2 ^ 28 := by
      by_cases hu : 2 ≤ y.1.used
      · rw [ProverAsm.Commit.X64.Keep.npo_log hu]
        refine Nat.pow_le_pow_right (by decide) ?_
        have : (y.1.used - 1).log2 < 28 := (Nat.log2_lt (by omega)).2 (by omega)
        omega
      · have small : ∀ n ≤ 1, Nat.nextPowerOfTwo n = 1 := fun n hn ↦
          Nat.nextPowerOfTwo_eq_iff.2 ⟨hn, Nat.isPowerOfTwo_one, fun _ _ h ↦ Nat.pos_of_isPowerOfTwo h⟩
        rw [small _ (by omega)]
        decide
    rw [hl]
    by_cases h0 : y.1.used.nextPowerOfTwo = 0
    · rw [h0]
      decide
    · exact Nat.le_of_lt ((Nat.log2_lt h0).2 (by omega))
  · rintro t rfl
    obtain ⟨hso, -⟩ := ProverAsm.Model.Segments.startMem_facts h.frame h.start
    obtain ⟨m', -, hrun⟩ := ProverAsm.Model.Segments.runSteps_of_walk h3 h.start hso.1 h.walk h.rows 1
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun
    have hlen : es.length ≤ 2 ^ 27 := by
      have := (ProverAsm.Model.Execute.walkEmits_len (onePlan program) x.prog .never #[] m' (ProverAsm.Model.Segments.run0 (onePlan program)) (Nat.zero_le _)).1
      rw [← hrun.2, show ProverAsm.Model.Execute.maxSteps = 2 ^ 27 by decide] at this
      omega
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := few_record es ⟨RowSet.new, bc, mc⟩ 0 few_new
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    have key : ∀ {α β : Type} {r : Rows α} (f : α → β), (∃ l, r.Holds l ∧ l.length ≤ 0 + es.length) → ((r.toList.map f).toArray).size ≤ 2 ^ 30 :=
      fun f hr ↦ (few_size f hr).trans (by omega)
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
    · exact key _ k1
    · exact key _ k2
    · exact key _ k3
    · exact key _ k4
    · exact key _ k5
    · exact key _ k6

/-- An entry is at most the highest one. -/
theorem le_foldl_max (a : Array Nat) {i : Nat} (hi : i < a.size) : a[i] ≤ a.foldl max 0 := by
  have key : ∀ (l : List Nat) (b : Nat), b ≤ l.foldl max b ∧ ∀ v ∈ l, v ≤ l.foldl max b := fun l ↦ by
    induction l with
    | nil => exact fun b ↦ ⟨Nat.le_refl _, fun _ h ↦ absurd h List.not_mem_nil⟩
    | cons v l ih =>
      intro b
      obtain ⟨h1, h2⟩ := ih (max b v)
      refine ⟨(Nat.le_max_left _ _).trans h1, fun u hu ↦ ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact (Nat.le_max_right _ _).trans h1
      · exact h2 u hu
  rw [← Array.foldl_toList]
  exact (key a.toList 0).2 _ (by simp)

/-- **No cell's count passes the run's highest count**, whatever the pages. -/
theorem image_count_le (h : SerialRun x program m y es) (P i : Nat) : ((imageOf (pagedMem y P)).cell i).count ≤ y.1.counts := by
  obtain ⟨hso, -⟩ := ProverAsm.Model.Segments.startMem_facts h.frame h.start
  have hc := (ProverAsm.Model.Segments.walk_serialOk h.walk hso).2.1 i
  rw [imageOf_count]
  show (if i / ProverAsm.Model.Execute.page < P then (y.1.cells i).count else 0) ≤ _
  split
  · exact hc
  · exact Nat.zero_le _

end

#guard_axioms run_sizes
#guard_axioms image_count_le

end ProverAsm.Contract.Prove
