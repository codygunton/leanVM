module

public import ProverAsm.Model.Witness.Columns.Model
import ProverAsm.Heavy

/-!
# The witness does not depend on the memory fill's chunk

`build` takes the number of blocks that the memory fill hands out at once. The code takes it from the number of threads. **`build_chunk`**: the witness is the same for each chunk. So a text that says "for some `chunk > 0`, `build chunk … = some w`" names one witness `w` (`build_unique`), and may take any chunk for it.
-/

namespace ProverAsm.Model.Witness.Columns

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Prover

public section

private theorem fold_add {β : Type _} (f : Nat → β → β) (m k : Nat) (b : β) : Nat.fold (m + k) (fun i _ ↦ f i) b = Nat.fold k (fun i _ ↦ f (m + i)) (Nat.fold m (fun i _ ↦ f i) b) := by
  induction k with
  | zero => simp only [Nat.add_zero, Nat.fold_zero]
  | succ k ih => rw [← Nat.add_assoc, Nat.fold_succ, Nat.fold_succ, ih]

/-- Chunks of `c` tasks, one after the other, are the tasks one after the other. -/
private theorem fold_chunks {β : Type _} (f : Nat → β → β) (n : Nat) {c : Nat} (hc : 0 < c) (b : β) (m : Nat) :
    Nat.fold m (fun k _ b ↦ Nat.fold (min c (n - k * c)) (fun d _ b ↦ f (k * c + d) b) b) b = Nat.fold (min (m * c) n) (fun i _ ↦ f i) b := by
  induction m with
  | zero => rw [show min (0 * c) n = 0 by omega, Nat.fold_zero, Nat.fold_zero]
  | succ m ih =>
    rw [Nat.fold_succ, ih, Nat.succ_mul]
    by_cases h : m * c ≤ n
    · rw [Nat.min_eq_left h, show min (m * c + c) n = m * c + min c (n - m * c) by omega, fold_add]
    · rw [show n - m * c = 0 by omega, Nat.min_zero, show min (m * c + c) n = min (m * c) n by omega, Nat.fold_zero]

/-- **The fill of a large memory is the same for each chunk.** -/
theorem fillMemoryLarge_chunk {chunk chunk' : Nat} (h : 0 < chunk) (h' : 0 < chunk') (b : Bufs) (wins : Array Win) (gpow : Array K) (mem : Memory) : fillMemoryLarge chunk b wins gpow mem = fillMemoryLarge chunk' b wins gpow mem := by
  have key : ∀ {c : Nat}, 0 < c → fillMemoryLarge c b wins gpow mem = Nat.fold (mem.len / block) (fun i _ b ↦ fillBlock b wins gpow mem i) b := fun {c} hc ↦ by
    have e := fold_chunks (fun i b ↦ fillBlock b wins gpow mem i) (mem.len / block) hc b ((mem.len / block + c - 1) / c)
    have hm : mem.len / block ≤ (mem.len / block + c - 1) / c * c := by
      generalize mem.len / block = n
      have h1 := Nat.div_add_mod (n + c - 1) c
      have h2 := Nat.mod_lt (n + c - 1) hc
      rw [Nat.mul_comm] at h1
      omega
    rw [Nat.min_eq_right hm] at e
    exact e
  rw [key h, key h']

/-- **The witness is the same for each chunk.** -/
theorem build_chunk {chunk chunk' : Nat} (h : 0 < chunk) (h' : 0 < chunk') (fill : Nat → Nat → Array K) (r : Run) (l : StackLayout) : build chunk fill r l = build chunk' fill r l := by
  unfold build
  simp only [fillMemoryLarge_chunk h h']

/-- **One witness for all chunks.** -/
theorem build_unique {chunk chunk' : Nat} (h : 0 < chunk) (h' : 0 < chunk') {fill : Nat → Nat → Array K} {r : Run} {l : StackLayout} {w w' : StackWitness} (hw : build chunk fill r l = some w) (hw' : build chunk' fill r l = some w') : w = w' :=
  Option.some.inj (hw.symm.trans ((build_chunk h h' fill r l).trans hw'))

end

end ProverAsm.Model.Witness.Columns

#guard_axioms ProverAsm.Model.Witness.Columns.build_chunk
#guard_axioms ProverAsm.Model.Witness.Columns.build_unique
