module

public import ProverAsm.Model.Layout.Verifier.Tables

/-!
# The verifier's tables and words are the specification's

The prover's calls into `verifier::layout` and `verifier::keccak` (`Tables.lean`, `Words.lean`)
against `Spec/Verifier/Layout.lean`:

- `tablesRs_eq`: `layout::tables()` is `tables`, table by table: the opcode, the columns, the padding
  row (`Table.padding`) and the flushes, each form the specification's with its terms in the
  `BTreeMap`'s key order (`FormRs.ofForm`, whose value is the form's, `FormRs.evaluate_ofForm`);
  `tablesFlushesRs_eq`: the coordinates the prover's `tables::flushes` makes of them;
- `globalColumnBasesRs_eq`, `tableLogFloorsRs_eq`, `tableWidthsRs_eq`, `gpowRs_eq` and the
  separators: the constants;
- `outputWordsRs_eq`, `inputWordsRs_eq`: a step's words, for every state, and the windows, words and
  lookups they read, on every index the Rust reads.

The tables are concrete: the kernel compares them (`decide +kernel`, so that no native axiom enters
the x64 footprint). The words hold for every state: their windows are compared on every
word by `decide`, and the rest is the same fold.

Part 1 of 6 of `ProverAsm.Model.Layout.Verifier.Equiv`, split so that the parts build side by side; `ProverAsm.Model.Layout.Verifier.Equiv` imports them.
-/

@[expose] public section

namespace ProverAsm.Model.Layout.Verifier

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

/-- Flushes are equal when their pushes and their pulls are. -/
theorem FlushesRs.ext' {a b : FlushesRs} (hpush : a.push = b.push) (hpull : a.pull = b.pull) :
    a = b := by
  cases a; cases b; simp only at hpush hpull; rw [hpush, hpull]

/-- Tuples `4i` to `4i + 3`. -/
def chunk {α : Type} (l : List α) (i : Nat) : List α := (l.drop (4 * i)).take 4

/-- A list is its first `k` chunks, then what follows them. -/
theorem eq_chunks_append {α : Type} (m : List α) :
    ∀ k, m = (List.range k).flatMap (chunk m) ++ m.drop (4 * k)
  | 0 => by simp
  | k + 1 => by
    have hdrop : m.drop (4 * (k + 1)) = (m.drop (4 * k)).drop 4 := by
      rw [List.drop_drop, Nat.mul_succ]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc, chunk,
      hdrop, List.take_append_drop]
    exact eq_chunks_append m k

/-- Two lists of at most `32` elements are equal when their eight chunks are. -/
theorem eq_of_chunks {α : Type} {l l' : List α} (hl : l.length ≤ 32) (hl' : l'.length ≤ 32)
    (h : ∀ i < 8, chunk l i = chunk l' i) : l = l' := by
  have hd : ∀ m : List α, m.length ≤ 32 → m = (List.range 8).flatMap (chunk m) := by
    intro m hm
    have := eq_chunks_append m 8
    rwa [List.drop_eq_nil_of_le (by omega), List.append_nil] at this
  rw [hd l hl, hd l' hl']
  exact List.flatMap_congr fun i hi ↦ h i (List.mem_range.mp hi)

end ProverAsm.Model.Layout.Verifier

end
