module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Model
public import ProverX64V3Clmul.Execute.WalkMem.RowCounts

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the row's counts in the model

A `KECCAK` row's access counts (`rowCounts`, `readCountsN`) are its reads' counts, each from the
counts after the reads before it, then its written cells', from the counts after the reads:

- `bumps l mc`: the counts `mc` after the reads or bumps of the cells `l` (`cntBump` in turn);
- `readCountsN_append`, `readCountsN_snoc`: the counts of `l₁ ++ l₂` are `l₁`'s, then `l₂`'s from
  `bumps l₁`;
- `readsAll_counts`: the reads' counts and the `Mem`'s counts after them (`readsAll`) are
  `readCountsN`'s and `bumps`'; `keccakReads_mem`: passing reads leave `readsAll`'s `Mem`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5

open ProverAsm.Model.Trace (cntBump readCountsN)
open ProverAsm.Model.Execute (Mem keccakReads)

@[expose] public section

variable {T : Type}

/-- The counts `mc` after the reads (or bumps) of the cells `l`, in turn. -/
def bumps (l : List Nat) (mc : Nat → Nat) : Nat → Nat := l.foldl cntBump mc

theorem bumps_snoc (l : List Nat) (x : Nat) (mc : Nat → Nat) :
    bumps (l ++ [x]) mc = cntBump (bumps l mc) x := by
  simp [bumps, List.foldl_append]

theorem readCountsN_length : ∀ (l : List Nat) (mc : Nat → Nat), (readCountsN l mc).length = l.length
  | [], _ => rfl
  | c :: l, mc => by simp [readCountsN, readCountsN_length l]

/-- **The counts of `l₁ ++ l₂`**: `l₁`'s, then `l₂`'s from the counts after `l₁`. -/
theorem readCountsN_append : ∀ (l₁ l₂ : List Nat) (mc : Nat → Nat),
    readCountsN (l₁ ++ l₂) mc = readCountsN l₁ mc ++ readCountsN l₂ (bumps l₁ mc)
  | [], _, _ => rfl
  | c :: l₁, l₂, mc => by
    simp only [List.cons_append, readCountsN]
    rw [readCountsN_append l₁ l₂ (cntBump mc c)]
    rfl

/-- **One more cell**: its count is the counts' after the cells before it. -/
theorem readCountsN_snoc (l : List Nat) (x : Nat) (mc : Nat → Nat) :
    readCountsN (l ++ [x]) mc = readCountsN l mc ++ [bumps l mc x] := by
  rw [readCountsN_append]
  rfl

/-- **The reads' counts** (`readsAll`): each read's count before it, `readCountsN`'s from the
`Mem`'s counts; the counts after them, `bumps`'. -/
theorem readsAll_counts : ∀ (m : Mem T) (l : List Nat),
    (readsAll m l).1.map (·.2) = readCountsN l m.cnt ∧ (readsAll m l).2.cnt = bumps l m.cnt
  | _, [] => ⟨rfl, rfl⟩
  | m, c :: l => by
    obtain ⟨h1, h2⟩ := readsAll_counts (m.read c).2.2 l
    rw [read_cnt] at h1 h2
    refine ⟨?_, h2⟩
    show (m.read c).2.1 :: (readsAll (m.read c).2.2 l).1.map (·.2) = _
    rw [h1, read_count_cnt]
    rfl

/-- **The `Mem` after passing reads** is `readsAll`'s. -/
theorem keccakReads_mem : ∀ (m : Mem T) (l : List Nat) {ws : List (LeanVM.Parameters.K ×
    LeanVM.Parameters.K)} {m' : Mem T}, keccakReads m l = .ok (ws, m') → m' = (readsAll m l).2
  | _, [], _, _, h => by cases h; rfl
  | m, c :: l, ws, m', h => by
    rw [keccakReads_cons] at h
    by_cases hc : (m.read c).1.c2 = 0
    · rw [ite_eq_right (not_not.2 hc)] at h
      rcases hk : keccakReads (m.read c).2.2 l with e | ⟨ws1, m1⟩ <;>
        simp only [hk, bind, Except.bind, pure, Except.pure, reduceCtorEq, Except.ok.injEq,
          Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact keccakReads_mem _ l hk
    · rw [ite_eq_left hc] at h
      cases h

/-- Entry `i < n` of `0..n` mapped. -/
theorem getD_range_map (f : Nat → Nat) {n i : Nat} (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Entry `i` past a list's length: `0`. -/
theorem getD_of_length_le (l : List Nat) {i : Nat} (h : l.length ≤ i) : l.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

/-- Entry `i` of `l₁ ++ l₂`: `l₁`'s below its length, else `l₂`'s past it. -/
theorem getD_append (l₁ l₂ : List Nat) (i : Nat) :
    (l₁ ++ l₂).getD i 0 = if i < l₁.length then l₁.getD i 0 else l₂.getD (i - l₁.length) 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega : l₁.length ≤ i)]

end

end ProverX64V3Clmul.Execute.WalkMem.E5
