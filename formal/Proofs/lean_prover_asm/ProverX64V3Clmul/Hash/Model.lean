module

public import ProverAsm.Runtime.HashTableRehash
public import ProverX64V3Clmul.Hash.Ctx

/-!
# The links' `reserve_rehash`: the resize's tables

The resize copies the old table `t`'s full buckets in order into a new table of `EMPTY` bytes
(`N0 mask`). After the buckets below `nx` the new table is `cur t mask nx`: `insertFrom` of the
full buckets below `nx` (`done t nx`). `cur_rep`: it holds their entries; `cur_succ`: past a full
bucket, one more `setSlot`; `cur_final`: past the last bucket, it holds `t`'s map, its
`growth_left` the capacity less the items.
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable

@[expose] public section

/-- The value of an empty bucket. -/
def zeroVal : Vector UInt8 28 := Vector.replicate 28 0

/-- A new table of `mask + 1` buckets, all `EMPTY`. -/
def N0 (mask : Nat) : Tab := ⟨mask, 0, capOf mask, fun _ ↦ ctrlEmpty, fun _ ↦ 0, fun _ ↦ zeroVal⟩

/-- The full buckets below `nx`, in order. -/
def done (t : Tab) (nx : Nat) : List Nat := t.fullList.filter (· < nx)

/-- The new table after the full buckets below `nx`. -/
def cur (t : Tab) (mask nx : Nat) : Tab := insertFrom foldHash32 t (N0 mask) (done t nx)

end

public section

variable {t : Tab} {m : UInt32 → Option (Vector UInt8 28)}

theorem foldHash32_lt (k : UInt32) : foldHash32 k < 2 ^ 64 := by
  unfold foldHash32 ProverAsm.Model.Segments.foldHash
  have hk : k.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hp : k.toNat % 2 ^ 32 * 0x9e3779b97f4a7c15 < 2 ^ 128 := by
    calc _ < 2 ^ 32 * 0x9e3779b97f4a7c15 := Nat.mul_lt_mul_of_pos_right hk (by decide)
      _ ≤ 2 ^ 128 := by decide
  exact Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.div_lt_of_lt_mul (by omega))

theorem insertFrom_append (src : Tab) :
    ∀ (l1 l2 : List Nat) (t : Tab), insertFrom foldHash32 src t (l1 ++ l2) =
      insertFrom foldHash32 src (insertFrom foldHash32 src t l1) l2
  | [], _, _ => rfl
  | i :: l1, l2, t => by
    simp only [List.cons_append, insertFrom]
    exact insertFrom_append src l1 l2 _

theorem insertFrom_mask (src : Tab) :
    ∀ (l : List Nat) (t : Tab), (insertFrom foldHash32 src t l).mask = t.mask
  | [], _ => rfl
  | i :: l, t => by simp only [insertFrom]; rw [insertFrom_mask src l]; rfl

theorem insertFrom_items (src : Tab) :
    ∀ (l : List Nat) (t : Tab), (insertFrom foldHash32 src t l).items = t.items + l.length
  | [], _ => rfl
  | i :: l, t => by
    simp only [insertFrom]; rw [insertFrom_items src l]; simp [setSlot]; omega

/-- `insertFrom` writes no `DELETED` byte. -/
theorem insertFrom_noDel (src : Tab) :
    ∀ (l : List Nat) (t : Tab), (∀ j, t.ctrl j ≠ ctrlDeleted) →
      ∀ j, (insertFrom foldHash32 src t l).ctrl j ≠ ctrlDeleted
  | [], _, h => h
  | i :: l, t, h => by
    simp only [insertFrom]
    refine insertFrom_noDel src l _ fun j => ?_
    simp only [setSlot]
    split
    · exact h2_ne_deleted (foldHash32_lt _)
    · exact h j

theorem filter_range_lt (p : Nat → Bool) (b : Nat) :
    ∀ n, ((List.range n).filter p).filter (fun i => decide (i < b)) = (List.range (min n b)).filter p
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.filter_append, filter_range_lt p b n]
    by_cases hb : n < b
    · rw [show min (n + 1) b = min n b + 1 by omega, show min n b = n by omega, List.range_succ,
        List.filter_append]
      congr 1
      by_cases hp : p n <;> simp [hp, hb]
    · rw [show min (n + 1) b = min n b by omega]
      by_cases hp : p n <;> simp [hp, hb]

theorem done_eq (t : Tab) (nx : Nat) :
    done t nx = (List.range (min (t.mask + 1) nx)).filter fun i => decide (t.Full i) :=
  filter_range_lt _ _ _

theorem done_succ (t : Tab) (nx : Nat) :
    done t (nx + 1) = done t nx ++ (if t.Full nx ∧ nx ≤ t.mask then [nx] else []) := by
  rw [done_eq, done_eq]
  by_cases h : nx ≤ t.mask
  · rw [show min (t.mask + 1) (nx + 1) = min (t.mask + 1) nx + 1 by omega,
      show min (t.mask + 1) nx = nx by omega, List.range_succ, List.filter_append]
    by_cases hf : t.Full nx <;> simp [hf, h]
  · rw [show min (t.mask + 1) (nx + 1) = min (t.mask + 1) nx by omega]
    simp [h]

/-- No full bucket in `[a, b)`: the same buckets done. -/
theorem done_gap (t : Tab) {a b : Nat} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → i ≤ t.mask → ¬ t.Full i) : done t b = done t a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, done_succ, ih (by omega) fun i h1 h2 h3 => h i h1 (by omega) h3]
    have : ¬ (t.Full (a + k) ∧ a + k ≤ t.mask) := fun ⟨hf, hm⟩ => h (a + k) (by omega) (by omega) hm hf
    simp [this]

theorem done_all (t : Tab) {b : Nat} (hb : t.mask < b) : done t b = t.fullList := by
  rw [done_eq, show min (t.mask + 1) b = t.mask + 1 by omega]
  rfl

theorem fullList_length (t : Tab) : t.fullList.length = t.count none := rfl

theorem N0_rep {mask : Nat} (hp : ∃ b, mask + 1 = 2 ^ b) (h3 : 3 ≤ mask) :
    (N0 mask).Rep foldHash32 (fun _ ↦ none) :=
  rep_fresh hp (.inr h3) rfl rfl fun _ _ ↦ rfl

theorem done_sub (t : Tab) (nx : Nat) : (done t nx).Sublist t.fullList := List.filter_sublist

theorem cur_mask (t : Tab) (mask nx : Nat) : (cur t mask nx).mask = mask := insertFrom_mask _ _ _

theorem cur_items (t : Tab) (mask nx : Nat) : (cur t mask nx).items = (done t nx).length := by
  simp [cur, insertFrom_items, N0]

/-- **The new table after the buckets below `nx` holds their entries.** -/
theorem cur_rep (hr : t.Rep foldHash32 m) {mask : Nat} (hp : ∃ b, mask + 1 = 2 ^ b) (h3 : 3 ≤ mask)
    (hcap : t.items ≤ capOf mask) (nx : Nat) :
    (cur t mask nx).Rep foldHash32 (mapFrom t (fun _ ↦ none) (done t nx)) := by
  refine insertFrom_rep t foldHash32_lt _ _ _ (N0_rep hp h3) (fun _ _ => rfl)
    ((done_sub t nx).map t.key |>.nodup (fullList_keys_nodup hr)) ?_
  have h1 := (done_sub t nx).length_le
  rw [fullList_length, ← hr.items] at h1
  show _ ≤ capOf mask
  omega

/-- **Past a full bucket**: one more `setSlot`, at the new table's insert slot for the bucket's key. -/
theorem cur_succ (t : Tab) (mask : Nat) {nx : Nat} (hf : t.Full nx) (hm : nx ≤ t.mask) :
    cur t mask (nx + 1) = (cur t mask nx).setSlot
      (((cur t mask nx).findInsertSlot (foldHash32 (t.key nx))).getD 0) (t.key nx) (t.val nx)
      (h2 (foldHash32 (t.key nx))) := by
  unfold cur
  rw [done_succ, if_pos (c := t.Full nx ∧ nx ≤ t.mask) (show t.Full nx ∧ nx ≤ t.mask from ⟨hf, hm⟩), insertFrom_append]
  rfl

/-- **Past the last bucket**: the new table holds `t`'s map, its `growth_left` the capacity less
the items. -/
theorem cur_final (hr : t.Rep foldHash32 m) {mask : Nat} (hp : ∃ b, mask + 1 = 2 ^ b) (h3 : 3 ≤ mask)
    (hcap : t.items ≤ capOf mask) {nx : Nat} (hnx : t.mask < nx) :
    (cur t mask nx).Rep foldHash32 m ∧ (cur t mask nx).items = t.items ∧
      (cur t mask nx).growth = capOf mask - t.items ∧ (cur t mask nx).mask = mask := by
  have hrep := cur_rep hr hp h3 hcap nx
  rw [done_all t hnx, mapFrom_full hr] at hrep
  have hit : (cur t mask nx).items = t.items := by
    rw [cur_items, done_all t hnx, fullList_length, ← hr.items]
  have hdel : (cur t mask nx).count (some ctrlDeleted) = 0 := by
    rw [count_some_eq, count_all_false _ (fun c ↦ c == ctrlDeleted)]
    intro j _
    have := insertFrom_noDel t (done t nx) (N0 mask) (fun _ => show ctrlEmpty ≠ ctrlDeleted by decide) j
    simpa [cur] using this
  have hg := hrep.growth
  rw [hdel, hit, cur_mask] at hg
  exact ⟨hrep, hit, by omega, cur_mask _ _ _⟩

end

end ProverX64V3Clmul.Hash
