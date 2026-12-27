module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.PlanCallees
public import ProverAsm.Runtime.X64.Topology.HashSet.Masks
import ProverAsm.Heavy
import Common.ByteArray

/-!
# The names' map as `reserve_rehash` fills it

- `bare`: a table's control bytes alone, as a table of the runtime's hash set, whose lemmas on the full buckets use no key.
- `next t n`: the full buckets of `t` from `n` on, the ones that the loop still has to move.
- `Fill`: the new table `u` while the loop fills it: it holds `mu`, and with the entries of the old buckets `rs` the old map.
  `Fill.start`, `Fill.step` and `Fill.done` are the loop's start, a bucket moved to the slot that `find_insert_slot` gives, and the end.
- `slotFrom_next`, `slotFrom_hit`: the probe's step and its end.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.StrRehash

open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Runtime.Topo (SetTab rest mem_rest rest_zero)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (strFoldHash foldStep NoDeleted)

@[expose] public section

/-- The names' table. -/
abbrev Tab : Type := RawTable String Nat

/-- A table's control bytes and counts. -/
def bare (t : Tab) : SetTab := ⟨t.mask, t.items, t.growth, t.ctrl, fun _ ↦ ⟨0, 0, 0⟩, fun _ ↦ ()⟩

/-- The full buckets from `n` on, in order. -/
def next (t : Tab) (n : Nat) : List Nat := rest (bare t) n

/-- The new table of `b` `EMPTY` buckets. -/
def new (b : Nat) : Tab where
  mask := b - 1
  items := 0
  growth := capOf (b - 1)
  ctrl _ := ctrlEmpty
  key _ := ""
  val _ := 0

/-- **The new table while the loop fills it**: `rs` are the old table's buckets still to move. -/
structure Fill (t : Tab) (mp : String → Option Nat) (b : Nat) (u : Tab) (mu : String → Option Nat) (rs : List Nat) : Prop where
  rep : u.Rep strFoldHash mu
  mask_eq : u.mask = b - 1
  map : mapFrom t mu rs = mp
  fresh : ∀ i ∈ rs, mu (t.key i) = none
  keys : (rs.map t.key).Nodup
  count : u.items + rs.length = t.items
  total : u.growth + u.items = capOf (b - 1)

end

public section

variable {t u : Tab} {mp mu : String → Option Nat} {b i s : Nat} {rs : List Nat}

/-- A name's bytes. -/
theorem name_len (s : String) : s.toUTF8.toList.length = s.utf8ByteSize := ByteArray.length_toList _

theorem bare_shape (h : t.Shape) : (bare t).Shape := ⟨h.pow2, h.ctrlOk, h.mirror⟩

theorem next_zero (t : Tab) : next t 0 = t.fullList := rest_zero

theorem next_mem {n j : Nat} : j ∈ next t n ↔ j ≤ t.mask ∧ t.Full j ∧ n ≤ j := mem_rest

/-! ## The hash -/

theorem foldStep_lt (h x : Nat) : foldStep h x < 2 ^ 64 := by
  unfold foldStep
  refine Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.div_lt_of_lt_mul ?_)
  exact Nat.mul_lt_mul'' (Nat.mod_lt _ (by decide)) (by decide)

theorem strFoldHash_lt (s : String) : strFoldHash s < 2 ^ 64 := foldStep_lt _ _

/-! ## The table while it is filled -/

theorem Fill.noDel (h : Fill t mp b u mu rs) : NoDeleted u := by
  have h1 := h.rep.growth
  have h2 := h.total
  rw [h.mask_eq] at h1
  unfold NoDeleted
  omega

/-- A bucket of a table without `DELETED` bytes is full or `EMPTY`. -/
theorem empty_of_noDel (hs : u.Shape) (hd : NoDeleted u) (hi : s ≤ u.mask) (hf : ¬ u.Full s) : u.ctrl s = ctrlEmpty := by
  rcases hs.ctrlOk s hi with h | h | h
  · exact h
  · have h1 := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp hd) s (List.mem_range.mpr (by omega))
    simp [h] at h1
  · exact absurd h hf

/-- **The start**: the new table is empty, and all full buckets are still to move. -/
theorem Fill.start (hr : t.Rep strFoldHash mp) (hb : ∃ n, b - 1 + 1 = 2 ^ n) (h3 : 3 ≤ b - 1) :
    Fill t mp b (new b) (fun _ ↦ none) (next t 0) where
  rep := rep_fresh hb (.inr h3) rfl rfl fun _ _ ↦ rfl
  mask_eq := rfl
  map := by rw [next_zero]; exact mapFrom_full hr
  fresh _ _ := rfl
  keys := by rw [next_zero]; exact fullList_keys_nodup hr
  count := by
    rw [next_zero, hr.items]
    exact Nat.zero_add _
  total := rfl

/-- **A bucket moved** to its insert slot. -/
theorem Fill.step (h : Fill t mp b u mu (i :: rs)) (hs : u.findInsertSlot (strFoldHash (t.key i)) = some s)
    (hc : t.items ≤ capOf (b - 1)) :
    Fill t mp b (u.setSlot s (t.key i) (t.val i) (h2 (strFoldHash (t.key i))))
      (fun k ↦ if k = t.key i then some (t.val i) else mu k) rs := by
  obtain ⟨h1, h2', -⟩ := h.rep.findInsertSlot_spec hs
  have he := empty_of_noDel h.rep.shape h.noDel h1 h2'
  have hcnt := h.count
  have htot := h.total
  have hk := h.keys
  rw [List.length_cons] at hcnt
  rw [List.map_cons, List.nodup_cons] at hk
  have hg : 0 < u.growth := by omega
  refine ⟨h.rep.insert (h.fresh i List.mem_cons_self) (strFoldHash_lt _) hs fun _ ↦ hg, h.mask_eq, h.map, fun j hj ↦ ?_, hk.2, ?_, ?_⟩
  · have hne : t.key j ≠ t.key i := fun e ↦ hk.1 (List.mem_map.mpr ⟨j, hj, e⟩)
    simp only [hne, ↓reduceIte]
    exact h.fresh j (List.mem_cons_of_mem _ hj)
  · show u.items + 1 + rs.length = t.items
    omega
  · show (if u.ctrl s = ctrlEmpty then u.growth - 1 else u.growth) + (u.items + 1) = _
    rw [ite_eq_left he]
    omega

/-! ## The probe -/

/-- **A group with no byte that is not full**: the probe goes on. -/
theorem slotFrom_next {f pos stride : Nat} (h : ∀ j < 16, (u.ctrl (pos + j)).toNat < 0x80) :
    u.slotFrom (f + 1) pos stride = u.slotFrom f ((pos + stride + 16) &&& u.mask) (stride + 16) := by
  have h1 : u.firstSpecial pos = none := List.find?_eq_none.mpr fun j hj ↦ by
    have := h j (List.mem_range.mp hj)
    simp only [decide_eq_true_eq]
    omega
  simp only [slotFrom, h1]

/-- The first byte that is not full. -/
theorem firstSpecial_eq {pos c : Nat} (hc : c < 16) (h1 : 0x80 ≤ (u.ctrl (pos + c)).toNat)
    (h2 : ∀ j < c, (u.ctrl (pos + j)).toNat < 0x80) : u.firstSpecial pos = some c := by
  obtain ⟨j, hj, h⟩ := firstSpecial_isSome hc h1
  obtain ⟨-, h3⟩ := firstSpecial_some h
  rcases Nat.lt_or_eq_of_le hj with h4 | rfl
  · exact absurd h3 (Nat.not_le.mpr (h2 j h4))
  · exact h

theorem slotFrom_hit {f pos stride c : Nat} (hc : c < 16) (h1 : 0x80 ≤ (u.ctrl (pos + c)).toNat)
    (h2 : ∀ j < c, (u.ctrl (pos + j)).toNat < 0x80) :
    u.slotFrom (f + 1) pos stride = some ((pos + c) &&& u.mask) := by
  simp only [slotFrom, firstSpecial_eq hc h1 h2]

end

end ProverX64V3Clmul.Execute.ExecOnce.StrRehash
