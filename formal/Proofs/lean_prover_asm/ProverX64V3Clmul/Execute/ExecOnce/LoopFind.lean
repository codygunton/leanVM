module

public import ProverX64V3Clmul.Execute.ExecOnce.NameHash
public import ProverAsm.Model.HashTable.Insert
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): what the lookup in `stream_of` finds

The probe for a name on the table's values, group by group, as the code runs it (525 to 551):

- `Seen t s n`: the groups before group `n` hold no `EMPTY` byte and no bucket of the key `s`;
- `Left t s n m`: the matches left in group `n` are the bits of `m`, those done hold other keys;
- `Seen.next`, `Seen.miss`: a group without the key, to the next one, or, with an `EMPTY` byte, the key is not in the
  map; `Seen.lt`: the probe ends, for a table with an `EMPTY` bucket (`exists_empty`);
- `Left.hit`: a match whose bucket holds the key gives its value; `Left.drop`: another key, its bit cleared.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Runtime.HashTable (RawTable ctrlEmpty h2)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (strFoldHash NoDeleted)

@[expose] public section

/-- Byte `j` of the probe's group `n` for `s`. -/
def grpB (t : RawTable String Nat) (s : String) (n j : Nat) : UInt8 := t.ctrl (t.probeAt (strFoldHash s) n + j)

/-- The bucket of byte `j` of the probe's group `n`. -/
def grpI (t : RawTable String Nat) (s : String) (n j : Nat) : Nat := (t.probeAt (strFoldHash s) n + j) &&& t.mask

/-- **The groups before `n`**: no `EMPTY` byte, no bucket of `s`. -/
structure Seen (t : RawTable String Nat) (s : String) (n : Nat) : Prop where
  noEmpty : ∀ n' < n, ∀ j < 16, grpB t s n' j ≠ ctrlEmpty
  noKey : ∀ n' < n, ∀ j < 16, t.Full (grpI t s n' j) → t.key (grpI t s n' j) ≠ s

/-- **The matches left in group `n`**: the bits of `m`. -/
structure Left (t : RawTable String Nat) (s : String) (n m : Nat) : Prop where
  sub : ∀ b, m.testBit b = true → b < 16 ∧ grpB t s n b = h2 (strFoldHash s)
  done : ∀ b < 16, grpB t s n b = h2 (strFoldHash s) → m.testBit b = false → t.key (grpI t s n b) ≠ s

end

public section

variable {t : RawTable String Nat} {tm : String → Option Nat} {s : String} {n : Nat}

theorem strFoldHash_lt (s : String) : strFoldHash s < 2 ^ 64 := foldStep_lt _ _

/-- **A table without `DELETED` bytes has an `EMPTY` bucket.** -/
theorem exists_empty (hr : t.Rep strFoldHash tm) (hd : NoDeleted t) : ∃ e ≤ t.mask, t.ctrl e = ctrlEmpty := by
  obtain ⟨e, he, hf⟩ := hr.exists_not_full
  refine ⟨e, he, (hr.ctrlOk e he).resolve_right fun h ↦ h.elim (fun h ↦ ?_) hf⟩
  unfold NoDeleted RawTable.count at hd
  have hm := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp hd) e (List.mem_range.mpr (by omega))
  simp [h] at hm

theorem Seen.zero (t : RawTable String Nat) (s : String) : Seen t s 0 :=
  ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

/-- **No match left**: the group holds no bucket of `s`. -/
theorem Left.none (hr : t.Rep strFoldHash tm) (h : Left t s n 0) :
    ∀ j < 16, t.Full (grpI t s n j) → t.key (grpI t s n j) ≠ s := fun j hj hf hk ↦ by
  obtain ⟨j', hj', hi, hc⟩ := hr.shape.byte_of_bucket (t.probeAt_le (strFoldHash s) n) hj
  have h2k : t.ctrl (grpI t s n j) = h2 (strFoldHash (t.key (grpI t s n j))) :=
    hr.h2Ok _ Nat.and_le_right hf
  rw [hk] at h2k
  refine h.done j' hj' (hc.trans h2k) (Nat.zero_testBit j') ?_
  show t.key ((t.probeAt (strFoldHash s) n + j') &&& t.mask) = s
  rw [hi]
  exact hk

/-- **The next group.** -/
theorem Seen.next (h : Seen t s n) (hk : ∀ j < 16, t.Full (grpI t s n j) → t.key (grpI t s n j) ≠ s)
    (he : ∀ j < 16, grpB t s n j ≠ ctrlEmpty) : Seen t s (n + 1) where
  noEmpty := fun n' hn ↦ by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h' | rfl
    · exact h.noEmpty n' h'
    · exact he
  noKey := fun n' hn ↦ by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h' | rfl
    · exact h.noKey n' h'
    · exact hk

/-- **A group with an `EMPTY` byte and without the key**: the key is not in the map. -/
theorem Seen.miss (hr : t.Rep strFoldHash tm) (h : Seen t s n)
    (hk : ∀ j < 16, t.Full (grpI t s n j) → t.key (grpI t s n j) ≠ s) {j : Nat} (hj : j < 16)
    (he : grpB t s n j = ctrlEmpty) : tm s = none := by
  cases hv : tm s with
  | none => rfl
  | some v =>
    obtain ⟨n1, -, j1, hj1, hf, hk1, hne⟩ := hr.reach s v hv
    rcases Nat.lt_trichotomy n1 n with h' | rfl | h'
    · exact absurd hk1 (h.noKey n1 h' j1 hj1 hf)
    · exact absurd hk1 (hk j1 hj1 hf)
    · exact absurd he (hne n h' j hj)

/-- **The probe ends**: a table with an `EMPTY` bucket has it in a group the probe reaches. -/
theorem Seen.lt (hr : t.Rep strFoldHash tm) (h : Seen t s n) (hE : ∃ e ≤ t.mask, t.ctrl e = ctrlEmpty) :
    n < t.mask + 1 := by
  obtain ⟨b, hb⟩ := hr.pow2
  by_cases h16 : 16 ≤ t.mask + 1
  · obtain ⟨e, he, hce⟩ := hE
    obtain ⟨n0, hn0, j, hj, hij⟩ := t.probeAt_covers hb h16 (strFoldHash s) he
    have hlt := Nat.div_le_self (t.mask + 1) 16
    by_contra hc
    refine h.noEmpty n0 (by omega) j hj ?_
    show t.ctrl (t.probeAt (strFoldHash s) n0 + j) = ctrlEmpty
    rw [hr.shape.ctrl_group h16 (t.probeAt_le _ n0) hj, hij, hce]
  · -- group `0` runs into the `EMPTY` byte after the buckets
    have hp := t.probeAt_le (strFoldHash s) 0
    by_contra hc
    refine h.noEmpty 0 (by omega) (t.mask + 1 - t.probeAt (strFoldHash s) 0) (by omega) ?_
    show t.ctrl (t.probeAt (strFoldHash s) 0 + (t.mask + 1 - t.probeAt (strFoldHash s) 0)) = ctrlEmpty
    rw [Nat.add_sub_cancel' (by omega)]
    exact hr.shape.ctrl_pad (by omega)

/-- A match's bucket is full. -/
theorem Left.full (hr : t.Rep strFoldHash tm) {m b : Nat} (h : Left t s n m) (hb : m.testBit b = true) :
    t.Full (grpI t s n b) := by
  obtain ⟨hb16, hc⟩ := h.sub b hb
  have hlt : (grpB t s n b).toNat < 0x80 := by
    rw [hc]
    exact RawTable.h2_lt (strFoldHash_lt s)
  have he := hr.shape.ctrl_full (t.probeAt_le (strFoldHash s) n) hb16 hlt
  show (t.ctrl (grpI t s n b)).toNat < 0x80
  exact lt_of_eq_of_lt (congrArg UInt8.toNat he.symm) hlt

/-- **The key found**: its bucket's value is the map's. -/
theorem Left.hit (hr : t.Rep strFoldHash tm) {m b : Nat} (h : Left t s n m) (hb : m.testBit b = true)
    (hk : t.key (grpI t s n b) = s) : tm s = some (t.val (grpI t s n b)) := by
  have hf : tm (t.key (grpI t s n b)) = some (t.val (grpI t s n b)) := hr.full _ Nat.and_le_right (h.full hr hb)
  rwa [hk] at hf

/-- **Another key**: the match `b` done, the others left. -/
theorem Left.drop {m m' b : Nat} (h : Left t s n m) (hk : t.key (grpI t s n b) ≠ s)
    (hm : ∀ i, m'.testBit i = (m.testBit i && decide (i ≠ b))) : Left t s n m' where
  sub := fun i hi ↦ h.sub i (by
    rw [hm, Bool.and_eq_true] at hi
    exact hi.1)
  done := fun i hi hc hn ↦ by
    by_cases hib : i = b
    · rw [hib]
      exact hk
    · refine h.done i hi hc ?_
      rw [hm, decide_eq_true hib, Bool.and_true] at hn
      exact hn

/-- **The group's matches**, from its mask of `h2` bytes. -/
theorem Left.start {m : Nat}
    (hm : ∀ i, m.testBit i = (decide (i < 16) && decide (grpB t s n i = h2 (strFoldHash s)))) : Left t s n m where
  sub := fun i hi ↦ by
    rw [hm, Bool.and_eq_true] at hi
    exact ⟨of_decide_eq_true hi.1, of_decide_eq_true hi.2⟩
  done := fun i hi hc hn ↦ by
    rw [hm, decide_eq_true hi, decide_eq_true hc] at hn
    cases hn

#guard_axioms Seen.miss
#guard_axioms Seen.lt
#guard_axioms Left.none
#guard_axioms Left.hit

end

end ProverX64V3Clmul.Execute.ExecOnce
