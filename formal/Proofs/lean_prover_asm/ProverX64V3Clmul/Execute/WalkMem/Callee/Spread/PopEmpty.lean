module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Probe
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.EraseRep

/-!
# `Mem::spread`: the links' probe ends

`hasEmpty_of_gen`: the links' table as hashbrown's generic one (`GenTableAt`) has an `EMPTY`
bucket (`growth_left + items + DELETED = capacity < buckets`, `rep_exists_empty`), and the probe
sequence from any hash reaches a group holding it within the buckets' count (`probeAt_covers`; a
table of fewer than 16 buckets has its padding byte `EMPTY` in the first group). The groups'
positions as `group_loop` steps them (`stepPos`) are the generic probe sequence's
(`stepPos_probeAt`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegWalk (GenTableAt)

public section

/-- **`stepPos` is the probe sequence**: from group `m` with its stride, `n` steps on. -/
theorem stepPos_probeAt {K V : Type} (g : HashTable.RawTable K V) (h : Nat) :
    ∀ n m, stepPos g.mask n (g.probeAt h m) (16 * m) = g.probeAt h (m + n)
  | 0, _ => rfl
  | n + 1, m => by
    show stepPos g.mask n ((g.probeAt h m + 16 * m + 16) &&& g.mask) (16 * m + 16) = _
    rw [show (g.probeAt h m + 16 * m + 16) &&& g.mask = g.probeAt h (m + 1) from rfl,
      show 16 * m + 16 = 16 * (m + 1) by omega, stepPos_probeAt g h n (m + 1), Nat.add_right_comm]
    rfl

/-- **A table holding a map has an `EMPTY` bucket**: the full and `DELETED` ones are at most the
capacity, below the buckets' count. -/
theorem rep_exists_empty {K V : Type} [DecidableEq K] {hash : K → Nat}
    {g : HashTable.RawTable K V} {mp : K → Option V} (hr : g.Rep hash mp) :
    ∃ e ≤ g.mask, g.ctrl e = HashTable.ctrlEmpty := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hcap := HashTable.RawTable.capOf_lt g.mask
  have hg := hr.growth
  have hit := hr.items
  have e1 : g.count none = ((List.range (g.mask + 1)).filter fun i ↦ decide (g.Full i)).length :=
    rfl
  have e2 : g.count (some HashTable.ctrlDeleted) =
      ((List.range (g.mask + 1)).filter fun i ↦ !decide (g.Full i)).length := by
    show ((List.range (g.mask + 1)).filter fun i ↦ g.ctrl i == HashTable.ctrlDeleted).length = _
    congr 1
    refine List.filter_congr fun i hi ↦ ?_
    have hi' := List.mem_range.1 hi
    simp only [HashTable.RawTable.Full]
    rcases hr.ctrlOk i (by omega) with h | h | h
    · exact absurd h (hno i (by omega))
    · rw [h]; decide
    · have hne : g.ctrl i ≠ HashTable.ctrlDeleted := fun he ↦ by
        have h' : (g.ctrl i).toNat < 0x80 := h
        rw [he] at h'; exact absurd h' (by decide)
      simp [h, hne]
  have hsplit := List.length_eq_length_filter_add (l := List.range (g.mask + 1))
    (fun i ↦ decide (g.Full i))
  rw [List.length_range] at hsplit
  omega

/-- **The links' probe ends**: a group of the probe sequence from any hash, within the buckets'
count, holds an `EMPTY` byte. -/
theorem hasEmpty_of_gen {d : DataMem} {a ctrl : BitVec 64} {t : LinkT}
    (hg : GenTableAt 32 HashTable.enc32 HashTable.foldHash32 UInt32.toNat d a ctrl t) (h : Nat) :
    ∃ n < t.mask + 1, HasEmpty t (stepPos t.mask n (h &&& t.mask) 0) := by
  obtain ⟨g, -, hm, -, hc, -, -, mp, hr, -⟩ := hg
  have hs := hr.shape
  obtain ⟨e, he, hee⟩ := rep_exists_empty hr
  obtain ⟨b, hb⟩ := hr.pow2
  have hsp : ∀ n, stepPos t.mask n (h &&& t.mask) 0 = g.probeAt h n := fun n ↦ by
    have := stepPos_probeAt g h n 0
    rw [Nat.mul_zero, Nat.zero_add, show g.probeAt h 0 = h &&& g.mask from rfl, hm] at this
    exact this
  by_cases h16 : 16 ≤ g.mask + 1
  · obtain ⟨n, hn, j, hj, hnj⟩ := HashTable.RawTable.probeAt_covers hb h16 h he
    refine ⟨n, by have := Nat.div_le_self (g.mask + 1) 16; omega, j, hj, ?_⟩
    rw [hsp, ← hc, hs.ctrl_group h16 (HashTable.RawTable.probeAt_le g h n) hj, hnj, hee]
    rfl
  · have hp := HashTable.RawTable.probeAt_le g h 0
    refine ⟨0, by omega, g.mask + 1 - g.probeAt h 0, by omega, ?_⟩
    rw [hsp, ← hc, show g.probeAt h 0 + (g.mask + 1 - g.probeAt h 0) = g.mask + 1 by omega,
      hs.ctrl_pad (by omega)]
    rfl

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
