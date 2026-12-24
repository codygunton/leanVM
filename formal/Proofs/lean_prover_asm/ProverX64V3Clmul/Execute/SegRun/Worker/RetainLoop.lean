module

public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainKit

/-!
# The segment worker: the `retain` loops' iterator

hashbrown's full-bucket iterator (`Iter`, `RtCur`) as the loops' ghosts step it, apart from the
machine:

- `iter_start`: at the first group (`group0` to a head);
- `next_grp`, `iter_next`: a group with no full bucket left to the next (`groupA`, `groupB`);
- `cur_of`: the first full bucket left in a group (to `bucketA`, `bucketB`);
- `iter_after`: past the bucket, kept or erased (back to the head).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (foldHash)
open ProverAsm.Runtime.HashTable (RawTable)

public section

variable {t0 : RawTable Nat Cell} {ctrl : BitVec 64}

/-- A group below the last of a power-of-two table is whole: `16 a ≤ mask` gives `16 a + 16 ≤
mask + 1`. -/
theorem pow2_group {m a n : Nat} (hm : m + 1 = 2 ^ n) (ha1 : 0 < a) (ha : 16 * a ≤ m) : 16 * a + 16 ≤ m + 1 := by
  have hn : 4 ≤ n := by
    by_contra h
    have : 2 ^ n ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have e : 2 ^ n = 16 * 2 ^ (n - 4) := by
    rw [show 16 = 2 ^ 4 from rfl, ← Nat.pow_add, Nat.add_sub_cancel' hn]
  omega

/-- `-5 j` as the walks compute it. -/
theorem neg5 (j : Nat) : 0#64 - BitVec.ofNat 64 (5 * j) = -(BitVec.ofNat 64 j * 5#64) := by
  rw [BitVec.zero_sub, BitVec.ofNat_mul, BitVec.mul_comm]

/-- **The iterator at the first group.** -/
theorem iter_start {m : Nat → Option Cell} (hr : t0.Rep foldHash m) {g : Nat → BitVec 64}
    (hi0 : t0.items ≠ 0) (hi64 : t0.items < 2 ^ 64) (hg64 : t0.growth < 2 ^ 64)
    (h77 : (g 77).toNat % 2 ^ 16 = fullBits t0 0) (h75 : g 75 = ctrl + BitVec.ofNat 64 16)
    (h76 : g 76 = ctrl) (h72 : g 72 = BitVec.ofNat 64 t0.items)
    (h70 : g 70 = BitVec.ofNat 64 t0.items) (h71 : g 71 = BitVec.ofNat 64 t0.growth) :
    Iter t0 ctrl g 0 0 0 where
  j0le := by omega
  grp := by omega
  more := by rw [← items_eq hr]; omega
  vis := by simp
  bits := by rw [h77]; simp
  next := h75
  base := by rw [h76]; simp
  left := by rw [h72, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]; rfl
  items := by rw [h70, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]; rfl
  growth := by rw [h71, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg64]; rfl

section
variable {m : Nat → Option Cell} {g : Nat → BitVec 64} {G j0 v : Nat}
  (hI : Iter t0 ctrl g G j0 v)
include hI

/-- The `v`-th full bucket is at `16 G + j0` or after. -/
theorem next_ge {i : Nat} (hi : t0.fullList[v]? = some i) : 16 * G + j0 ≤ i := by
  by_contra hlt
  have hm : i ∈ t0.fullList.take v := by
    rw [hI.vis, take_filter_lt fullList_sorted, List.mem_filter]
    exact ⟨List.mem_of_getElem? hi, by simpa using (by omega : i < 16 * G + j0)⟩
  exact not_mem_take_get fullList_nodup hi hm

/-- **A group with no full bucket from `j0`** is not the last: the next is whole. -/
theorem next_grp (hr : t0.Rep foldHash m) (hz : fullBits t0 G >>> j0 <<< j0 = 0) : 16 * (G + 1) + 16 ≤ t0.mask + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, t0.fullList[v]? = some i :=
    ⟨_, List.getElem?_eq_getElem hI.more⟩
  obtain ⟨hil, hif⟩ := of_mem_fullList (List.mem_of_getElem? hi)
  have hge := next_ge hI hi
  have hgr : 16 * (G + 1) ≤ i := by
    by_contra hlt
    have hb := fullBits_testBit t0 G (i - 16 * G)
    rw [show 16 * G + (i - 16 * G) = i by omega] at hb
    have h1 : (fullBits t0 G >>> j0 <<< j0).testBit (i - 16 * G) = true := by
      rw [testBit_shr_shl, hb]
      simp [show j0 ≤ i - 16 * G by omega, show i - 16 * G < 16 by omega, hil, hif]
    rw [hz] at h1
    simp at h1
  obtain ⟨n, hn⟩ := hr.pow2
  exact pow2_group hn (by omega) (by omega)

/-- **The next group**: no full bucket of `G` from `j0`, the ghosts the next group's. -/
theorem iter_next (hr : t0.Rep foldHash m) (hz : fullBits t0 G >>> j0 <<< j0 = 0) {g' : Nat → BitVec 64}
    (h77 : (g' 77).toNat % 2 ^ 16 = fullBits t0 (G + 1))
    (h75 : g' 75 = BitVec.ofNat 64 16 + g 75)
    (h76 : g' 76 = BitVec.ofNat 64 18446744073709550976 + g 76) (h72 : g' 72 = g 72)
    (h70 : g' 70 = g 70) (h71 : g' 71 = g 71) : Iter t0 ctrl g' (G + 1) 0 v where
  j0le := by omega
  grp := by have := next_grp hI hr hz; omega
  more := hI.more
  vis := by
    rw [hI.vis]
    refine (congrArg List.length (filter_lt_eq (a := 16 * G + j0) (b := 16 * (G + 1) + 0)
      (by have := hI.j0le; omega) fun x hx ⟨hxa, hxb⟩ ↦ ?_)).symm
    obtain ⟨hxl, hxf⟩ := of_mem_fullList hx
    have hb := fullBits_testBit t0 G (x - 16 * G)
    rw [show 16 * G + (x - 16 * G) = x by omega] at hb
    have h1 : (fullBits t0 G >>> j0 <<< j0).testBit (x - 16 * G) = true := by
      rw [testBit_shr_shl, hb]
      simp [show j0 ≤ x - 16 * G by omega, show x - 16 * G < 16 by omega, hxl, hxf]
    rw [hz] at h1
    simp at h1
  bits := by rw [h77, Nat.shiftRight_zero, Nat.shiftLeft_zero]
  next := by
    rw [h75, hI.next, show 16 * (G + 1 + 1) = 16 * (G + 1) + 16 by ring, BitVec.ofNat_add,
      BitVec.add_comm (BitVec.ofNat 64 16), BitVec.add_assoc]
  base := by
    rw [h76, hI.base, show 640 * (G + 1) = 640 * G + 640 by ring, BitVec.ofNat_add,
      show BitVec.ofNat 64 18446744073709550976 = -BitVec.ofNat 64 640 from by decide]
    rw [← BitVec.sub_sub, BitVec.sub_eq_add_neg (ctrl - BitVec.ofNat 64 (640 * G))]
    exact BitVec.add_comm _ _
  left := by rw [h72]; exact hI.left
  items := by rw [h70]; exact hI.items
  growth := by rw [h71]; exact hI.growth

/-- **The bucket the iterator stops at**: the first full one of `G` from `j0`, the `v`-th. -/
theorem cur_of {j : Nat} (hj0 : j0 ≤ j) (hj : j < 16) (hbit : (fullBits t0 G).testBit j = true)
    (hfirst : ∀ j', j0 ≤ j' → j' < j → (fullBits t0 G).testBit j' = false) {g' : Nat → BitVec 64}
    (h79 : g' 79 = -(BitVec.ofNat 64 j * 5#64)) : RtCur t0 g' G j0 v j where
  ge := hj0
  lt := hj
  bit := hbit
  first := hfirst
  nth := by
    have hb := fullBits_testBit t0 G j
    rw [hbit] at hb
    simp only [Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨-, hil, hif⟩ := hb
    refine fullList_get ?_ hil hif
    rw [hI.vis]
    refine (congrArg List.length (filter_lt_eq (a := 16 * G + j0) (b := 16 * G + j) (by omega)
      fun x hx ⟨hxa, hxb⟩ ↦ ?_)).symm
    obtain ⟨hxl, hxf⟩ := of_mem_fullList hx
    have := hfirst (x - 16 * G) (by omega) (by omega)
    rw [fullBits_testBit, show 16 * G + (x - 16 * G) = x by omega] at this
    simp [show x - 16 * G < 16 by omega, hxl, hxf] at this
  g79 := by rw [h79, neg5]

/-- **Past the bucket**: the iterator from `j + 1`, one more full bucket visited. -/
theorem iter_after (hr : t0.Rep foldHash m) {j : Nat} (hc : RtCur t0 g G j0 v j) (hmore : v + 1 < t0.fullList.length)
    {g' : Nat → BitVec 64}
    (h77 : (g' 77).toNat % 2 ^ 16 = fullBits t0 G >>> (j + 1) <<< (j + 1))
    (h72 : g' 72 = g 72 - 1#64) (h75 : g' 75 = g 75) (h76 : g' 76 = g 76)
    (h70 : (g' 70).toNat = (retainTo t0 (v + 1)).items)
    (h71 : (g' 71).toNat = (retainTo t0 (v + 1)).growth) :
    Iter t0 ctrl g' G (j + 1) (v + 1) where
  j0le := hc.lt
  grp := hI.grp
  more := hmore
  vis := by
    have hm : 16 * G + j ∈ t0.fullList := List.mem_of_getElem? hc.nth
    rw [show 16 * G + (j + 1) = 16 * G + j + 1 by omega, filter_lt_succ hm fullList_nodup]
    congr 1
    rw [hI.vis]
    refine (congrArg List.length (filter_lt_eq (a := 16 * G + j0) (b := 16 * G + j)
      (by have := hc.ge; omega) fun x hx ⟨hxa, hxb⟩ ↦ ?_)).symm
    obtain ⟨hxl, hxf⟩ := of_mem_fullList hx
    have hj16 := hc.lt
    have := hc.first (x - 16 * G) (by omega) (by omega)
    rw [fullBits_testBit, show 16 * G + (x - 16 * G) = x by omega] at this
    simp [show x - 16 * G < 16 by omega, hxl, hxf] at this
  bits := h77
  next := by rw [h75]; exact hI.next
  base := by rw [h76]; exact hI.base
  left := by
    have hl := hI.left
    have hv := hI.more
    rw [← items_eq hr] at hmore hv
    have hpos : 1 ≤ (g 72).toNat := by omega
    rw [h72, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simpa using hpos), hl]
    simp only [BitVec.toNat_ofNat]
    omega
  items := h70
  growth := h71

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
