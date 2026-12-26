module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopMid
public import ProverAsm.Model.HashTable.Rehash
import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Values
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the insert slot of a new name

- `cz`, `first_ctz`: the lowest special byte of a group is its mask's lowest bit; `sp_first`: for the mask `spS`;
- `slot_of`: the insert slot, from the first group of the probe with a special byte; `more_groups`: there is one;
- `mirror_or`, `mirror_lt`: where the slot's mirror is;
- `noDel_empty`, `noDel_set`: without `DELETED` bytes the slot is `EMPTY`, and an insert adds none.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable (RawTable ctrlEmpty ctrlDeleted)
open ProverAsm.Runtime.HashTable.RawTable (mirrorPos)
open ProverX64V3Clmul.Pool.Fixups (byteV movmskB_getLsbD ctz_spec)
open ProverX64V3Clmul.Execute.WalkMem.Spread (grpL byteV_grpL)

@[expose] public section

/-- The lowest bit of a mask. -/
abbrev cz (R : Nat) : Nat := (BitVec.ofNat 32 R).ctz.toNat

end

public section

/-! ## A group -/

section
variable {K V : Type} {t : RawTable K V} {pos R : Nat}

/-- **The first special byte** is the mask's lowest bit. -/
theorem first_ctz (hb : ∀ q, R.testBit q = (decide (q < 16) && decide (0x80 ≤ (t.ctrl (pos + q)).toNat)))
    (hlt : R < 2 ^ 16) :
    (R = 0 → t.firstSpecial pos = none) ∧ (R ≠ 0 → t.firstSpecial pos = some (cz R) ∧ cz R < 16) := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · unfold RawTable.firstSpecial
    refine List.find?_eq_none.mpr fun j hj ↦ ?_
    have h1 := hb j
    rw [h0, Nat.zero_testBit, decide_eq_true (List.mem_range.mp hj), Bool.true_and] at h1
    rw [← h1]
    decide
  · obtain ⟨h1, h2, h3⟩ := ctz_spec hlt h0
    refine ⟨?_, h3⟩
    unfold RawTable.firstSpecial
    refine List.find?_range_eq_some.mpr ⟨?_, List.mem_range.mpr h3, fun j hj ↦ ?_⟩
    · rw [hb, Bool.and_eq_true] at h1
      exact h1.2
    · have h4 := h2 j hj
      rw [hb, decide_eq_true (Nat.lt_trans hj h3), Bool.true_and] at h4
      rw [h4]
      rfl

variable [Kraken.Labels] {E : Env} {r : Nat}

theorem spS_lt : ((spS r).eval E).toNat < 2 ^ 16 := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi ↦ ?_
  rw [← BitVec.getLsbD, spS, movmskB_getLsbD (by decide)]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact .inl (by omega)

/-- **The mask of a group's special bytes**, read at `a`. -/
theorem sp_first {a : BitVec 64} (hb : E.base r = a)
    (h : ∀ q < 16, E.mem0.get? (a + BitVec.ofNat 64 q) = some (t.ctrl (pos + q))) :
    (((spS r).eval E).toNat = 0 → t.firstSpecial pos = none) ∧
      (((spS r).eval E).toNat ≠ 0 → t.firstSpecial pos = some (cz ((spS r).eval E).toNat) ∧
        cz ((spS r).eval E).toNat < 16) := by
  refine first_ctz (fun q ↦ ?_) spS_lt
  rw [← BitVec.getLsbD, spS, movmskB_getLsbD (by decide)]
  by_cases hq : q < 16
  · have h1 : byteV E [.load r 0 8, .load r 8 8] q = (t.ctrl (pos + q)).toNat := by
      refine (byteV_grpL (env := E) r hq).trans ?_
      rw [hb, h q hq]
      rfl
    have h2 : (t.ctrl (pos + q)).toNat < 256 := UInt8.toNat_lt _
    rw [h1, Nat.testBit_eq_decide_div_mod_eq]
    congr 1
    apply decide_eq_decide.mpr
    omega
  · simp [hq]

/-- `tzcntl`. -/
theorem eval_cz (x : Sym) : (Sym.un .ctz .W32 x).eval E = BitVec.ofNat 64 (cz (x.eval E).toNat) := by
  have hlow : low .W32 (x.eval E) = BitVec.ofNat 32 (x.eval E).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low, BitVec.toNat_ofNat]
  simp only [Sym.eval, UnOp.apply, hlow]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))).symm

end

/-! ## The slot -/

section
variable {K V : Type} {hash : K → Nat} {t : RawTable K V} {m : K → Option V}

theorem first_group (hr : t.Rep hash m) (H : Nat) : ∃ n ≤ t.mask, ∃ j,
    t.firstSpecial (t.probeAt H n) = some j ∧
      t.findInsertSlot H = some (t.fixup ((t.probeAt H n + j) &&& t.mask)) ∧
      ∀ n' < n, t.firstSpecial (t.probeAt H n') = none := by
  obtain ⟨i, hi⟩ := hr.findInsertSlot_isSome H
  have h0 := hi
  unfold RawTable.findInsertSlot at h0
  obtain ⟨i0, hi0, rfl⟩ := Option.map_eq_some_iff.1 h0
  obtain ⟨n, -, hn, j, hj, rfl, hb⟩ := RawTable.slotFrom_spec t H _ 0 _ hi0
  exact ⟨n, by omega, j, hj, hi, fun n' h ↦ hb n' (Nat.zero_le _) h⟩

/-- **The insert slot**, from group `n`, the first with a special byte. -/
theorem slot_of (hr : t.Rep hash m) {H n j : Nat} (hb : ∀ n' < n, t.firstSpecial (t.probeAt H n') = none)
    (hj : t.firstSpecial (t.probeAt H n) = some j) :
    t.findInsertSlot H = some (t.fixup ((t.probeAt H n + j) &&& t.mask)) := by
  obtain ⟨n0, -, j0, hj0, h, hb0⟩ := first_group hr H
  rcases Nat.lt_trichotomy n0 n with h1 | rfl | h1
  · rw [hb n0 h1] at hj0
    cases hj0
  · rw [hj] at hj0
    cases hj0
    exact h
  · rw [hb0 n h1] at hj
    cases hj

/-- After groups without a special byte, there is one more. -/
theorem more_groups (hr : t.Rep hash m) {H n : Nat} (hb : ∀ n' ≤ n, t.firstSpecial (t.probeAt H n') = none) :
    n < t.mask := by
  obtain ⟨n0, h0, j0, hj0, -⟩ := first_group hr H
  by_contra h
  rw [hb n0 (by omega)] at hj0
  cases hj0

/-- The mirror of a slot is itself or beyond the buckets. -/
theorem mirror_or (hr : t.Rep hash m) {i : Nat} (hi : i ≤ t.mask) :
    mirrorPos t.mask i = i ∨ t.mask < mirrorPos t.mask i := by
  have hmp := hr.shape.mirrorPos_eq hi
  by_cases h16 : 16 ≤ t.mask + 1
  · by_cases hi16 : 16 ≤ i
    · exact .inl ((hmp.1 h16).1 hi16)
    · exact .inr (by rw [(hmp.1 h16).2 (by omega)]; omega)
  · exact .inr (by rw [hmp.2 (by omega)]; omega)

theorem mirror_lt (m i : Nat) : mirrorPos m i < m + 1 + 16 := by
  unfold mirrorPos
  have := Nat.mod_lt (i + 16 * m) (show 0 < m + 1 by omega)
  omega

theorem noDel_iff : NoDeleted t ↔ ∀ j ≤ t.mask, t.ctrl j ≠ ctrlDeleted := by
  unfold NoDeleted
  rw [RawTable.count_some_eq]
  constructor
  · intro h j hj he
    have := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp h) j (List.mem_range.mpr (by omega))
    exact this (by rw [he]; exact beq_self_eq_true _)
  · intro h
    refine List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun j hj he ↦ ?_)
    exact h j (by have := List.mem_range.mp hj; omega) (beq_iff_eq.mp he)

/-- A bucket that is not full is `EMPTY`. -/
theorem noDel_empty (hr : t.Rep hash m) (hd : NoDeleted t) {i : Nat} (hi : i ≤ t.mask) (hf : ¬ t.Full i) :
    t.ctrl i = ctrlEmpty :=
  (hr.ctrlOk i hi).resolve_right fun h ↦ h.elim (noDel_iff.mp hd i hi) hf

/-- An insert adds no `DELETED` byte. -/
theorem noDel_set (hd : NoDeleted t) {i : Nat} {k : K} {v : V} {b : UInt8} (hb : b ≠ ctrlDeleted) :
    NoDeleted (t.setSlot i k v b) := by
  refine noDel_iff.mpr fun j hj ↦ ?_
  show (if j = i ∨ j = mirrorPos t.mask i then b else t.ctrl j) ≠ _
  split
  · exact hb
  · exact noDel_iff.mp hd j hj

end

/-- The next group's position. -/
theorem probe_next {K V : Type} (t : RawTable K V) (H n : Nat) :
    (BitVec.ofNat 64 (16 * (n + 1)) + BitVec.ofNat 64 (t.probeAt H n)) &&& BitVec.ofNat 64 t.mask =
      BitVec.ofNat 64 (t.probeAt H (n + 1)) := by
  rw [← BitVec.ofNat_add, and_ofNat, show 16 * (n + 1) + t.probeAt H n = t.probeAt H n + 16 * n + 16 by omega]
  rfl

#guard_axioms slot_of
#guard_axioms sp_first

end

end ProverX64V3Clmul.Execute.ExecOnce
