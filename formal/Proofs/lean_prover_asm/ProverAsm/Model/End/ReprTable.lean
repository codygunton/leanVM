module

public import ProverAsm.Model.End.Repr
public import ProverAsm.Runtime.HashTable

/-!
# The hint map's layout from hashbrown's table contracts

`Repr.HintsAt` states the hint map's control bytes as hashbrown 0.17.1 lays them out. The hint map's
`insert` and `reserve_rehash` contracts (`HintsInsertSpec`, `HintsRehashSpec`, through
`RawTableAtBy`, `RawTable.Rep` and the table's block not wrapping, from `BlocksLive`) already give that layout:
`hintsLayout_of_table` reads it off them, for a table of more than one bucket. `bucketAt_eq`: the
two modules' buckets of `32` bytes are the same.
-/

namespace ProverAsm.Model.End.Repr

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.HashTable
open ProverX64V3Clmul.Shim.DecodeOp (byteAt u32At u64At derefIdx OpAt)

@[expose] public section

theorem ofNat_toNat_eq (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `Repr`'s bucket `i` is the table's bucket `i` of `32` bytes. -/
theorem bucketAt_eq (ctrl : BitVec 64) (i : Nat) :
    Repr.bucketAt ctrl.toNat i = HashTable.bucketAt ctrl 32 i := by
  rw [Repr.bucketAt, HashTable.bucketAt, ofNat_toNat_eq]

/-- The block of a table of `mask + 1 > 1` buckets of `32` bytes not wrapping, its control bytes lie
`32 (mask + 1)` bytes up and their `mask + 16` do not wrap. -/
theorem ctrl_bounds {ctrl : BitVec 64} {mask : Nat}
    (hnw : NoWrap (ctrl - BitVec.ofNat 64 (ctrlOff 32 (mask + 1))) (ctrlOff 32 (mask + 1) + mask + 1 + 16)) :
    32 * (mask + 1) ≤ ctrl.toNat ∧ NoWrap ctrl (mask + 16) := by
  have hoff : ctrlOff 32 (mask + 1) = 32 * (mask + 1) := by unfold ctrlOff; omega
  rw [hoff] at hnw
  unfold NoWrap at hnw ⊢
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hnw
  have hc := ctrl.isLt
  generalize ctrl.toNat = c at hnw hc ⊢
  generalize 32 * (mask + 1) = X at hnw ⊢
  generalize hN : 2 ^ 64 = N at hnw hc ⊢
  have hX : X < N := by
    have := Nat.zero_le ((N - X % N + c) % N); omega
  rw [Nat.mod_eq_of_lt hX] at hnw
  rcases Nat.lt_or_ge c X with hlt | hge
  · rw [Nat.mod_eq_of_lt (by omega : N - X + c < N)] at hnw
    omega
  · rw [show N - X + c = (c - X) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : c - X < N)] at hnw
    omega

/-- **The hint map's layout from its table**: a table of `32`-byte buckets held at `a` with control
bytes `ctrl` (`RawTableAtBy`), holding a map under hashbrown's invariant (`RawTable.Rep`), its block
not wrapping (as `BlocksLive` gives, before or after `insert`, which keeps the block), more than one
bucket: the buckets a power of two, the control bytes 16-aligned
with the buckets below, the `mask + 16` a group load reads data memory and not wrapping, the bytes
after the buckets up to `16` `EMPTY`; the full buckets by index (`fullIdx`) are the table's full
buckets, `items` of them. -/
theorem hintsLayout_of_table {K V : Type} [DecidableEq K] {E : DataMem → BitVec 64 → K → V → Prop}
    {hash : K → Nat} {d : DataMem} {a ctrl : BitVec 64} {t : RawTable K V} {mp : K → Option V}
    (ht : RawTableAtBy 32 E d a ctrl t) (hr : t.Rep hash mp)
    (hl : ∀ b ∈ block 32 ctrl t.mask, NoWrap b.1 b.2) (hm0 : t.mask ≠ 0) :
    (∃ k, t.mask + 1 = 2 ^ k) ∧ ctrl.toNat % 16 = 0 ∧ 32 * (t.mask + 1) ≤ ctrl.toNat ∧
      Mapped d (BitVec.ofNat 64 ctrl.toNat) (t.mask + 16) ∧
      NoWrap (BitVec.ofNat 64 ctrl.toNat) (t.mask + 16) ∧
      (∀ j, t.mask + 1 ≤ j → j < 16 → byteAt d (BitVec.ofNat 64 ctrl.toNat) j = 0xFF) ∧
      (fullIdx d ctrl.toNat t.mask).length = t.items ∧
      ∀ i ∈ fullIdx d ctrl.toNat t.mask, i ≤ t.mask ∧ t.Full i := by
  have hbyte : ∀ j < t.mask + 16, byteAt d ctrl j = (t.ctrl j).toNat := fun j hj ↦ by
    simp only [byteAt, ht.ctrlBytes j hj, Option.getD_some]
  have hf : fullIdx d ctrl.toNat t.mask =
      (List.range (t.mask + 1)).filter fun i ↦ decide (t.Full i) := by
    unfold fullIdx
    rw [ofNat_toNat_eq]
    exact List.filter_congr fun i hi ↦ by
      rw [hbyte i (by simp only [List.mem_range] at hi; omega)]
  have hmem : (ctrl - BitVec.ofNat 64 (ctrlOff 32 (t.mask + 1)),
      ctrlOff 32 (t.mask + 1) + t.mask + 1 + 16) ∈ block 32 ctrl t.mask := by
    simp only [block, hm0, ↓reduceIte]; exact List.mem_singleton_self _
  have key := ctrl_bounds (hl _ hmem)
  rw [ofNat_toNat_eq]
  refine ⟨hr.pow2, ht.align, key.1, fun j hj ↦ by rw [ht.ctrlBytes j hj]; rfl, key.2, ?_, ?_, ?_⟩
  · intro j h1 h2
    rw [hbyte j (by omega)]
    have hm := hr.mirror (j - (t.mask + 1)) (by omega)
    rw [show t.mask + 1 + (j - (t.mask + 1)) = j by omega] at hm
    rw [hm]
    have h16 : ¬ 16 ≤ t.mask + 1 := by omega
    have hlt : t.mask + 1 + (j - (t.mask + 1)) < 16 := by omega
    simp only [RawTable.trail, h16, hlt, ↓reduceIte]
    rfl
  · rw [hf, hr.items]
    rfl
  · intro i hi
    rw [hf] at hi
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
    exact ⟨by omega, hi.2⟩

end

end ProverAsm.Model.End.Repr
