module

public import ProverX64V3Clmul.KeccakGkr.Prove.MidState
public import ProverX64V3Clmul.KeccakGkr.Prove.Copy
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Heavy

/-!
# The states from `1664` to `1765` hold at the code's values (x86-64)

The satisfiability witnesses of the facts `P1664`, `P1727` and `P1765` add to `PEnd` (`MidState`):
a memory and ghosts at which they hold, for the model's values of every call within the stated
bounds. A layout that misplaced an element (`eq_table(&segment)`'s entries, the clone's point,
weights or `mu`), sized a block too small or asked of a ghost a value no word holds would make
them unsatisfiable, and the steps that establish and take them vacuous: then this module would not
build.

- `p1664_witness`: `eq_table(&segment)`'s `Vec` (ghosts `90`, `91`, `92`), nonzero and
  `8`-aligned, holding `eqSegM`; the segment's length (`37`), `segments - 1` (`67`), `cv` (`64`
  to `66`);
- `p1727_witness`: the first claim's value (`Val`, ghosts `96` to `98`);
- `p1765_witness`: the clone's point (`71`) and weights (`73`), nonzero and `8`-aligned, and its
  `mu` at code offset `1104` of the frame, each holding the model's elements.

The memory writes each slice's elements (`eByte`: three little-endian limbs an element) to its own
range with `writeBytes`: the point from `2^62`, the weights from `2^62 + 2^61`, `eq` from `2^62`,
`mu` in the frame below `2^61`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.MidWitness

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime
open ProverAsm.Statement (SliceAt F192At NatAt leBytes)
open LeanVM.Parameters (E K)

@[expose] public section

/-- Limb `j` of `x`: `c0`, `c1`, `c2`. -/
def limb (x : E) (j : Nat) : Nat :=
  if j = 0 then x.c0.lane.toNat else if j = 1 then x.c1.lane.toNat else x.c2.lane.toNat

/-- Byte `i` of the elements `xs`, `24` bytes each: limb `i % 24 / 8` of element `i / 24`, little
endian. -/
def eByte (xs : List E) (i : Nat) : UInt8 :=
  UInt8.ofNat (limb (xs.getD (i / 24) 0) (i % 24 / 8) / 256 ^ (i % 8) % 256)

end

public section

theorem lane_lt (k : K) : k.lane.toNat < 256 ^ 8 :=
  lt_of_lt_of_eq k.lane.toNat_lt (by norm_num)

theorem toNat_ofNat_add {x i : Nat} (h : x + i < 2 ^ 64) :
    (BitVec.ofNat 64 x + BitVec.ofNat 64 i).toNat = x + i := by
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Eight bytes that hold `v`'s little-endian digits are `NatAt`. -/
theorem natAt_of {d : DataMem} {a : BitVec 64} {v : Nat} (hv : v < 256 ^ 8)
    (h : ∀ r < 8, d.get? (a + BitVec.ofNat 64 r) = some (UInt8.ofNat (v / 256 ^ r % 256))) :
    NatAt (fun _ ↦ True) d a 8 v := by
  refine ⟨hv, fun i hi ↦ ?_, fun _ _ ↦ trivial⟩
  have hi' : i < 8 := by simpa [leBytes] using hi
  rw [h i hi']
  simp [leBytes]

/-- **A slice written**: the elements' bytes written from `b`, nonzero and `8`-aligned, are the
slice of `xs`. -/
theorem sliceAt_write (d : DataMem) {b : Nat} {xs : List E} (hb0 : b ≠ 0) (h8 : b % 8 = 0)
    (hnw : b + 24 * xs.length < 2 ^ 64) :
    SliceAt 24 8 (F192At (fun _ ↦ True))
      (writeBytes d (BitVec.ofNat 64 b) (eByte xs) (24 * xs.length)) b xs := by
  refine ⟨hb0, h8, by omega, fun i hi ↦ ?_⟩
  have key : ∀ q < 24, (writeBytes d (BitVec.ofNat 64 b) (eByte xs) (24 * xs.length)).get?
      (BitVec.ofNat 64 (b + 24 * i) + BitVec.ofNat 64 q) =
      some (UInt8.ofNat (limb xs[i] (q / 8) / 256 ^ (q % 8) % 256)) := by
    intro q hq
    have hp : BitVec.ofNat 64 (b + 24 * i) + BitVec.ofNat 64 q =
        BitVec.ofNat 64 b + BitVec.ofNat 64 (24 * i + q) := by
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]
    have hsub : (BitVec.ofNat 64 (b + 24 * i) + BitVec.ofNat 64 q - BitVec.ofNat 64 b).toNat =
        24 * i + q := by
      rw [hp, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    rw [get?_writeBytes _ _ _ _ _ (by omega), hsub, ite_eq_left (by omega)]
    simp only [eByte, show (24 * i + q) / 24 = i by omega, show (24 * i + q) % 24 = q by omega,
      show (24 * i + q) % 8 = q % 8 by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some]
  have hoff : ∀ j r, BitVec.ofNat 64 (b + 24 * i) + BitVec.ofNat 64 j + BitVec.ofNat 64 r =
      BitVec.ofNat 64 (b + 24 * i) + BitVec.ofNat 64 (j + r) := fun j r ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨natAt_of (lane_lt _) fun r hr ↦ ?_, natAt_of (lane_lt _) fun r hr ↦ ?_,
    natAt_of (lane_lt _) fun r hr ↦ ?_⟩
  · rw [key r (by omega), show r / 8 = 0 by omega, Nat.mod_eq_of_lt hr]
    rfl
  · rw [ProverAsm.Statement.at', hoff, key (8 + r) (by omega), show (8 + r) / 8 = 1 by omega,
      show (8 + r) % 8 = r by omega]
    rfl
  · rw [ProverAsm.Statement.at', hoff, key (16 + r) (by omega), show (16 + r) / 8 = 2 by omega,
      show (16 + r) % 8 = r by omega]
    rfl

/-- A slice kept where memory is the same. -/
theorem sliceAt_keep {d d' : DataMem} {b : Nat} {xs : List E}
    (h : SliceAt 24 8 (F192At (fun _ ↦ True)) d b xs)
    (hk : ∀ i < 24 * xs.length, d'.get? (BitVec.ofNat 64 (b + i)) = d.get? (BitVec.ofNat 64 (b + i))) :
    SliceAt 24 8 (F192At (fun _ ↦ True)) d' b xs := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun i hi ↦ ?_⟩
  refine f192At_copy (h.2.2.2 i hi) fun q hq ↦ ?_
  rw [← BitVec.ofNat_add, show b + 24 * i + q = b + (24 * i + q) by omega]
  exact hk _ (by omega)

/-- A read outside the bytes written. -/
theorem get?_write_out (d : DataMem) {a n : Nat} (f : Nat → UInt8) (hn : a + n ≤ 2 ^ 64)
    {p : Nat} (hp : p < 2 ^ 64) (hout : p < a ∨ a + n ≤ p) :
    (writeBytes d (BitVec.ofNat 64 a) f n).get? (BitVec.ofNat 64 p) = d.get? (BitVec.ofNat 64 p) := by
  rw [get?_writeBytes _ _ _ _ _ (by omega), ite_eq_right]
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · omega
  · rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
    omega

end

/-! ## `P1664` -/

@[expose] public section

/-- The ghosts of `p1664_witness`. -/
def g1664 (c : Call) (j : Nat) : BitVec 64 :=
  if j = 91 then BitVec.ofNat 64 (2 ^ 62)
  else if j = 90 ∨ j = 92 then BitVec.ofNat 64 (eqSegM c).size
  else if j = 37 then BitVec.ofNat 64 (segment c).length
  else if j = 67 then BitVec.ofNat 64 ((shM c).segments - 1)
  else if j = 64 then (cvM c).c0.lane.toBitVec
  else if j = 65 then (cvM c).c1.lane.toBitVec
  else (cvM c).c2.lane.toBitVec

/-- The memory of `p1664_witness`: `eq_table(&segment)`'s entries from `2^62`. -/
def d1664 (c : Call) : DataMem :=
  writeBytes ∅ (BitVec.ofNat 64 (2 ^ 62)) (eByte (eqSegM c).toList) (24 * (eqSegM c).toList.length)

end

public section

theorem segments_lt (c : Call) : (shM c).segments - 1 < 2 ^ 64 := by
  have : (shM c).segments ≤ 24 := Nat.div_le_self _ _
  omega

/-- **`P1664`'s facts hold** at `g1664` and `d1664`, for a segment's `eq` table of fewer than
`2^62 / 24` entries. -/
theorem p1664_witness (c : Call) (hs : 24 * (eqSegM c).size < 2 ^ 62) :
    let g := g1664 c
    SliceAt 24 8 (F192At (fun _ ↦ True)) (d1664 c) (g 91).toNat (eqSegM c).toList ∧
      (g 92 = BitVec.ofNat 64 (eqSegM c).size ∧ (g 90).toNat = (eqSegM c).size) ∧
      (g 91 ≠ 0 ∧ (g 91).toNat % 8 = 0) ∧ g 37 = BitVec.ofNat 64 (segment c).length ∧
      (g 67).toNat = (shM c).segments - 1 ∧
      ((g 64).toNat = (cvM c).c0.lane.toNat ∧ (g 65).toNat = (cvM c).c1.lane.toNat ∧
        (g 66).toNat = (cvM c).c2.lane.toNat) := by
  have h91 : (g1664 c 91).toNat = 2 ^ 62 := by simp [g1664]
  have h90 : g1664 c 90 = BitVec.ofNat 64 (eqSegM c).size := by simp [g1664]
  have h67 : g1664 c 67 = BitVec.ofNat 64 ((shM c).segments - 1) := by simp [g1664]
  refine ⟨?_, ⟨by simp [g1664], ?_⟩, ⟨fun h ↦ ?_, by rw [h91]; norm_num⟩, by simp [g1664], ?_,
    by simp [g1664], by simp [g1664], by simp [g1664]⟩
  · rw [h91]
    exact sliceAt_write ∅ (by norm_num) (by norm_num) (by simp only [Array.length_toList]; omega)
  · rw [h90, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · have := congrArg BitVec.toNat h
    rw [h91] at this
    simp at this
  · rw [h67, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (segments_lt c)]

end

/-! ## `P1727` -/

/-- **`P1727`'s facts hold**: the first claim's value in ghosts `96` to `98`. -/
public theorem p1727_witness (c : Call) :
    Val c (fun j ↦ if j = 96 then (claim0M c).value.c0.lane.toBitVec
      else if j = 97 then (claim0M c).value.c1.lane.toBitVec
      else (claim0M c).value.c2.lane.toBitVec) :=
  ⟨rfl, rfl, rfl⟩

/-! ## `P1765` -/

@[expose] public section

/-- The clone's point's and weights' blocks in `p1765_witness`. -/
def p71 : Nat := 2 ^ 62
def p73 : Nat := 2 ^ 62 + 2 ^ 61

/-- The memory of `p1765_witness`: the point from `p71`, the weights from `p73`, `mu` at code
offset `1104` of the frame. -/
def d1765 (c : Call) : DataMem :=
  writeBytes
    (writeBytes
      (writeBytes ∅ (BitVec.ofNat 64 p71) (eByte (pointM c)) (24 * (pointM c).length))
      (BitVec.ofNat 64 p73) (eByte c.output.weights) (24 * c.output.weights.length))
    (BitVec.ofNat 64 (fr c 1104)) (eByte (firstM c).mu) (24 * (firstM c).mu.length)

end

public section

theorem fr_toNat (c : Call) (hb : c.base.toNat < 2 ^ 61) : fr c 1104 = c.base.toNat + 1120 := by
  unfold fr
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 1104 + 16 < 2 ^ 64 by norm_num)]
  exact Nat.mod_eq_of_lt (by omega)

/-- **`P1765`'s facts hold** at `d1765`, the ghosts `71` and `73` `p71` and `p73`, for a frame
below `2^61`, `8`-aligned, and a point, weights and `mu` of fewer than `2^55` elements each. -/
theorem p1765_witness (c : Call) (hb : c.base.toNat < 2 ^ 61) (hb8 : c.base.toNat % 8 = 0)
    (hp : (pointM c).length < 2 ^ 55) (hw : c.output.weights.length < 2 ^ 55)
    (hm : (firstM c).mu.length < 2 ^ 55) :
    (BitVec.ofNat 64 p71 ≠ 0 ∧ (BitVec.ofNat 64 p71).toNat % 8 = 0) ∧
      (BitVec.ofNat 64 p73 ≠ 0 ∧ (BitVec.ofNat 64 p73).toNat % 8 = 0) ∧
      SliceAt 24 8 (F192At (fun _ ↦ True)) (d1765 c) (BitVec.ofNat 64 p71).toNat (pointM c) ∧
      SliceAt 24 8 (F192At (fun _ ↦ True)) (d1765 c) (BitVec.ofNat 64 p73).toNat c.output.weights ∧
      SliceAt 24 8 (F192At (fun _ ↦ True)) (d1765 c) (fr c 1104) (firstM c).mu := by
  have hfr := fr_toNat c hb
  have h71 : (BitVec.ofNat 64 p71).toNat = p71 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold p71; norm_num)]
  have h73 : (BitVec.ofNat 64 p73).toNat = p73 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold p73; norm_num)]
  have e71 : p71 = 2 ^ 62 := rfl
  have e73 : p73 = 2 ^ 62 + 2 ^ 61 := rfl
  -- the frame's write misses the blocks, the weights' write misses the point
  have hmu : ∀ q, p71 ≤ q → q < 2 ^ 64 →
      (d1765 c).get? (BitVec.ofNat 64 q) =
        (writeBytes (writeBytes ∅ (BitVec.ofNat 64 p71) (eByte (pointM c)) (24 * (pointM c).length))
          (BitVec.ofNat 64 p73) (eByte c.output.weights) (24 * c.output.weights.length)).get?
          (BitVec.ofNat 64 q) := fun q hq hq' ↦
    get?_write_out _ _ (by omega) hq' (.inr (by omega))
  refine ⟨⟨fun h ↦ ?_, by rw [h71, e71]; norm_num⟩, ⟨fun h ↦ ?_, by rw [h73, e73]; norm_num⟩,
    ?_, ?_, ?_⟩
  · have := congrArg BitVec.toNat h; rw [h71, e71] at this; simp at this
  · have := congrArg BitVec.toNat h; rw [h73, e73] at this; simp at this
  · rw [h71]
    refine sliceAt_keep (sliceAt_write ∅ (by rw [e71]; norm_num) (by rw [e71]; norm_num)
      (by omega)) fun i hi ↦ ?_
    rw [hmu _ (by omega) (by omega)]
    exact get?_write_out _ _ (by omega) (by omega) (.inl (by omega))
  · rw [h73]
    refine sliceAt_keep (sliceAt_write
      (writeBytes ∅ (BitVec.ofNat 64 p71) (eByte (pointM c)) (24 * (pointM c).length))
      (by rw [e73]; norm_num) (by rw [e73]; norm_num) (by omega)) fun i hi ↦ ?_
    exact hmu _ (by omega) (by omega)
  · unfold d1765
    exact sliceAt_write _ (by rw [hfr]; omega) (by rw [hfr]; omega) (by rw [hfr]; omega)

end

#guard_axioms p1664_witness
#guard_axioms p1727_witness
#guard_axioms p1765_witness

end ProverX64V3Clmul.KeccakGkr.Prove.MidWitness
