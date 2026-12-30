module

public import ProverAsm.Model.Execute.Emit
public import Elf.X64.Sym.Basic
import Elf.X64.Sym.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs

/-!
# `keccak_input`'s model, by words and bytes

`keccakInputOf` (`Model/Execute/Model.lean`) states `isa::keccak_input` on the cells of the seventeen
reads. The machine code works on the reads' 34 words `rd reads i` (`i / 2` the read, `i % 2` its limb):

- lane `l` of the state is the word `lnIx odd l` (`lane_state`);
- without `val`, the input is that state when the words `26` to `33`, the value slots', are zero
  (`input_flat`), else there is none (`input_flat_none`);
- with `val`, the input's bytes are the state's with the two values' at `42` to `61` and `62` to `81`
  (`spliceB`), when the state's bytes there and the slots' bytes past the values are zero
  (`input_val`), else there is none (`input_val_none`).
-/

namespace ProverX64V3Clmul.Execute.KeccakInput

open NativeRustcX64.Sym (byteOf)
open LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (keccakInputOf)

@[expose] public section

/-- Word `i` of the reads: read `i / 2`'s limb `i % 2`. -/
def rd (reads : List (K × K)) (i : Nat) : UInt64 :=
  if i % 2 = 0 then (reads.getD (i / 2) (0, 0)).1.lane else (reads.getD (i / 2) (0, 0)).2.lane

/-- The word that holds lane `l` in the layout `odd`. -/
def lnIx (odd : Bool) (l : Nat) : Nat := if odd || decide (17 ≤ l) then l + 1 else l

/-- Lane `l` of the state the reads hold. -/
def stL (reads : List (K × K)) (odd : Bool) (l : Nat) : UInt64 := rd reads (lnIx odd l)

/-- Byte `b` of the state in the even layout. -/
def stB (reads : List (K × K)) (b : Nat) : UInt8 := byteOf (stL reads false (b / 8)).toBitVec (b % 8)

/-- **Byte `b` of the input with the two values in place.** -/
def spliceB (reads : List (K × K)) (b : Nat) : UInt8 :=
  if 42 ≤ b ∧ b < 62 then byteOf (rd reads (26 + (b - 42) / 8)).toBitVec ((b - 42) % 8)
  else if 62 ≤ b ∧ b < 82 then byteOf (rd reads (30 + (b - 62) / 8)).toBitVec ((b - 62) % 8)
  else stB reads b

/-- The cells the reads make. -/
def cellOf (reads : List (K × K)) (c : Nat) : E :=
  let (a, b) := reads.getD c (0, 0)
  E.ofLimbs a b 0

end

public section

/-! ## Bytes -/

theorem byteOf_ext {x y : BitVec 64} {t u : Nat}
    (h : ∀ j < 8, x.getLsbD (j + 8 * t) = y.getLsbD (j + 8 * u)) : byteOf x t = byteOf y u := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  rw [byteOf, byteOf, UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < 8
  · have := h j hj
    rw [BitVec.getLsbD, BitVec.getLsbD] at this
    rw [this]
  · simp only [hj, decide_false, Bool.false_and]

/-- A bit of a byte. -/
theorem testBit_byteOf (x : BitVec 64) (t : Nat) {j : Nat} (hj : j < 8) :
    (byteOf x t).toNat.testBit j = x.getLsbD (j + 8 * t) := by
  rw [byteOf, UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.getLsbD]
  simp only [hj, decide_true, Bool.true_and]

theorem byteOf_zero (t : Nat) : byteOf 0#64 t = 0 := by
  unfold byteOf
  rw [show (0#64).toNat = 0 from rfl, Nat.zero_div]
  rfl

/-- A word is its bytes. -/
theorem eq_of_bytes {x y : UInt64} (h : ∀ t < 8, byteOf x.toBitVec t = byteOf y.toBitVec t) : x = y := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e := congrArg (fun b : UInt8 ↦ b.toNat.testBit (i % 8)) (h (i / 8) (by omega))
  simp only [testBit_byteOf _ _ (Nat.mod_lt i (by decide : 0 < 8)), Nat.mod_add_div] at e
  exact e

theorem byteOf_or (x y : BitVec 64) (t : Nat) : byteOf (x ||| y) t = byteOf x t ||| byteOf y t := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  rw [UInt8.toNat_or, Nat.testBit_or]
  by_cases hj : j < 8
  · rw [testBit_byteOf _ _ hj, testBit_byteOf _ _ hj, testBit_byteOf _ _ hj, BitVec.getLsbD_or]
  · have h : ∀ b : UInt8, b.toNat.testBit j = false := fun b ↦
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h, h, h]
    rfl

theorem byteOf_shl (x : BitVec 64) (s : Nat) {t : Nat} (ht : t < 8) :
    byteOf (x <<< (8 * s)) t = if t < s then 0 else byteOf x (t - s) := by
  split
  · rename_i h
    rw [← byteOf_zero 0]
    refine byteOf_ext fun j hj ↦ ?_
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, decide_eq_true (show j + 8 * t < 8 * s by omega)]
    simp
  · rename_i h
    refine byteOf_ext fun j hj ↦ ?_
    rw [BitVec.getLsbD_shiftLeft, decide_eq_true (show j + 8 * t < 64 by omega),
      decide_eq_false (show ¬ j + 8 * t < 8 * s by omega), show j + 8 * t - 8 * s = j + 8 * (t - s) by omega]
    rfl

theorem byteOf_shr (x : BitVec 64) (s t : Nat) :
    byteOf (x >>> (8 * s)) t = if t + s < 8 then byteOf x (t + s) else 0 := by
  split
  · refine byteOf_ext fun j hj ↦ ?_
    rw [BitVec.getLsbD_ushiftRight, show 8 * s + (j + 8 * t) = j + 8 * (t + s) by omega]
  · rename_i h
    rw [← byteOf_zero 0]
    refine byteOf_ext fun j hj ↦ ?_
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem byteOf_and16 (x : BitVec 64) (t : Nat) : byteOf (x &&& 0xFFFF#64) t = if t < 2 then byteOf x t else 0 := by
  have hm : ∀ i, (0xFFFF#64).getLsbD i = decide (i < 16) := fun i ↦ by
    rw [BitVec.getLsbD, show (0xFFFF#64).toNat = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  split
  · refine byteOf_ext fun j hj ↦ ?_
    rw [BitVec.getLsbD_and, hm, decide_eq_true (show j + 8 * t < 16 by omega), Bool.and_true]
  · rw [← byteOf_zero 0]
    refine byteOf_ext fun j hj ↦ ?_
    rw [BitVec.getLsbD_and, hm, decide_eq_false (show ¬ j + 8 * t < 16 by omega), Bool.and_false,
      BitVec.getLsbD_zero]

/-- The shifts `keccakInput` makes, on bits. -/
theorem shl16 (x : UInt64) : (x <<< 16).toBitVec = x.toBitVec <<< (8 * 2) := rfl
theorem shl48 (x : UInt64) : (x <<< 48).toBitVec = x.toBitVec <<< (8 * 6) := rfl
theorem shr16 (x : UInt64) : (x >>> 16).toBitVec = x.toBitVec >>> (8 * 2) := rfl
theorem shr32 (x : UInt64) : (x >>> 32).toBitVec = x.toBitVec >>> (8 * 4) := rfl
theorem shr48 (x : UInt64) : (x >>> 48).toBitVec = x.toBitVec >>> (8 * 6) := rfl
theorem and16 (x : UInt64) : (x &&& 0xFFFF).toBitVec = x.toBitVec &&& 0xFFFF#64 := rfl
theorem or64 (x y : UInt64) : (x ||| y).toBitVec = x.toBitVec ||| y.toBitVec := rfl

/-- `byteOf_shl` and `byteOf_shr` at the shifts by `16` and `48`. -/
theorem byteOf_l16 (x : BitVec 64) {t : Nat} (ht : t < 8) :
    byteOf (x <<< 16) t = if t < 2 then 0 else byteOf x (t - 2) := byteOf_shl x 2 ht
theorem byteOf_l48 (x : BitVec 64) {t : Nat} (ht : t < 8) :
    byteOf (x <<< 48) t = if t < 6 then 0 else byteOf x (t - 6) := byteOf_shl x 6 ht
theorem byteOf_r16 (x : BitVec 64) (t : Nat) :
    byteOf (x >>> 16) t = if t + 2 < 8 then byteOf x (t + 2) else 0 := byteOf_shr x 2 t
theorem byteOf_r48 (x : BitVec 64) (t : Nat) :
    byteOf (x >>> 48) t = if t + 6 < 8 then byteOf x (t + 6) else 0 := byteOf_shr x 6 t

/-- A word shifted right by `s` bytes is zero when its bytes from `s` on are. -/
theorem shr_eq_zero {x y : UInt64} {s : Nat} (hy : y.toBitVec = x.toBitVec >>> (8 * s)) :
    y = 0 ↔ ∀ t < 8, s ≤ t → byteOf x.toBitVec t = 0 := by
  constructor
  · intro h t ht hs
    have e := byteOf_shr x.toBitVec s (t - s)
    rw [← hy, h, show (t - s) + s = t by omega, ite_eq_left_of_eq_true _ _ (eq_true ht)] at e
    exact e.symm.trans (byteOf_zero _)
  · intro h
    refine eq_of_bytes fun t ht ↦ ?_
    rw [hy, byteOf_shr]
    refine Eq.trans ?_ (byteOf_zero t).symm
    split
    · rename_i hs
      exact h _ hs (by omega)
    · rfl

theorem and_eq_zero {x : UInt64} : x &&& 0xFFFF = 0 ↔ ∀ t < 2, byteOf x.toBitVec t = 0 := by
  constructor
  · intro h t ht
    have e := byteOf_and16 x.toBitVec t
    rw [← and16, h, ite_eq_left_of_eq_true _ _ (eq_true ht)] at e
    exact e.symm.trans (byteOf_zero _)
  · intro h
    refine eq_of_bytes fun t _ ↦ ?_
    rw [and16, byteOf_and16]
    refine Eq.trans ?_ (byteOf_zero t).symm
    split
    · rename_i hs
      exact h _ hs
    · rfl

theorem eq_zero_iff {x : UInt64} : x = 0 ↔ ∀ t < 8, byteOf x.toBitVec t = 0 := by
  constructor
  · rintro rfl t _
    exact byteOf_zero t
  · exact fun h ↦ eq_of_bytes fun t ht ↦ (h t ht).trans (byteOf_zero t).symm

/-! ## The state -/

theorem limb0_cellOf (reads : List (K × K)) (c : Nat) : ((cellOf reads c).limb 0).lane = rd reads (2 * c) := by
  rw [rd, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show 2 * c / 2 = c by omega]
  rfl

theorem limb1_cellOf (reads : List (K × K)) (c : Nat) :
    ((cellOf reads c).limb 1).lane = rd reads (2 * c + 1) := by
  rw [rd, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show (2 * c + 1) / 2 = c by omega]
  rfl

/-- A lane after a write of a lane. -/
theorem lane_set (s : KeccakState) (i : Nat) (v : UInt64) {l : Nat} (hl : l < 25) :
    Keccak.lane (s.setIfInBounds i v) l = if i = l then v else Keccak.lane s l := by
  unfold Keccak.lane
  rw [Vector.toArray_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
    Array.getD_eq_getD_getElem?]
  split
  · rename_i h
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [Vector.size_toArray]; omega))]
    rfl
  · rfl

private theorem cells13 : List.finRange 13 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
    ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩,
    ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩] := by decide

/-- **Where the reads hold each lane.** -/
theorem lane_state (reads : List (K × K)) (odd : Bool) {l : Nat} (hl : l < 25) :
    Keccak.lane (stateOfCells (fun c : Fin 13 ↦ cellOf reads c.val) odd) l = stL reads odd l := by
  unfold stateOfCells stL
  rw [cells13]
  simp only [List.foldl_cons, List.foldl_nil]
  cases odd
  · simp only [show cellLanes false 0 = (some 0, some 1) from by decide,
      show cellLanes false 1 = (some 2, some 3) from by decide,
      show cellLanes false 2 = (some 4, some 5) from by decide,
      show cellLanes false 3 = (some 6, some 7) from by decide,
      show cellLanes false 4 = (some 8, some 9) from by decide,
      show cellLanes false 5 = (some 10, some 11) from by decide,
      show cellLanes false 6 = (some 12, some 13) from by decide,
      show cellLanes false 7 = (some 14, some 15) from by decide,
      show cellLanes false 8 = (some 16, none) from by decide,
      show cellLanes false 9 = (some 17, some 18) from by decide,
      show cellLanes false 10 = (some 19, some 20) from by decide,
      show cellLanes false 11 = (some 21, some 22) from by decide,
      show cellLanes false 12 = (some 23, some 24) from by decide, lane_set _ _ _ hl, limb0_cellOf, limb1_cellOf]
    interval_cases l <;> rfl
  · simp only [show cellLanes true 0 = (none, some 0) from by decide,
      show cellLanes true 1 = (some 1, some 2) from by decide,
      show cellLanes true 2 = (some 3, some 4) from by decide,
      show cellLanes true 3 = (some 5, some 6) from by decide,
      show cellLanes true 4 = (some 7, some 8) from by decide,
      show cellLanes true 5 = (some 9, some 10) from by decide,
      show cellLanes true 6 = (some 11, some 12) from by decide,
      show cellLanes true 7 = (some 13, some 14) from by decide,
      show cellLanes true 8 = (some 15, some 16) from by decide,
      show cellLanes true 9 = (some 17, some 18) from by decide,
      show cellLanes true 10 = (some 19, some 20) from by decide,
      show cellLanes true 11 = (some 21, some 22) from by decide,
      show cellLanes true 12 = (some 23, some 24) from by decide, lane_set _ _ _ hl, limb0_cellOf, limb1_cellOf]
    interval_cases l <;> rfl

/-- The slots' words are zero exactly when the slots' cells are. -/
theorem slots_zero (reads : List (K × K)) :
    (∀ k : Fin 4, cellOf reads (13 + k.val) = 0) ↔ ∀ i, 26 ≤ i → i < 34 → rd reads i = 0 := by
  have h2 : ∀ c, cellOf reads c = 0 ↔ rd reads (2 * c) = 0 ∧ rd reads (2 * c + 1) = 0 := fun c ↦ by
    rw [← limb0_cellOf, ← limb1_cellOf]
    constructor
    · intro h
      rw [h]
      exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩
      have e0 : (cellOf reads c).c0 = 0 := congrArg K.ofLane h0
      have e1 : (cellOf reads c).c1 = 0 := congrArg K.ofLane h1
      show E.ofLimbs (cellOf reads c).c0 (cellOf reads c).c1 0 = E.ofLimbs 0 0 0
      rw [e0, e1]
  constructor
  · intro h i h1 h3
    have hk := (h2 _).1 (h ⟨i / 2 - 13, by omega⟩)
    simp only [show 13 + (i / 2 - 13) = i / 2 by omega] at hk
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h0
    · rw [show i = 2 * (i / 2) by omega]
      exact hk.1
    · rw [show i = 2 * (i / 2) + 1 by omega]
      exact hk.2
  · exact fun h k ↦ (h2 _).2 ⟨h _ (by omega) (by omega), h _ (by omega) (by omega)⟩

/-! ## The input -/

/-- The model's checks of a value's place in the state and of the slots, on the state `s`. -/
@[expose] def valOk (reads : List (K × K)) : Prop :=
  (stL reads false 5 >>> 16 = 0 ∧ stL reads false 6 = 0 ∧ stL reads false 7 = 0 ∧ stL reads false 8 = 0 ∧
    stL reads false 9 = 0 ∧ stL reads false 10 &&& 0xFFFF = 0) ∧
  (rd reads 28 >>> 32 = 0 ∧ rd reads 29 = 0 ∧ rd reads 32 >>> 32 = 0 ∧ rd reads 33 = 0)

/-- **The model's checks, on bytes.** -/
theorem valOk_iff (reads : List (K × K)) : valOk reads ↔ (∀ b, 42 ≤ b → b < 82 → stB reads b = 0) ∧
    rd reads 28 >>> 32 = 0 ∧ rd reads 29 = 0 ∧ rd reads 32 >>> 32 = 0 ∧ rd reads 33 = 0 := by
  unfold valOk
  refine and_congr_left fun _ ↦ ?_
  rw [shr_eq_zero (shr16 _), eq_zero_iff, eq_zero_iff, eq_zero_iff, eq_zero_iff, and_eq_zero]
  constructor
  · rintro ⟨h5, h6, h7, h8, h9, h10⟩ b h1 h2
    unfold stB
    have hd := Nat.div_add_mod b 8
    have hm := Nat.mod_lt b (by decide : 0 < 8)
    obtain h | h | h | h | h | h : b / 8 = 5 ∨ b / 8 = 6 ∨ b / 8 = 7 ∨ b / 8 = 8 ∨ b / 8 = 9 ∨ b / 8 = 10 := by
      omega
    · rw [h]; exact h5 _ hm (by omega)
    · rw [h]; exact h6 _ hm
    · rw [h]; exact h7 _ hm
    · rw [h]; exact h8 _ hm
    · rw [h]; exact h9 _ hm
    · rw [h]; exact h10 _ (by omega)
  · intro h
    have g : ∀ l t, t < 8 → 42 ≤ 8 * l + t → 8 * l + t < 82 → byteOf (stL reads false l).toBitVec t = 0 :=
      fun l t ht h1 h2 ↦ by
        have := h (8 * l + t) h1 h2
        unfold stB at this
        rwa [show (8 * l + t) / 8 = l by omega, show (8 * l + t) % 8 = t by omega] at this
    exact ⟨fun t ht hs ↦ g 5 t ht (by omega) (by omega), fun t ht ↦ g 6 t ht (by omega) (by omega),
      fun t ht ↦ g 7 t ht (by omega) (by omega), fun t ht ↦ g 8 t ht (by omega) (by omega),
      fun t ht ↦ g 9 t ht (by omega) (by omega), fun t ht ↦ g 10 t (by omega) (by omega) (by omega)⟩

/-- The state of the reads. -/
@[expose] def stOf (reads : List (K × K)) (odd : Bool) : KeccakState :=
  stateOfCells (fun c : Fin 13 ↦ cellOf reads c.val) odd

theorem getElem_lane (s : KeccakState) {l : Nat} (hl : l < 25) : s[l] = Keccak.lane s l := by
  unfold Keccak.lane
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hl)]
  rfl

private theorem limb2 (reads : List (K × K)) : ∀ c : Fin 17, (cellOf reads c.val).limb 2 = 0 := fun _ ↦ rfl

/-- `keccakInputOf` without `val`. -/
theorem input_flat_eq (fl : KeccakFlags) (hv : fl.val = false) (reads : List (K × K)) :
    keccakInputOf fl reads =
      if ∀ k : Fin 4, cellOf reads (13 + k.val) = 0 then some (stOf reads fl.odd) else none := by
  show keccakInput fl (fun c ↦ cellOf reads c.val) = _
  unfold keccakInput
  rw [guard, ite_eq_left_of_eq_true _ _ (eq_true (limb2 reads)), hv]
  show ((guard (∀ k : Fin 4, cellOf reads (13 + k.val) = 0) : Option Unit) >>= fun _ ↦
    (pure (stOf reads fl.odd) : Option KeccakState)) = _
  unfold guard
  split <;> rfl

theorem input_flat {fl : KeccakFlags} (hv : fl.val = false) {reads : List (K × K)}
    (h : ∀ i, 26 ≤ i → i < 34 → rd reads i = 0) :
    ∃ lanes, keccakInputOf fl reads = some lanes ∧ ∀ l (hl : l < 25), lanes[l] = stL reads fl.odd l := by
  refine ⟨stOf reads fl.odd, ?_, fun l hl ↦ (getElem_lane _ hl).trans (lane_state reads _ hl)⟩
  rw [input_flat_eq fl hv, ite_eq_left_of_eq_true _ _ (eq_true ((slots_zero reads).2 h))]

theorem input_flat_none {fl : KeccakFlags} (hv : fl.val = false) {reads : List (K × K)} {i : Nat}
    (h1 : 26 ≤ i) (h2 : i < 34) (h : rd reads i ≠ 0) : keccakInputOf fl reads = none := by
  rw [input_flat_eq fl hv, ite_eq_right_of_eq_false _ _ (eq_false fun h' ↦ h ((slots_zero reads).1 h' i h1 h2))]

/-- The state with the values in place, as `keccakInput` writes it. -/
@[expose] def valSt (reads : List (K × K)) : KeccakState :=
  (((((((stOf reads false).set 5 (stL reads false 5 ||| rd reads 26 <<< 16)).set 6
    (rd reads 26 >>> 48 ||| rd reads 27 <<< 16)).set 7
    (rd reads 27 >>> 48 ||| rd reads 28 <<< 16 ||| rd reads 30 <<< 48)).set 8
    (rd reads 30 >>> 16 ||| rd reads 31 <<< 48)).set 9
    (rd reads 31 >>> 16 ||| rd reads 32 <<< 48)).set 10
    (stL reads false 10 ||| rd reads 32 >>> 16))

/-- `val` is on even rows. -/
theorem odd_of_val {fl : KeccakFlags} (hv : fl.val = true) : fl.odd = false := by
  have h := fl.valid
  unfold KeccakFlagBits.valid at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h
  rcases h.2 with h | h
  · rw [hv] at h
    cases h
  · exact h

open Classical in
/-- `keccakInputOf` with `val`. -/
theorem input_val_eq (fl : KeccakFlags) (hv : fl.val = true) (reads : List (K × K)) :
    keccakInputOf fl reads = if valOk reads then some (valSt reads) else none := by
  have hl : ∀ l < 25, Keccak.lane (stOf reads false) l = stL reads false l := fun l h ↦ lane_state reads false h
  show keccakInput fl (fun c ↦ cellOf reads c.val) = _
  unfold keccakInput
  rw [guard, ite_eq_left_of_eq_true _ _ (eq_true (limb2 reads)), hv, odd_of_val hv]
  show ((guard (Keccak.lane (stOf reads false) 5 >>> 16 = 0 ∧ Keccak.lane (stOf reads false) 6 = 0 ∧
      Keccak.lane (stOf reads false) 7 = 0 ∧ Keccak.lane (stOf reads false) 8 = 0 ∧
      Keccak.lane (stOf reads false) 9 = 0 ∧ Keccak.lane (stOf reads false) 10 &&& 0xFFFF = 0) :
      Option Unit) >>= fun _ ↦
    (guard (((cellOf reads 14).limb 0).lane >>> 32 = 0 ∧ ((cellOf reads 14).limb 1).lane = 0 ∧
      ((cellOf reads 16).limb 0).lane >>> 32 = 0 ∧ ((cellOf reads 16).limb 1).lane = 0) : Option Unit) >>= fun _ ↦
    (pure (((((((stOf reads false).set 5 (Keccak.lane (stOf reads false) 5 |||
        ((cellOf reads 13).limb 0).lane <<< 16)).set 6 (((cellOf reads 13).limb 0).lane >>> 48 |||
        ((cellOf reads 13).limb 1).lane <<< 16)).set 7 (((cellOf reads 13).limb 1).lane >>> 48 |||
        ((cellOf reads 14).limb 0).lane <<< 16 ||| ((cellOf reads 15).limb 0).lane <<< 48)).set 8
        (((cellOf reads 15).limb 0).lane >>> 16 ||| ((cellOf reads 15).limb 1).lane <<< 48)).set 9
        (((cellOf reads 15).limb 1).lane >>> 16 ||| ((cellOf reads 16).limb 0).lane <<< 48)).set 10
        (Keccak.lane (stOf reads false) 10 ||| ((cellOf reads 16).limb 0).lane >>> 16)) : Option KeccakState)) = _
  rw [hl 5 (by decide), hl 6 (by decide), hl 7 (by decide), hl 8 (by decide), hl 9 (by decide),
    hl 10 (by decide)]
  simp only [limb0_cellOf, limb1_cellOf]
  by_cases h : valOk reads
  · rw [guard, guard, ite_eq_left_of_eq_true _ _ (eq_true h.1), ite_eq_left_of_eq_true _ _ (eq_true h.2),
      ite_eq_left_of_eq_true _ _ (eq_true h)]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    by_cases h1 : stL reads false 5 >>> 16 = 0 ∧ stL reads false 6 = 0 ∧ stL reads false 7 = 0 ∧
        stL reads false 8 = 0 ∧ stL reads false 9 = 0 ∧ stL reads false 10 &&& 0xFFFF = 0
    · rw [guard, guard, ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_right_of_eq_false _ _ (eq_false fun h2 ↦ h ⟨h1, h2⟩)]
      rfl
    · rw [guard, ite_eq_right_of_eq_false _ _ (eq_false h1)]
      rfl

theorem input_val_none {fl : KeccakFlags} (hv : fl.val = true) {reads : List (K × K)} (h : ¬ valOk reads) :
    keccakInputOf fl reads = none := by
  rw [input_val_eq fl hv, ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- The lanes of `valSt`. -/
theorem getElem_valSt (reads : List (K × K)) {l : Nat} (hl : l < 25) : (valSt reads)[l] =
    if l = 5 then stL reads false 5 ||| rd reads 26 <<< 16
    else if l = 6 then rd reads 26 >>> 48 ||| rd reads 27 <<< 16
    else if l = 7 then rd reads 27 >>> 48 ||| rd reads 28 <<< 16 ||| rd reads 30 <<< 48
    else if l = 8 then rd reads 30 >>> 16 ||| rd reads 31 <<< 48
    else if l = 9 then rd reads 31 >>> 16 ||| rd reads 32 <<< 48
    else if l = 10 then stL reads false 10 ||| rd reads 32 >>> 16
    else stL reads false l := by
  have hs : (stOf reads false)[l] = stL reads false l := (getElem_lane _ hl).trans (lane_state reads _ hl)
  unfold valSt
  simp only [Vector.getElem_set, hs]
  split_ifs <;> first | rfl | omega

/-- **The input with `val`**: its bytes. -/
theorem input_val {fl : KeccakFlags} (hv : fl.val = true) {reads : List (K × K)} (h : valOk reads) :
    ∃ lanes, keccakInputOf fl reads = some lanes ∧
      ∀ l (hl : l < 25), ∀ t < 8, byteOf (lanes[l]).toBitVec t = spliceB reads (8 * l + t) := by
  refine ⟨valSt reads, by rw [input_val_eq fl hv, ite_eq_left_of_eq_true _ _ (eq_true h)], fun l hl t ht ↦ ?_⟩
  obtain ⟨hst, h28, -, h32, -⟩ := (valOk_iff reads).1 h
  have z28 := (shr_eq_zero (shr32 _)).1 h28
  have z32 := (shr_eq_zero (shr32 _)).1 h32
  have hb : ∀ l t, t < 8 → byteOf (stL reads false l).toBitVec t = stB reads (8 * l + t) := fun l t ht ↦ by
    unfold stB
    rw [show (8 * l + t) / 8 = l by omega, show (8 * l + t) % 8 = t by omega]
  rw [getElem_valSt reads hl]
  by_cases h5 : 5 ≤ l ∧ l ≤ 10
  · obtain ⟨h5, h10⟩ := h5
    interval_cases l <;> interval_cases t <;>
      simp only [↓reduceIte, Nat.reduceEqDiff, or64, shl16, shl48, shr16, shr48, byteOf_or,
        byteOf_r16, byteOf_r48,
        byteOf_l16 _ (by decide : (0 : Nat) < 8), byteOf_l48 _ (by decide : (0 : Nat) < 8),
        byteOf_l16 _ (by decide : (1 : Nat) < 8), byteOf_l48 _ (by decide : (1 : Nat) < 8),
        byteOf_l16 _ (by decide : (2 : Nat) < 8), byteOf_l48 _ (by decide : (2 : Nat) < 8),
        byteOf_l16 _ (by decide : (3 : Nat) < 8), byteOf_l48 _ (by decide : (3 : Nat) < 8),
        byteOf_l16 _ (by decide : (4 : Nat) < 8), byteOf_l48 _ (by decide : (4 : Nat) < 8),
        byteOf_l16 _ (by decide : (5 : Nat) < 8), byteOf_l48 _ (by decide : (5 : Nat) < 8),
        byteOf_l16 _ (by decide : (6 : Nat) < 8), byteOf_l48 _ (by decide : (6 : Nat) < 8),
        byteOf_l16 _ (by decide : (7 : Nat) < 8), byteOf_l48 _ (by decide : (7 : Nat) < 8),
        Nat.reduceLT, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLeDiff,
        spliceB, and_self, and_true, and_false, UInt8.or_zero, UInt8.zero_or,
        z28 4 (by decide) (by decide), z28 5 (by decide) (by decide), z32 4 (by decide) (by decide),
        z32 5 (by decide) (by decide), z32 6 (by decide) (by decide), z32 7 (by decide) (by decide),
        hb 5 0 (by decide), hb 5 1 (by decide), hb 5 2 (by decide), hb 5 3 (by decide), hb 5 4 (by decide),
        hb 5 5 (by decide), hb 5 6 (by decide), hb 5 7 (by decide), hb 10 0 (by decide), hb 10 1 (by decide),
        hb 10 2 (by decide), hb 10 3 (by decide), hb 10 4 (by decide), hb 10 5 (by decide), hb 10 6 (by decide),
        hb 10 7 (by decide), hst 42 (by decide) (by decide), hst 43 (by decide) (by decide),
        hst 44 (by decide) (by decide), hst 45 (by decide) (by decide), hst 46 (by decide) (by decide),
        hst 47 (by decide) (by decide), hst 80 (by decide) (by decide), hst 81 (by decide) (by decide)]
  · have e : spliceB reads (8 * l + t) = stB reads (8 * l + t) := by
      unfold spliceB
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    rw [e, ← hb l t ht]
    simp only [show l ≠ 5 by omega, show l ≠ 6 by omega, show l ≠ 7 by omega, show l ≠ 8 by omega,
      show l ≠ 9 by omega, show l ≠ 10 by omega, ↓reduceIte]

/-- The fill's word. -/
theorem fill_eq (fl : KeccakFlags) (reads : List (K × K)) :
    (ProverAsm.Model.Execute.keccakFill fl reads).lane = rd reads (if fl.odd then 0 else 17) := by
  unfold ProverAsm.Model.Execute.keccakFill
  cases fl.odd <;> rfl

end

end ProverX64V3Clmul.Execute.KeccakInput
