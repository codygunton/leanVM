module

public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import ProverAsm.Model.Keccak.Sponge.Bytes
public import ProverAsm.Runtime.Bytes
public import ProverX64V3Clmul.Execute.SegRun.WriteSafe

/-!
# `place_value`'s bytes

The model's `placeValue` (`Model/Execute/Model.lean`) reads the cells' limbs as bytes
(`priorBytes`), puts the output's value at byte `2 c` (`spliced`) and reads the cells back
(`littleEndianLane`). Here, what the machine proof needs of it:

- `bytes_prior`: the bytes of `prior`'s limbs in memory (`LimbsAt`) are `priorBytes prior`;
- `spliced_getElem?`: byte `i` of `spliced` is the value's within it, else `prior`'s;
- `limbsAt_of_bytes`: memory holding `spliced`'s bytes holds `placeValue`'s limbs (`LimbsAt`);
- `outputValue_getElem?`: the value's bytes are the first lanes'.
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash
open ProverAsm.Model.Execute (placeValue)
open ProverAsm.Model.Keccak.Sponge (laneOf littleEndianLane_eq testBit_laneOf)
open ProverX64V3Clmul.Execute.SegWalk (LimbsAt)

@[expose] public section

/-- The bytes of the cells of limbs `prior`, as `placeValue` reads them. -/
def priorBytes (prior : List (K × K)) : List UInt8 :=
  prior.flatMap fun (a, b) ↦ K.toBytes a ++ K.toBytes b

/-- The cells' bytes with the output's value at byte `o`, as `placeValue` writes them. -/
def spliced (prior : List (K × K)) (lanes : KeccakState) (o : Nat) : List UInt8 :=
  (priorBytes prior).take o ++ outputValue lanes ++ (priorBytes prior).drop (o + keccakValueBytes)

end

public section

theorem placeValue_eq (prior : List (K × K)) (lanes : KeccakState) (c : Fin 8) :
    placeValue prior lanes c = (List.range prior.length).map fun k ↦
      (K.ofLane (littleEndianLane (spliced prior lanes (2 * c.val)) (2 * k)),
        K.ofLane (littleEndianLane (spliced prior lanes (2 * c.val)) (2 * k + 1))) := rfl

/-! ## Words and bytes -/

/-- Byte `t` of `wordBytes x` is byte `t` of its bits. -/
theorem wordBytes_getElem? (x : UInt64) {t : Nat} (ht : t < 8) :
    (wordBytes x)[t]? = some (Sym.byteOf x.toBitVec t) := by
  rw [wordBytes, List.getElem?_map, List.getElem?_range ht, Option.map_some]
  congr 1
  apply UInt8.toNat_inj.mp
  rw [Sym.byteOf, UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    show (8 * t).toUInt64.toNat % 64 = 8 * t by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega,
    Nat.shiftRight_eq_div_pow]
  rfl

theorem wordBytes_length (x : UInt64) : (wordBytes x).length = 8 := by simp [wordBytes]

/-- **The bytes of a lane of bytes**: byte `t < 8` of `laneOf f` is `f t`. -/
theorem byteOf_laneOf (f : Nat → UInt8) {t : Nat} (ht : t < 8) :
    Sym.byteOf (laneOf f).toBitVec t = f t := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Sym.byteOf, UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    UInt64.toNat_toBitVec]
  by_cases hj : j < 8
  · rw [testBit_laneOf, show (j + 8 * t) / 8 = t by omega, show (j + 8 * t) % 8 = j by omega]
    simp [hj, show j + 8 * t < 64 by omega]
  · simp only [hj, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (f t).toNat_lt
      (Nat.pow_le_pow_right (by omega) (by omega)))).symm

/-- **A word from its bytes**: the 8 bytes from `a` those of `x` make `WordAt`. -/
theorem wordAt_of_bytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ t < 8, d.get? (a + BitVec.ofNat 64 t) = some (Sym.byteOf x t)) : WordAt d a 8 x.toNat :=
  wordAt_of_digits (by have := x.isLt; simpa using this) fun i hi ↦ by
    rw [h i hi, Sym.byteOf, Nat.pow_mul]

/-! ## `prior`'s bytes -/

theorem priorBytes_cons (a b : K) (prior : List (K × K)) :
    priorBytes ((a, b) :: prior) = K.toBytes a ++ K.toBytes b ++ priorBytes prior := by
  simp [priorBytes]

theorem priorBytes_length (prior : List (K × K)) : (priorBytes prior).length = 16 * prior.length := by
  induction prior with
  | nil => rfl
  | cons p prior ih =>
    obtain ⟨a, b⟩ := p
    rw [priorBytes_cons, List.length_append, List.length_append, ih, List.length_cons]
    simp only [K.toBytes, wordBytes_length]
    omega

/-- **Byte `16 k + t` of `priorBytes`**: byte `t` of cell `k`'s limbs. -/
theorem priorBytes_getElem? (prior : List (K × K)) {k t : Nat} (hk : k < prior.length)
    (ht : t < 16) : (priorBytes prior)[16 * k + t]? =
      some (if t < 8 then Sym.byteOf prior[k].1.lane.toBitVec t
        else Sym.byteOf prior[k].2.lane.toBitVec (t - 8)) := by
  induction prior generalizing k with
  | nil => cases hk
  | cons p prior ih =>
    obtain ⟨a, b⟩ := p
    rw [priorBytes_cons]
    have h16 : (K.toBytes a ++ K.toBytes b).length = 16 := by
      simp [K.toBytes, wordBytes_length]
    cases k with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by omega)]
      simp only [List.getElem_cons_zero]
      by_cases h8 : t < 8
      · rw [List.getElem?_append_left (by simp [K.toBytes, wordBytes_length]; omega), ite_eq_left_of_eq_true _ _ (eq_true h8)]
        exact wordBytes_getElem? _ h8
      · rw [List.getElem?_append_right (by simp [K.toBytes, wordBytes_length]; omega), ite_eq_right_of_eq_false _ _ (eq_false h8)]
        simp only [K.toBytes, wordBytes_length]
        exact wordBytes_getElem? _ (by omega)
    | succ k =>
      rw [List.getElem?_append_right (by omega), h16,
        show 16 * (k + 1) + t - 16 = 16 * k + t by omega]
      exact ih (by simpa using hk)

/-- **`prior`'s bytes in memory**: `LimbsAt` holds `priorBytes`. -/
theorem bytes_prior {d : DataMem} {a : BitVec 64} {prior : List (K × K)}
    (h : LimbsAt d a prior) {i : Nat} (hi : i < 16 * prior.length) :
    d.get? (a + BitVec.ofNat 64 i) = (priorBytes prior)[i]? := by
  obtain ⟨k, t, ht, rfl⟩ : ∃ k t, t < 16 ∧ i = 16 * k + t := ⟨i / 16, i % 16, Nat.mod_lt _ (by omega),
    (Nat.div_add_mod i 16).symm⟩
  have hk : k < prior.length := by omega
  rw [priorBytes_getElem? prior hk ht]
  obtain ⟨h1, h2⟩ := h k hk
  by_cases h8 : t < 8
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h8), ← bytes_of_wordAt (by simpa using h1) t h8, addr_add]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h8), ← bytes_of_wordAt (by simpa using h2) (t - 8) (by omega), addr_add]
    congr 3
    omega

/-! ## The value -/

theorem outputValue_length (lanes : KeccakState) : (outputValue lanes).length = keccakValueBytes := by
  simp [outputValue, keccakValueBytes, wordBytes_length]

/-- **Byte `j < 20` of the value**: byte `j % 8` of lane `j / 8`. -/
theorem outputValue_getElem? (lanes : KeccakState) {j : Nat} (hj : j < keccakValueBytes) :
    (outputValue lanes)[j]? = some (Sym.byteOf (Keccak.lane lanes (j / 8)).toBitVec (j % 8)) := by
  have e : outputValue lanes = (wordBytes (Keccak.lane lanes 0) ++ (wordBytes (Keccak.lane lanes 1) ++
      (wordBytes (Keccak.lane lanes 2) ++ []))).take keccakValueBytes := rfl
  have l8 := wordBytes_length
  have hk : keccakValueBytes = 20 := rfl
  rw [e, List.getElem?_take, ite_eq_left_of_eq_true _ _ (eq_true hj)]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 8 ∧ j = 8 * q + r := ⟨j / 8, j % 8, Nat.mod_lt _ (by omega),
    (Nat.div_add_mod j 8).symm⟩
  rw [show (8 * q + r) / 8 = q by omega, show (8 * q + r) % 8 = r by omega]
  have hq : q < 3 := by omega
  interval_cases q
  · rw [List.getElem?_append_left (by rw [l8]; omega), show 8 * 0 + r = r by omega]
    exact wordBytes_getElem? _ hr
  · rw [List.getElem?_append_right (by rw [l8]; omega), l8,
      List.getElem?_append_left (by rw [l8]; omega), show 8 * 1 + r - 8 = r by omega]
    exact wordBytes_getElem? _ hr
  · rw [List.getElem?_append_right (by rw [l8]; omega), l8,
      List.getElem?_append_right (by rw [l8]; omega), l8,
      List.getElem?_append_left (by rw [l8]; omega), show 8 * 2 + r - 8 - 8 = r by omega]
    exact wordBytes_getElem? _ hr

/-- **Byte `i` of the spliced cells**: the value's within `[o, o + 20)`, else `prior`'s. -/
theorem spliced_getElem? (prior : List (K × K)) (lanes : KeccakState) {o i : Nat}
    (ho : o + keccakValueBytes ≤ 16 * prior.length) (hi : i < 16 * prior.length) :
    (spliced prior lanes o)[i]? = if o ≤ i ∧ i < o + keccakValueBytes
      then (outputValue lanes)[i - o]? else (priorBytes prior)[i]? := by
  have hl := priorBytes_length prior
  have hv := outputValue_length lanes
  rw [spliced]
  by_cases h1 : i < o
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), List.append_assoc,
      List.getElem?_append_left (by simp; omega),
      List.getElem?_take, ite_eq_left_of_eq_true _ _ (eq_true h1)]
  · rw [List.append_assoc, List.getElem?_append_right (by simp; omega),
      List.length_take, Nat.min_eq_left (by omega)]
    by_cases h2 : i < o + keccakValueBytes
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, h2⟩), List.getElem?_append_left (by omega)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), List.getElem?_append_right (by omega), hv,
        List.getElem?_drop]
      congr 1
      omega

theorem spliced_length (prior : List (K × K)) (lanes : KeccakState) {o : Nat}
    (ho : o + keccakValueBytes ≤ 16 * prior.length) :
    (spliced prior lanes o).length = 16 * prior.length := by
  have hl := priorBytes_length prior
  have hv := outputValue_length lanes
  simp only [spliced, List.length_append, List.length_take, List.length_drop]
  omega

/-! ## The cells read back -/

/-- **Memory holding the bytes `bs`** of `n` cells holds their limbs `littleEndianLane` reads. -/
theorem limbsAt_of_bytes {d : DataMem} {a : BitVec 64} {bs : List UInt8} {n : Nat}
    (hl : bs.length = 16 * n) (h : ∀ i < 16 * n, d.get? (a + BitVec.ofNat 64 i) = bs[i]?) :
    LimbsAt d a ((List.range n).map fun k ↦
      (K.ofLane (littleEndianLane bs (2 * k)), K.ofLane (littleEndianLane bs (2 * k + 1)))) := by
  intro k hk
  simp only [List.length_map, List.length_range] at hk
  simp only [List.getElem_map, List.getElem_range]
  have hw : ∀ (j o : Nat), j = 2 * k + o → o < 2 →
      WordAt d (a + BitVec.ofNat 64 (16 * k + 8 * o)) 8 (littleEndianLane bs j).toNat := by
    intro j o hj ho
    rw [littleEndianLane_eq, ← UInt64.toNat_toBitVec]
    refine wordAt_of_bytes fun t ht ↦ ?_
    rw [byteOf_laneOf _ ht, addr_add, h _ (by omega), show 8 * j + t = 16 * k + 8 * o + t by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  exact ⟨by simpa using hw (2 * k) 0 rfl (by decide), by simpa using hw (2 * k + 1) 1 rfl (by decide)⟩

end

end ProverX64V3Clmul.Execute.PlaceValue
