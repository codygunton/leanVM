module

public import Native.Keccak.Lanes
public import Bridge.ProverAsm.Statement.Keccak.Spec
public import Bridge.ProverAsm.Statement.Transcript.Layout
public import ProverAsm.Model.Keccak.Sponge.Many
public import ProverAsm.Commit.X64.Merkle.Bits
import ProverAsm.Heavy

/-!
# `keccak_hash`'s values

`keccak_hash` (`crates/verifier/src/hash.rs`) is the sponge of the Rust-shaped model
(`ProverAsm.Model.Keccak.Sponge`): `len / 136` whole blocks absorbed from the zero state (`stN`), the
tail padded, the first four lanes' bytes (`digest_eq`). Its code keeps the state as bytes in its frame,
so the steps are stated on bytes: a block XORed into the rate byte by byte (`lanesOf_absorb`), the
digest's bytes the state's first 32 (`getD_digestOf`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

open LeanVM.Semantics LeanVM.Protocol.KeccakHash ProverAsm.Model.Keccak.Sponge
open ProverAsm.Statement.Keccak (lanesOf)
open ProverAsm.Statement.Transcript (lanesBytes)

@[expose] public section

/-- The state after `n` whole blocks of `bs`. -/
def stN (bs : List UInt8) (n : Nat) : KeccakState :=
  absorbBlocks keccakF1600 bs n (Vector.replicate 25 0)

/-- The tail: the bytes past the whole blocks. -/
def tailOf (bs : List UInt8) : List UInt8 := bs.drop (136 * (bs.length / 136))

end

public section

theorem stN_succ (bs : List UInt8) (n : Nat) :
    stN bs (n + 1) = keccakF1600 (xorRate (stN bs n) (blockOf bs (136 * n))) := by
  rw [stN, absorbBlocks_succ_last, show n * rate = 136 * n from Nat.mul_comm n 136]
  rfl

theorem length_tailOf (bs : List UInt8) : (tailOf bs).length = bs.length % 136 := by
  rw [tailOf, List.length_drop]
  omega

/-- **The digest**: the tail padded and absorbed after the whole blocks, the first four lanes. -/
theorem digest_eq (bs : List UInt8) :
    digestOf (keccakF1600 (xorRate (stN bs (bs.length / 136)) (blockOf (padBlock (tailOf bs)) 0))) =
      digestBytes (keccak256 bs) := by
  rw [← hash_eq, ProverAsm.Model.Keccak.Sponge.hash, hashFromState, keccakF_eq, tailOf, Nat.mul_comm 136]
  rfl

/-- A lane of a state's bytes. -/
theorem lane_lanesBytes (A : KeccakState) {i : Nat} (hi : i < 25) :
    littleEndianLane (lanesBytes A) i = A[i] := by
  refine (Native.Keccak.Proof.littleEndianLane_wordsBytes A.toList i).trans ?_
  rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList, Vector.getElem?_eq_getElem hi]
  rfl

theorem length_lanesBytes (A : KeccakState) : (lanesBytes A).length = 200 := by
  show (Native.Keccak.wordsBytes A.toList).length = 200
  rw [Native.Keccak.Proof.length_wordsBytes, Vector.length_toList]

/-- The zero state's bytes. -/
theorem getD_lanesBytes_zero (j : Nat) :
    (lanesBytes (Vector.replicate 25 0)).getD j 0 = 0 := by
  rw [show lanesBytes (Vector.replicate 25 0) = List.replicate 200 0 by decide,
    List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- **A block absorbed, byte by byte**: bytes that are the state's, XOR those of `D` from `off` in the
rate, are the lanes of `xorRate`. -/
theorem lanesOf_absorb {b D : List UInt8} {A : KeccakState} {off : Nat}
    (h : ∀ j < 200, b.getD j 0 = if j < 136 then (lanesBytes A).getD j 0 ^^^ D.getD (off + j) 0
      else (lanesBytes A).getD j 0) : lanesOf b = xorRate A (blockOf D off) := by
  apply Vector.ext
  intro i hi
  have hA := lane_lanesBytes A hi
  rw [littleEndianLane_eq] at hA
  simp only [lanesOf, xorRate, Vector.getElem_ofFn, littleEndianLane_eq]
  by_cases h17 : i < 17
  · have hD : (blockOf D off)[i] = laneOf fun k ↦ D.getD (off + 8 * i + k) 0 := by
      simp only [blockOf, Vector.getElem_ofFn, fromLeBytes]
    simp only [h17, ↓reduceDIte, hD]
    show _ = A[i] ^^^ _
    rw [← hA, ← laneOf_xor]
    refine laneOf_congr fun k hk ↦ ?_
    rw [h _ (by omega), show off + (8 * i + k) = off + 8 * i + k by omega]
    simp only [show 8 * i + k < 136 by omega, ↓reduceIte]
  · simp only [h17, ↓reduceDIte]
    show _ = A[i]
    rw [← hA]
    refine laneOf_congr fun k hk ↦ ?_
    rw [h _ (by omega)]
    simp only [show ¬8 * i + k < 136 by omega, ↓reduceIte]

/-- **The digest's bytes** are the state's first 32. -/
theorem getD_digestOf (A : KeccakState) {j : Nat} (hj : j < 32) :
    (digestOf A).getD j 0 = (lanesBytes A).getD j 0 := by
  have hl : ∀ i, (hi : i < 25) → A.toList.getD i 0 = A[i] := fun i hi ↦ by
    rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList, Vector.getElem?_eq_getElem hi]
    rfl
  show (Native.Keccak.wordsBytes [A[0], A[1], A[2], A[3]]).getD j 0 =
    (Native.Keccak.wordsBytes A.toList).getD j 0
  rw [Native.Keccak.Proof.getD_wordsBytes, Native.Keccak.Proof.getD_wordsBytes]
  have h4 : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3 := by omega
  rcases h4 with h | h | h | h <;> rw [h, hl _ (by decide)] <;> rfl

theorem length_digest (bs : List UInt8) : (digestBytes (keccak256 bs)).length = 32 := by
  simp [digestBytes, wordBytes]

/-- **The padded block's bytes**, from the tail over zeros. -/
theorem getD_pad (bs : List UInt8) {j : Nat} (hj : j < 136) :
    (padBlock (tailOf bs)).getD j 0 =
      ((if j < bs.length % 136 then bs.getD (136 * (bs.length / 136) + j) 0 else 0) ^^^
        (if j = bs.length % 136 then 1 else 0)) ^^^ (if j = 135 then 0x80 else 0) := by
  have hlt : bs.length % 136 < 136 := Nat.mod_lt _ (by decide)
  rw [getD_padBlock _ (by rw [length_tailOf]; exact hlt) hj, length_tailOf]
  congr 2
  split
  · rw [tailOf, getD_drop]
  · exact getD_of_length_le _ (by rw [length_tailOf]; omega)

/-! ## The whole blocks' count -/

/-- The multiply-high by `0xF0F0F0F0F0F0F0F1` holds the quotient by 136 from bit 7. -/
theorem mulhi136 {x : Nat} (hx : x < 2 ^ 64) : x * 17361641481138401521 / 2 ^ 64 / 2 ^ 7 = x / 136 :=
  ProverAsm.Commit.X64.Merkle.div136 hx

/-- A 64-bit number with its low 7 bits cleared. -/
theorem and_neg128 {x : Nat} (hx : x < 2 ^ 64) : x &&& (2 ^ 64 - 2 ^ 7) = x / 2 ^ 7 * 2 ^ 7 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow,
    show 2 ^ 64 - 2 ^ 7 = (2 ^ 57 - 1) * 2 ^ 7 by decide, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases h7 : 7 ≤ i
  · rw [Nat.sub_add_cancel h7]
    by_cases h64 : i < 64
    · simp [h7, show i - 7 < 57 by omega]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
  · simp [h7]

end

#guard_axioms digest_eq
#guard_axioms lanesOf_absorb
#guard_axioms getD_digestOf

end ProverX64V3Clmul.Shim.ProgramNew.KeccakHash
