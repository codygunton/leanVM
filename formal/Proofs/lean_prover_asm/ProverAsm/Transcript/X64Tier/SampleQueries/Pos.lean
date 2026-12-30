module

public import ProverAsm.Transcript.X64Tier.SampleQueries.Contract
public import ProverAsm.Transcript.X64Tier.SampleQueries.Exec
public import ProverAsm.Transcript.X64Tier.SampleVec.Loop
public import ProverAsm.Bus.X64.Kit
public import Elf.X64.Sym.LinSound

/-!
# A position's word, and the loop on the model

- The words of the setup, checked for each `D < 64`: `tzcnt`'s result, the mask, `divb`'s quotient.
- `pos_apply`: the two limbs shifted right and masked are the model's `window`.
- `Limbs`: the challenge's three limbs and a zero limb, 32 bytes.
- `drive_step`, `drive_done`: one pass of the model's loop on the sponge.
-/

namespace ProverAsm.Transcript.X64Tier.SampleQueries

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement.Transcript
open ProverAsm.Contract.Whir (driveSS)
open ProverAsm.Model.Whir.Recursive (window sampleLoop sampleQueriesOrdered)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.KeccakHash

/-! ## The setup's words -/

public section

theorem ctz_two_pow : ∀ d < 64, UnOp.apply .ctz .W64 (BitVec.ofNat 64 (2 ^ d)) = BitVec.ofNat 64 d := by
  decide +kernel

theorem mask_apply :
    ∀ d < 64, BinOp.apply .sub .W64 (BitVec.ofNat 64 (2 ^ d)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (2 ^ d - 1) := by
  decide +kernel

/-- `divb`'s quotient of `192` by `d`, taken from AL. -/
theorem per_apply : ∀ d < 64, 0 < d →
    UnOp.apply (.zext .W8) .W32 (UnOp.apply .trunc .W32 (divbRax 192#64 (low .W8 (BitVec.ofNat 64 d)))) =
      BitVec.ofNat 64 (192 / d) := by decide +kernel

/-- `divb` does not trap. -/
theorem divb_ok : ∀ d < 64, 0 < d → (low .W8 (BitVec.ofNat 64 d)).toNat ≠ 0 ∧
    (low .W16 192#64).toNat / (low .W8 (BitVec.ofNat 64 d)).toNat < 256 := by decide +kernel

/-! ## A position's word -/

theorem limb_apply : ∀ t < 192, (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 t)
    (BitVec.ofNat 64 6)) (BitVec.ofNat 64 8)).toNat = 8 * (t / 64) := by decide +kernel

theorem limb_lt : ∀ t < 192, (BinOp.apply .shr .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 6)).toNat < 3 := by
  decide +kernel

theorem count_apply : ∀ t < 192, shiftCount .W64 (BinOp.apply .and .W32
    (UnOp.apply .trunc .W32 (BitVec.ofNat 64 t)) (BitVec.ofNat 64 63)) = t % 64 := by decide +kernel

/-- `shrd` of two words by `s < 64`: the low 64 bits of the 128, shifted. -/
theorem shrd_toNat {L H s : Nat} (hL : L < 2 ^ 64) (hH : H < 2 ^ 64) {z : BitVec 64} (hc : shiftCount .W64 z = s)
    (hs : s < 64) : (TernOp.apply .shrd .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 H) z).toNat =
      ((L ||| H <<< 64) >>> s) % 2 ^ 64 := by
  have hLb : ∀ t, 64 ≤ t → L.testBit t = false := fun t ht ↦
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hL (Nat.pow_le_pow_right (by decide) ht))
  have eL : (BitVec.ofNat 64 L).toNat = L := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]
  have eH : (BitVec.ofNat 64 H).toNat = H := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hH]
  apply Nat.eq_of_testBit_eq
  intro i
  rcases Nat.eq_zero_or_pos s with rfl | h0
  · have e : TernOp.apply .shrd .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 H) z = BitVec.ofNat 64 L := by
      simp only [TernOp.apply, hc, beq_self_eq_true, ↓reduceIte, low_W64, ext_W64]
    rw [e, eL, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.zero_add]
    by_cases hi : i < 64
    · simp [hi, show ¬ 64 ≤ i by omega]
    · simp [hi, hLb i (by omega)]
  · rw [Lin.shrd_eq _ _ _ hc h0 hs, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, eL, eH,
      Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hi : i < 64
    · by_cases h : 64 ≤ s + i
      · simp [hi, h, show i - (64 - s) = s + i - 64 by omega, show 64 ≤ i + s by omega]
      · simp [hi, h, show ¬ 64 ≤ i + s by omega]
    · simp [hi, hLb (s + i) (by omega)]

end

@[expose] public section

/-- The limbs a position is read from. -/
def limbs (c : E) : List UInt64 := [c.c0.lane, c.c1.lane, c.c2.lane, 0]

/-- The challenge's limbs and a zero limb, 32 bytes from `a`. -/
def Limbs (d : DataMem) (a : BitVec 64) (c : E) : Prop := BytesAt d a (c.toBytes ++ wordBytes 0)

end

public section

theorem window_lt (c : E) (D j : Nat) : window c D (2 ^ D) j < 2 ^ D := by
  have : 0 < 2 ^ D := Nat.two_pow_pos D
  unfold window
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

/-- **A position's word is the model's**: position `j` of the challenge `c`, its first bit `t = j D`. -/
theorem pos_apply (c : E) {D j t : Nat} (hD : D < 64) (ht : t = j * D) (h192 : t < 192) :
    BinOp.apply .and .W64 (TernOp.apply .shrd .W64 ((limbs c).getD (t / 64) 0).toBitVec
        ((limbs c).getD (t / 64 + 1) 0).toBitVec
        (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 t)) (BitVec.ofNat 64 63)))
      (BitVec.ofNat 64 (2 ^ D - 1)) = BitVec.ofNat 64 (window c D (2 ^ D) j) := by
  have hp : 2 ^ D < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hD
  have hw := window_lt c D j
  have hg : ∀ k, [Verifier.kToNat c.c0, Verifier.kToNat c.c1, Verifier.kToNat c.c2, 0].getD k 0 =
      ((limbs c).getD k 0).toNat := fun k ↦ by
    match k with
    | 0 | 1 | 2 | 3 => rfl
    | k + 4 => rfl
  have e : ∀ w : UInt64, w.toBitVec = BitVec.ofNat 64 w.toNat := fun w ↦ by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, UInt64.toNat_toBitVec, Nat.mod_eq_of_lt w.toNat_lt]
  apply BitVec.eq_of_toNat_eq
  rw [e, e]
  have ha : ∀ x y : BitVec 64, BinOp.apply .and .W64 x y = x &&& y := fun x y ↦ by
    simp only [BinOp.apply, low_W64, ext_W64]
  have hm : (BitVec.ofNat 64 (2 ^ D - 1)).toNat = 2 ^ D - 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hp)]
  have hv : (BitVec.ofNat 64 (window c D (2 ^ D) j)).toNat = window c D (2 ^ D) j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hw hp)]
  rw [ha, BitVec.toNat_and, shrd_toNat (UInt64.toNat_lt _) (UInt64.toNat_lt _) (count_apply t h192)
      (Nat.mod_lt _ (by decide)), hm, hv]
  unfold window
  simp only [hg, ← ht]

/-! ## The limbs in memory -/

theorem length_wordBytes (w : UInt64) : (wordBytes w).length = 8 := by simp [wordBytes]

theorem drop_words : ∀ (ws : List UInt64) (k : Nat) (h : k < ws.length),
    ((ws.flatMap wordBytes).drop (8 * k)).take 8 = wordBytes ws[k]
  | w :: ws, 0, _ => by
    rw [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.take_left' (length_wordBytes w)]
    rfl
  | w :: ws, k + 1, h => by
    rw [List.flatMap_cons, show 8 * (k + 1) = 8 + 8 * k by omega, ← List.drop_drop,
      List.drop_left' (length_wordBytes w)]
    exact drop_words ws k (by simpa using h)

theorem limbs_bytes (c : E) : c.toBytes ++ wordBytes 0 = (limbs c).flatMap wordBytes := by
  simp [E.toBytes, E.limb, limbs, K.toBytes]

/-- Limb `k`'s 8 bytes. -/
theorem Limbs.word {d : DataMem} {a : BitVec 64} {c : E} (h : Limbs d a c) {k : Nat} (hk : k < 4) :
    BytesAt d (a + BitVec.ofNat 64 (8 * k)) (wordBytes ((limbs c).getD k 0)) := by
  have hl : k < (limbs c).length := hk
  have h1 := SampleVec.BytesAt.take (BytesAt.drop h (8 * k)) 8
  rw [limbs_bytes, drop_words _ k hl] at h1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  exact h1

theorem length_limbs (c : E) : (c.toBytes ++ wordBytes 0).length = 32 := by
  rw [List.length_append, NativeProver.Transcript.length_toBytes, length_wordBytes]

/-! ## The model's loop on the sponge -/

/-- One pass: a challenge, then its positions. -/
theorem drive_step {B D per n f : Nat} {out : List Nat} (h : out.length < n) (s : Sponge) (pf : List UInt8) :
    driveSS (sampleLoop B D per n (f + 1) out) s pf =
      driveSS (sampleLoop B D per n f
        (out ++ (List.range (min per (n - out.length))).map (window (sampled s).1 D B))) (sampled s).2 pf := by
  rw [sampleLoop, ite_eq_left h]
  rfl

/-- The loop is over. -/
theorem drive_done {B D per n f : Nat} {out : List Nat} (h : ¬ out.length < n) (s : Sponge) (pf : List UInt8) :
    driveSS (sampleLoop B D per n f out) s pf = some (out, s, pf) := by
  cases f with
  | zero => rfl
  | succ f => rw [sampleLoop, ite_eq_right h]; rfl

theorem drive_start (D n : Nat) (s : Sponge) (pf : List UInt8) :
    driveSS (sampleQueriesOrdered (2 ^ D) n) s pf = driveSS (sampleLoop (2 ^ D) D (192 / D) n n []) s pf := by
  unfold sampleQueriesOrdered
  rw [Nat.log2_two_pow]

end

end ProverAsm.Transcript.X64Tier.SampleQueries
