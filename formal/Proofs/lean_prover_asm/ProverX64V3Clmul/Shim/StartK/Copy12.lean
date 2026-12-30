module

public import Elf.X64.Sym.Cfg.At2

/-!
# A 12-byte copy of a `vec_with` result

`start` copies a `vec_with` result's pointer and length (12 bytes at `28(%rsp)`, from byte `4` of
the word at `24(%rsp)` on) into a `Vec` slot with a 4-byte move of the word's low half, an 8-byte
move from `28(%rsp)` and a 4-byte move from `36(%rsp)`. The walk's leaf holds the 8-byte value as
its bytes, `cat12 a b` of the two words' ghosts `a`, `b`; the slot's two words are then the two
words again (`copy12_of_match`), which no word check of a cut reads from the three writes.

`copyAt S o a b`: the leaf `S`'s newest writes over the 16 bytes from `o` of the frame are the three
moves.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

theorem testBit_lt256 {a : Nat} (ha : a < 256) {j : Nat} (hj : 8 ≤ j) : a.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hj
    simpa using this))

theorem add_shl8_eq_or (a b : BitVec 64) (ha : a.toNat < 256) : a + b <<< 8 = a ||| b <<< 8 := by
  apply BitVec.add_eq_or_of_and_eq_zero
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_zero]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.zero_testBit]
  by_cases hj : j < 8
  · simp [show ¬ j ≥ 8 by omega]
  · rw [testBit_lt256 ha (by omega)]
    simp

theorem byteOf_add_shl (a b : BitVec 64) (ha : a.toNat < 256) {t : Nat} (ht : t < 8) :
    byteOf (a + b <<< 8) t = if t = 0 then byteOf a 0 else byteOf b (t - 1) := by
  rw [add_shl8_eq_or a b ha]
  apply UInt8.toNat_inj.mp
  split
  · subst t
    simp only [byteOf, UInt8.toNat_ofNat']
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.toNat_or, Nat.testBit_or,
      BitVec.toNat_shiftLeft, Nat.testBit_shiftLeft]
    by_cases hj : j < 8
    · simp only [hj, decide_true, Bool.true_and, Nat.mul_zero, Nat.add_zero,
        show ¬ j ≥ 8 by omega, decide_false, Bool.false_and, Bool.and_false, Bool.or_false]
    · simp [hj]
  · simp only [byteOf, UInt8.toNat_ofNat']
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.toNat_or, Nat.testBit_or,
      BitVec.toNat_shiftLeft, Nat.testBit_shiftLeft]
    by_cases hj : j < 8
    · rw [testBit_lt256 ha (by omega)]
      simp only [hj, decide_true, Bool.true_and, Bool.false_or, show j + 8 * t < 64 by omega,
        show j + 8 * t ≥ 8 by omega]
      congr 1
      omega
    · simp [hj]

theorem byteOf_bytesOf' (x : BitVec 64) {s n t : Nat} (ht : t < n) (hst : s + t < 8) :
    byteOf (Sym.bytesOf x s n) t = byteOf x (s + t) := by
  apply UInt8.toNat_inj.mp
  rw [byteOf, byteOf, UInt8.toNat_ofNat', UInt8.toNat_ofNat', Sym.bytesOf]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < 8
  · simp only [hj, decide_true, Bool.true_and, show j + 8 * t < 64 by omega,
      show j + 8 * t < 8 * n by omega]
    congr 1
    omega
  · simp [hj]

theorem bytesOf1_lt (x : BitVec 64) (s : Nat) : (Sym.bytesOf x s 1).toNat < 256 := by
  rw [Sym.bytesOf, BitVec.toNat_ofNat]
  have h1 : x.toNat / 2 ^ (8 * s) % 2 ^ (8 * 1) < 2 ^ (8 * 1) := Nat.mod_lt _ (by decide)
  have h2 : (2 : Nat) ^ (8 * 1) = 256 := by decide
  rw [h2] at h1
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide))]
  exact h1

/-- The 8 bytes from byte `4` of `.var a` on, then the first 4 of `.var b`, as the walk builds
them (each byte added to the rest shifted by `8`). -/
def cat12 (a b : Nat) : Sym :=
  .bin .add .W64 (.un (.bytes 4 1) .W64 (.var a)) (.bin .shl .W64
    (.bin .add .W64 (.un (.bytes 5 1) .W64 (.var a)) (.bin .shl .W64
      (.bin .add .W64 (.un (.bytes 6 1) .W64 (.var a)) (.bin .shl .W64
        (.bin .add .W64 (.un (.bytes 7 1) .W64 (.var a)) (.bin .shl .W64
          (.bin .add .W64 (.un (.bytes 0 1) .W64 (.var b)) (.bin .shl .W64
            (.bin .add .W64 (.un (.bytes 1 1) .W64 (.var b)) (.bin .shl .W64
              (.bin .add .W64 (.un (.bytes 2 1) .W64 (.var b)) (.bin .shl .W64
                (.un (.bytes 3 1) .W64 (.var b)) (.lit 8)))
              (.lit 8)))
            (.lit 8)))
          (.lit 8)))
        (.lit 8)))
      (.lit 8)))
    (.lit 8))

/-- The write found at byte `i` of the 16 bytes from `o`: the low half of `.var a`, `cat12 a b`,
the high half of `.var b`. -/
def copyPiece (a b i : Nat) : Sym × Nat :=
  if i < 4 then (.un (.bytes 0 4) .W64 (.var a), i)
  else if i < 12 then (cat12 a b, i - 4) else (.un (.bytes 4 4) .W64 (.var b), i - 12)

/-- The leaf `S`'s newest writes over the frame's 16 bytes from `o` are the copy of `a`, `b`. -/
def copyAt (S : SState) (o a b : Nat) : Bool :=
  (List.range 16).all fun i ↦ findWrite 0 (o + i) S.mem == some (copyPiece a b i)

theorem byteOf_step (x b : BitVec 64) (s : Nat) {t : Nat} (ht : t < 8) :
    byteOf (Sym.bytesOf x s 1 + b <<< 8) t =
      if t = 0 then byteOf (Sym.bytesOf x s 1) 0 else byteOf b (t - 1) :=
  byteOf_add_shl _ _ (bytesOf1_lt x s) ht

theorem eval_shl8 [Kraken.Labels] (env : Env) (a : Sym) :
    (Sym.bin .shl .W64 a (.lit 8)).eval env = a.eval env <<< 8 := by
  show BinOp.apply .shl .W64 (a.eval env) (BitVec.ofNat 64 8) = _
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_8]

theorem eval_add [Kraken.Labels] (env : Env) (a b : Sym) :
    (Sym.bin .add .W64 a b).eval env = a.eval env + b.eval env := by
  show BinOp.apply .add .W64 (a.eval env) (b.eval env) = _
  simp only [BinOp.apply, low_W64, ext_W64]

theorem eval_bytes [Kraken.Labels] (env : Env) (j s n : Nat) :
    (Sym.un (.bytes s n) .W64 (.var j)).eval env = Sym.bytesOf (env.vars j) s n := rfl

/-- **`cat12 a b`'s bytes**: bytes `4` to `7` of `a`, then bytes `0` to `3` of `b`. -/
theorem byteOf_cat12 [Kraken.Labels] (env : Env) (a b : Nat) {t : Nat} (ht : t < 8) :
    byteOf ((cat12 a b).eval env) t =
      if t < 4 then byteOf (env.vars a) (t + 4) else byteOf (env.vars b) (t - 4) := by
  unfold cat12
  simp only [eval_add, eval_shl8, eval_bytes]
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [byteOf_step, ↓reduceIte, Nat.reduceSub, Nat.reduceAdd,
      Nat.succ_ne_zero, Nat.reduceLT, byteOf_bytesOf'] <;> rfl

/-- **The copy's two words** from a leaf whose writes over the frame's 16 bytes from `o` are the
copy of `a`, `b` (`copyAt`): `a`'s 8 bytes, then `b`'s. -/
theorem copy12_of_match [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {base : BitVec 64} {n o a b : Nat} (hb : env.regions[0]? = some (base, n))
    (hn : o + 16 ≤ n) (hc : copyAt S o a b = true) :
    (∀ i < 8, m.dmem.get? (base + BitVec.ofNat 64 (o + i)) = some (byteOf (env.vars a) i)) ∧
      ∀ i < 8, m.dmem.get? (base + BitVec.ofNat 64 (o + 8 + i)) = some (byteOf (env.vars b) i) := by
  have hbyte : ∀ i < 16, m.dmem.get? (base + BitVec.ofNat 64 (o + i)) =
      some (byteOf ((copyPiece a b i).1.eval env) (copyPiece a b i).2) := fun i hi ↦ by
    rw [hm.mem 0 base n hb (o + i) (by omega), memByte,
      beq_iff_eq.mp (List.all_eq_true.mp hc i (List.mem_range.mpr hi))]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hbyte i (by omega)]
    unfold copyPiece
    by_cases h4 : i < 4
    · simp only [h4, ↓reduceIte, eval_bytes]
      rw [byteOf_bytesOf' _ h4 (by omega), Nat.zero_add]
    · simp only [h4, ↓reduceIte, show i < 12 by omega]
      rw [byteOf_cat12 env a b (by omega)]
      simp only [show i - 4 < 4 by omega, ↓reduceIte, Nat.sub_add_cancel (show 4 ≤ i by omega)]
  · rw [show o + 8 + i = o + (8 + i) by omega, hbyte (8 + i) (by omega)]
    unfold copyPiece
    by_cases h4 : i < 4
    · simp only [show ¬ 8 + i < 4 by omega, show 8 + i < 12 by omega, ↓reduceIte]
      rw [byteOf_cat12 env a b (by omega)]
      simp only [show ¬ 8 + i - 4 < 4 by omega, ↓reduceIte, show 8 + i - 4 - 4 = i by omega]
    · simp only [show ¬ 8 + i < 4 by omega, show ¬ 8 + i < 12 by omega, ↓reduceIte, eval_bytes]
      rw [byteOf_bytesOf' _ (by omega : 8 + i - 12 < 4) (by omega), show 4 + (8 + i - 12) = i by omega]

end

end ProverX64V3Clmul.Shim.StartK
