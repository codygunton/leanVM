module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Contract
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Arith
import Mathlib.Tactic.Ring

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): the flags' bits the writes test

The handler keeps the op's flags as words (`Keccak.FlagsKept`): the op's bytes `1` to `4` at
`1312(%rsp)`, its `u32` at `4` shifted by `8` and by `16` at `1076` and `1080`. The writes test
one bit of each: `out_odd` (`1312` bit `8`), `two` (`1076` bit `0`), the placed write's tag
(`1080` bit `0`):

- `outOdd_bit`, `two_bit`, `place_bit`: those bits are the flags' (`KeccakAt`);
- `bit0_eval`, `bit8_eval`: a walk's tests of a value's bit `0` and bit `8`, as `decide`s.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (wordOf_add)
open LeanVM.Semantics

public section

/-! ## Bytes of a word -/

/-- A byte's word is below `256`. -/
theorem byte_lt (d : DataMem) (a : BitVec 64) : wordOf d a 1 < 256 := by
  simp only [wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  exact UInt8.toNat_lt _

/-- **Bit `8` of a word** of at least two bytes: bit `0` of its byte `1`. -/
theorem word_byte1 (d : DataMem) (a : BitVec 64) (n : Nat) :
    wordOf d a (1 + (1 + n)) / 2 ^ 8 % 2 = wordOf d (a + 1#64) 1 % 2 := by
  rw [wordOf_add d a 1, wordOf_add d (a + BitVec.ofNat 64 1) 1]
  have h0 := byte_lt d a
  rw [show (2 : Nat) ^ 8 = 256 ^ 1 from rfl, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt (by simpa using h0), Nat.zero_add, Nat.pow_one]
  omega

/-- **Bit `16` of a word** of at least three bytes: bit `0` of its byte `2`. -/
theorem word_byte2 (d : DataMem) (a : BitVec 64) (n : Nat) :
    wordOf d a (2 + (1 + n)) / 2 ^ 16 % 2 = wordOf d (a + 2#64) 1 % 2 := by
  rw [wordOf_add d a 2, wordOf_add d (a + BitVec.ofNat 64 2) 1]
  have h0 : wordOf d a 2 < 256 ^ 2 := by
    rw [show 2 = 1 + 1 from rfl, wordOf_add d a 1]
    have := byte_lt d a; have := byte_lt d (a + BitVec.ofNat 64 1); omega
  rw [show (2 : Nat) ^ 16 = 256 ^ 2 from rfl, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt h0, Nat.zero_add]
  omega

/-! ## The flags' bits -/

variable {c : OpCtx} {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2}
  {flags : KeccakFlags}

/-- A `Bool`'s byte, its bit `0`. -/
theorem toNat_mod2 (b : Bool) : b.toNat % 2 = b.toNat := by cases b <;> rfl

/-- **`out_odd`**: bit `8` of the op's bytes `1` to `4` (`1312(%rsp)`). -/
theorem outOdd_bit (h : KeccakAt c mo tail b8 cap out x flags) :
    opWord c 1 4 / 2 ^ 8 % 2 = flags.outOdd.toNat := by
  have hb : wordOf c.m0.dmem (c.q + 1#64 + 1#64) 1 = flags.outOdd.toNat := h.1.2.1.2
  unfold opWord
  rw [show (4 : Nat) = 1 + (1 + 2) from rfl, word_byte1, hb, toNat_mod2]

/-- **`two`**: bit `8` of the op's `u32` at `4` (`1076(%rsp)` bit `0`). -/
theorem two_bit (h : KeccakAt c mo tail b8 cap out x flags) :
    opWord c 4 4 / 2 ^ 8 % 2 = flags.two.toNat := by
  have hb : wordOf c.m0.dmem (c.q + 1#64 + 4#64) 1 = flags.two.toNat := h.1.2.2.2.2.1.2
  unfold opWord
  rw [show (4 : Nat) = 1 + (1 + 2) from rfl, word_byte1,
    show c.q + BitVec.ofNat 64 4 + 1#64 = c.q + 1#64 + 4#64 by ring, hb, toNat_mod2]

/-- **The placed write's tag**: bit `16` of the op's `u32` at `4` (`1080(%rsp)` bit `0`). -/
theorem place_bit (h : KeccakAt c mo tail b8 cap out x flags) :
    opWord c 4 4 / 2 ^ 16 % 2 = flags.place.isSome.toNat := by
  have hb : wordOf c.m0.dmem (c.q + 1#64 + 5#64) 1 = flags.place.isSome.toNat :=
    h.1.2.2.2.2.2.1.2
  unfold opWord
  rw [show (4 : Nat) = 2 + (1 + 1) from rfl, word_byte2,
    show c.q + BitVec.ofNat 64 4 + 2#64 = c.q + 1#64 + 5#64 by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl, hb, toNat_mod2]

/-! ## The walks' tests -/

theorem and_pow_eq_zero (x k : Nat) : x &&& 2 ^ k = 0 ↔ x / 2 ^ k % 2 = 0 := by
  have hb : x.testBit k = decide (x / 2 ^ k % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  constructor
  · intro h
    have := congrArg (Nat.testBit · k) h
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at this
    rw [hb] at this
    have h2 := Nat.mod_lt (x / 2 ^ k) (by decide : 2 > 0)
    simp only [decide_eq_false_iff_not] at this
    omega
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : k = i
    · subst hi; rw [hb]; simp [h]
    · simp [hi]

theorem bit8_32 (w : Nat) : (w % 2 ^ 32 &&& 256 % 2 ^ 32) % 2 ^ 32 = 0 ↔ w / 256 % 2 = 0 := by
  rw [show (256 : Nat) % 2 ^ 32 = 2 ^ 8 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)), and_pow_eq_zero]
  have h := Nat.testBit_mod_two_pow w 32 8
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at h
  simp only [show (8 : Nat) < 32 from by decide, decide_true, Bool.true_and,
    decide_eq_decide] at h
  have h1 := Nat.mod_lt (w % 2 ^ 32 / 2 ^ 8) (by decide : 2 > 0)
  have h2 := Nat.mod_lt (w / 2 ^ 8) (by decide : 2 > 0)
  show w % 2 ^ 32 / 2 ^ 8 % 2 = 0 ↔ w / 2 ^ 8 % 2 = 0
  omega

variable [Kraken.Labels] {env : Env}

/-- **A test of bit `0`** of a value `e` (`testb $1`). -/
theorem bit0_eval {e : Sym} {w : Nat} (h : e.eval env = BitVec.ofNat 64 w) :
    (SBool.cmp .eq .W8 (.bin .and .W8 e (.lit 1)) (.lit 0)).eval env = decide (w % 2 = 0) := by
  simp only [SBool.eval, Sym.eval, h, CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  rw [← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.zero_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 64)]
  rw [show (1 : Nat) % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 8)]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt w (by decide)) (by decide : 2 ≤ 2 ^ 8))]

/-- **A test of bit `8`** of a value `e` (`testl $256`). -/
theorem bit8_eval {e : Sym} {w : Nat} (h : e.eval env = BitVec.ofNat 64 w) :
    (SBool.cmp .eq .W32 (.bin .and .W32 e (.lit 256)) (.lit 0)).eval env
      = decide (w / 256 % 2 = 0) := by
  simp only [SBool.eval, Sym.eval, h, CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  rw [← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.zero_mod]
  exact bit8_32 w

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak
