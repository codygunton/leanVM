module

public import Elf.X64.Sym.Lemmas
public import ProverX64V3Clmul.Shim.ProgramNew.Valid.Model
import ProverAsm.Heavy
public meta import Mathlib.Algebra.Group.Nat.Defs
public meta import Elf.X64.Sym.Lemmas
public meta import Elf.X64.Sym.Types
public meta import ProverX64V3Clmul.Shim.ProgramNew.Valid.Model

/-!
# `Program::new`'s check: the tests the machine code makes, on words

Each test is the value of a walk's branch condition, the word it tests the argument: `v0Fail`
(`valid0`'s test of `n`), `notPow2` and `ctzBig` (the head's test of the opcode word), `kecPop`,
`kecBig`, `kec10`, `kec5` (`.LBB188_121`'s tests of a `KECCAK` flag word). A walk's condition is
the test by definition (`Sym.eval` of the condition unfolds to it). Against the model:
`v0Fail_eq`, `notPow2_eq`, `ctzBig_pow`, `kec_ok`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Valid

open NativeRustcX64 NativeRustcX64.Sym

-- one declaration at a time: the tables' memory does not add up
set_option Elab.async false

@[expose] public section

/-- `valid0`'s test failing: `n` not a power of two, or above `2^30` (the test's `setb`s and
`testb`). -/
def v0Fail (n : BitVec 64) : Bool :=
    (CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 (BinOp.apply .add .W64 n
      (BitVec.ofNat 64 18446744073709551615)) (if ((!(CmpOp.apply .ult .W64
      (BinOp.apply .xor .W64 n (BinOp.apply .add .W64 n (BitVec.ofNat 64 18446744073709551615)))
      (BinOp.apply .add .W64 n (BitVec.ofNat 64 18446744073709551615)))) &&
      (!(CmpOp.apply .eq .W64 (BinOp.apply .xor .W64 n (BinOp.apply .add .W64 n (BitVec.ofNat 64
      18446744073709551615))) (BinOp.apply .add .W64 n (BitVec.ofNat 64 18446744073709551615)))))
      then (BitVec.ofNat 64 1) else (BitVec.ofNat 64 0))) (BinOp.apply .merge .W8
      (BinOp.apply .xor .W64 n (BinOp.apply .add .W64 n (BitVec.ofNat 64 18446744073709551615)))
      (if (CmpOp.apply .ult .W64 n (BitVec.ofNat 64 1073741825)) then (BitVec.ofNat 64 1) else
      (BitVec.ofNat 64 0)))) (BitVec.ofNat 64 0))

/-- The head's test of the opcode word `v` failing: `v ^^^ (v - 1) ≤ v - 1`. -/
def notPow2 (v : BitVec 64) : Bool :=
    ((CmpOp.apply .ult .W64 (BinOp.apply .xor .W64 v (BinOp.apply .add .W64 v (BitVec.ofNat 64
      18446744073709551615))) (BinOp.apply .add .W64 v (BitVec.ofNat 64 18446744073709551615)))
      || (CmpOp.apply .eq .W64 (BinOp.apply .xor .W64 v (BinOp.apply .add .W64 v (BitVec.ofNat 64
      18446744073709551615))) (BinOp.apply .add .W64 v (BitVec.ofNat 64 18446744073709551615))))

/-- The opcode's index above `5`: `ctz v > 5`. -/
def ctzBig (v : BitVec 64) : Bool :=
    ((!(CmpOp.apply .ult .W64 (UnOp.apply .ctz .W64 v) (BitVec.ofNat 64 5))) &&
      (!(CmpOp.apply .eq .W64 (UnOp.apply .ctz .W64 v) (BitVec.ofNat 64 5))))

/-- A `KECCAK` flag word's write modes, one: the population count of bits `5` to `12` plus bits
`3` and `4`, as the machine code counts it. -/
def kecPop (v : BitVec 64) : Bool :=
    (CmpOp.apply .eq .W32 (BinOp.apply .add .W32 (BinOp.apply .add .W32 (BinOp.apply .shr .W64
      (BinOp.apply .mul .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64
      (BinOp.apply .and .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 v (BitVec.ofNat 64 5))
      (BinOp.apply .and .W64 (BinOp.apply .shr .W64 v (BitVec.ofNat 64 6)) (BitVec.ofNat 64
      96076792050570581))) (BitVec.ofNat 64 3689348814741910323)) (BinOp.apply .and .W64
      (BinOp.apply .shr .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 v (BitVec.ofNat 64 5))
      (BinOp.apply .and .W64 (BinOp.apply .shr .W64 v (BitVec.ofNat 64 6)) (BitVec.ofNat 64
      96076792050570581))) (BitVec.ofNat 64 2)) (BitVec.ofNat 64 3689348814741910323)))
      (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BinOp.apply .and .W64 (BinOp.apply .sub .W64
      (BinOp.apply .shr .W64 v (BitVec.ofNat 64 5)) (BinOp.apply .and .W64 (BinOp.apply .shr .W64
      v (BitVec.ofNat 64 6)) (BitVec.ofNat 64 96076792050570581))) (BitVec.ofNat 64
      3689348814741910323)) (BinOp.apply .and .W64 (BinOp.apply .shr .W64 (BinOp.apply .sub .W64
      (BinOp.apply .shr .W64 v (BitVec.ofNat 64 5)) (BinOp.apply .and .W64 (BinOp.apply .shr .W64
      v (BitVec.ofNat 64 6)) (BitVec.ofNat 64 96076792050570581))) (BitVec.ofNat 64 2))
      (BitVec.ofNat 64 3689348814741910323))) (BitVec.ofNat 64 4))) (BitVec.ofNat 64
      1085102592571150095)) (BitVec.ofNat 64 72340172838076673)) (BitVec.ofNat 64 56))
      (BinOp.apply .and .W32 (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 v) (BitVec.ofNat 64
      3)) (BitVec.ofNat 64 1))) (if (CmpOp.apply .bit .W32 v (BitVec.ofNat 64 4)) then
      (BitVec.ofNat 64 1) else (BitVec.ofNat 64 0))) (BitVec.ofNat 64 1))

/-- A `KECCAK` flag word above `8191`. -/
def kecBig (v : BitVec 64) : Bool :=
    ((!(CmpOp.apply .ult .W64 v (BitVec.ofNat 64 8191))) && (!(CmpOp.apply .eq .W64 v
      (BitVec.ofNat 64 8191))))

/-- A `KECCAK` flag word's odd output without the state: bits `1` and not `3`. -/
def kec10 (v : BitVec 64) : Bool :=
    (CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 v) (BitVec.ofNat 64 10))
      (BitVec.ofNat 64 2))

/-- A `KECCAK` flag word's values on an odd read: bits `0` and `2`. -/
def kec5 (v : BitVec 64) : Bool :=

    (CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply .not .W32 (UnOp.apply .trunc .W32 v))
      (BitVec.ofNat 64 5)) (BitVec.ofNat 64 0))

/-! ## The tests against the model -/

/-- The low byte of a merged byte. -/
theorem setWidth_replaceLow (v : BitVec 64) (y : BitVec 8) :
    BitVec.setWidth 8 (v.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 8) (y := y) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [hi, show i < 64 by omega]
  exact h

/-- `2^64 - 1` is `-1`. -/
theorem allOnes_eq : (BitVec.ofNat 64 18446744073709551615) = -1#64 := rfl

/-- A word less one, `1` or more. -/
theorem toNat_add_allOnes {v : BitVec 64} (h : v ≠ 0#64) :
    (BinOp.apply .add .W64 v (BitVec.ofNat 64 18446744073709551615)).toNat = v.toNat - 1 := by
  have h1 : 1 ≤ v.toNat := by
    rcases Nat.eq_zero_or_pos v.toNat with h0 | h0
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) h
    · exact h0
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [allOnes_eq, ← BitVec.sub_eq_add_neg,
    BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using h1)]
  rfl

/-- **The head's test**: the word is not a power of two. -/
theorem notPow2_eq (v : BitVec 64) : notPow2 v = !decide v.toNat.isPowerOfTwo := by
  by_cases h0 : v = 0#64
  · subst h0
    decide
  · have hv : 0 < v.toNat := by
      rcases Nat.eq_zero_or_pos v.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h0
      · exact h
    have hm := toNat_add_allOnes h0
    have hx : (BinOp.apply .xor .W64 v (BinOp.apply .add .W64 v
        (BitVec.ofNat 64 18446744073709551615))).toNat = v.toNat ^^^ (v.toNat - 1) := by
      rw [← hm]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_xor]
    have key := pow2_test hv
    unfold notPow2
    simp only [CmpOp.apply, low_W64, BitVec.ult]
    generalize hx' : BinOp.apply .xor .W64 v _ = x at hx
    generalize hm' : BinOp.apply .add .W64 v _ = m at hm hx'
    have hxm : (x == m) = decide (x.toNat = m.toNat) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_eq]
    rw [hxm, hx, hm]
    by_cases hp : v.toNat.isPowerOfTwo
    · have := key.mpr hp
      simp only [hp, decide_true, Bool.not_true, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    · have := mt key.mp hp
      simp only [hp, decide_false, Bool.not_false, Bool.or_eq_true, decide_eq_true_eq]
      omega

/-- The opcode's index from a power of two: `ctz (2^k) = k`. -/
theorem ctzBig_table :
    (List.range 64).all (fun k ↦ ctzBig (BitVec.ofNat 64 (2 ^ k)) == decide (5 < k)) = true := by
  decide +kernel

/-- `ctz (2^k) = k`. -/
theorem ctz_table :
    (List.range 64).all (fun k ↦ UnOp.apply .ctz .W64 (BitVec.ofNat 64 (2 ^ k)) == BitVec.ofNat 64 k)
      = true := by
  heavy_decide

/-- **The opcode's index**, the word `2^k`. -/
theorem ctz_pow {v : BitVec 64} {k : Nat} (h : v.toNat = 2 ^ k) :
    UnOp.apply .ctz .W64 v = BitVec.ofNat 64 k := by
  have hk : k < 64 := by
    have := v.isLt
    rw [h] at this
    exact (Nat.pow_lt_pow_iff_right (by decide)).mp this
  have := List.all_eq_true.mp ctz_table k (List.mem_range.mpr hk)
  rw [show BitVec.ofNat 64 (2 ^ k) = v from by rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]] at this
  exact beq_iff_eq.mp this

/-- **The opcode's index above `5`**, the word `2^k`. -/
theorem ctzBig_pow {v : BitVec 64} {k : Nat} (h : v.toNat = 2 ^ k) : ctzBig v = decide (5 < k) := by
  have hk : k < 64 := by
    have := v.isLt
    rw [h] at this
    exact (Nat.pow_lt_pow_iff_right (by decide)).mp this
  have := List.all_eq_true.mp ctzBig_table k (List.mem_range.mpr hk)
  rw [show BitVec.ofNat 64 (2 ^ k) = v from by rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]] at this
  exact beq_iff_eq.mp this

/-- A merged pair of flags. -/
theorem merge_flags (x y : BitVec 64) (b1 b2 : Bool) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8
      (BinOp.apply .merge .W8 x (if b1 then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 y (if b2 then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0) = !(b1 && b2) := by
  cases b1 <;> cases b2 <;>
    simp only [CmpOp.apply, BinOp.apply, low, ext, setWidth_replaceLow] <;> decide

/-- **`valid0`'s test**: `n` not a power of two at most `2^30`. -/
theorem v0Fail_eq (n : BitVec 64) :
    v0Fail n = !(decide n.toNat.isPowerOfTwo && decide (n.toNat ≤ 2 ^ 30)) := by
  unfold v0Fail
  rw [merge_flags]
  have hp := notPow2_eq n
  unfold notPow2 at hp
  have hb : CmpOp.apply .ult .W64 n (BitVec.ofNat 64 1073741825) = decide (n.toNat ≤ 2 ^ 30) := by
    simp only [CmpOp.apply, low_W64, BitVec.ult]
    have : (BitVec.ofNat 64 1073741825).toNat = 1073741825 := rfl
    rw [this]
    exact decide_eq_decide.mpr (by omega)
  rw [hb, ← Bool.not_or, hp, Bool.not_not]

/-- The `KECCAK` tests agree with the model at the flag word `w`. -/
def kecAgree (w : Nat) : Bool :=
  (kecPop (BitVec.ofNat 64 w) && !kecBig (BitVec.ofNat 64 w) && !kec10 (BitVec.ofNat 64 w) &&
    !kec5 (BitVec.ofNat 64 w)) == ProverAsm.Model.Shim.keccakFlagsAreValid w

/-! The flag words below `2^13` in blocks of 1024: the kernel keeps its cache for a whole declaration. -/

theorem kecAgree_0 : (List.range' 0 1024).all kecAgree = true := by decide +kernel
theorem kecAgree_1 : (List.range' 1024 1024).all kecAgree = true := by decide +kernel
theorem kecAgree_2 : (List.range' 2048 1024).all kecAgree = true := by decide +kernel
theorem kecAgree_3 : (List.range' 3072 1024).all kecAgree = true := by decide +kernel
theorem kecAgree_4 : (List.range' 4096 1024).all kecAgree = true := by decide +kernel
theorem kecAgree_5 : (List.range' 5120 1024).all kecAgree = true := by decide +kernel
theorem kecAgree_6 : (List.range' 6144 1024).all kecAgree = true := by decide +kernel
theorem kecAgree_7 : (List.range' 7168 1024).all kecAgree = true := by decide +kernel

/-- The `KECCAK` tests on the flag words below `2^13`. -/
theorem kec_table {w : Nat} (h : w < 8192) : kecAgree w = true := by
  have hb : ∀ {s}, (List.range' s 1024).all kecAgree = true → s ≤ w → w < s + 1024 → kecAgree w = true :=
    fun ht h1 h2 => List.all_eq_true.mp ht w (List.mem_range'_1.mpr ⟨h1, h2⟩)
  rcases Nat.lt_or_ge w 4096 with h4 | h4
  · rcases Nat.lt_or_ge w 2048 with h2 | h2
    · rcases Nat.lt_or_ge w 1024 with h1 | h1
      · exact hb kecAgree_0 (Nat.zero_le _) h1
      · exact hb kecAgree_1 h1 h2
    · rcases Nat.lt_or_ge w 3072 with h1 | h1
      · exact hb kecAgree_2 h2 h1
      · exact hb kecAgree_3 h1 h4
  · rcases Nat.lt_or_ge w 6144 with h2 | h2
    · rcases Nat.lt_or_ge w 5120 with h1 | h1
      · exact hb kecAgree_4 h4 h1
      · exact hb kecAgree_5 h1 h2
    · rcases Nat.lt_or_ge w 7168 with h1 | h1
      · exact hb kecAgree_6 h2 h1
      · exact hb kecAgree_7 h1 h

/-- **The `KECCAK` tests** pass exactly on the valid flag words. -/
theorem kec_ok (v : BitVec 64) :
    (kecPop v && !kecBig v && !kec10 v && !kec5 v) =
      ProverAsm.Model.Shim.keccakFlagsAreValid v.toNat := by
  by_cases h : v.toNat < 8192
  · have := kec_table h
    unfold kecAgree at this
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    exact beq_iff_eq.mp this
  · have hb : kecBig v = true := by
      have h1 : (BitVec.ofNat 64 8191).toNat = 8191 := rfl
      simp only [kecBig, CmpOp.apply, low_W64, BitVec.ult, h1, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not]
      refine ⟨by omega, ?_⟩
      rw [beq_eq_false_iff_ne]
      intro he
      rw [he] at h
      exact h (by decide)
    have hk : ProverAsm.Model.Shim.keccakFlagsAreValid v.toNat = false := by
      have hs : v.toNat >>> 13 ≠ 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.ne_of_gt (Nat.div_pos (by omega) (by decide))
      simp [ProverAsm.Model.Shim.keccakFlagsAreValid, hs]
    rw [hb, hk]
    simp

end

end ProverX64V3Clmul.Shim.ProgramNew.Valid
