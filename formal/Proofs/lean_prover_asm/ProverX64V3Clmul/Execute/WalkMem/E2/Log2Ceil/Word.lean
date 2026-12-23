module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil.States
public import ProverX64V3Clmul.Execute.WalkMem.E2.Model
public import ProverX64V3Clmul.Hints.Find.Facts

/-!
# `walk::<Mem>`'s `Log2Ceil` handler (x86-64): the word and `cl`

The model's word of the `nbits` cells' bits (`bitsWord`, `ceilLog`'s), one bit at a time
(`bitsWord_succ`), below `2^j` after `j` bits; the code's `u128` in two words, `1 << j`'s two words
(`bit_eval`, `j < 128`), the `u128` `or` word by word; `cl = 128 - clz(word - 1)` (`clS_eval`, the
`clz` of the high word or `64` plus the low word's, `Hints.FindProof.clz_log2`), and
`max(cl, floor)` with `cl = 0` below `2` (`muS_eval`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Model.Execute (Mem)
open ProverX64V3Clmul.Hints.FindProof (clz_log2)

@[expose] public section

/-! ## The model's word -/

/-- **The word of the `n` cells' bits from `b`**: bit `j` set when cell `b + j`'s word is not `0`
(`ceilLog`'s). -/
def bitsWord {T : Type} (m : Mem T) (b n : Nat) : Nat :=
  (List.range n).foldl (fun w j ↦ if m.word (b + j) = 0 then w else w ||| 1 <<< j) 0

theorem ceilLog_eq {T : Type} [ProverAsm.Model.Execute.GPowTable T] (m : Mem T) (b n : Nat) :
    E2.ceilLog m b n = if bitsWord m b n ≤ 1 then 0 else Nat.log2 (bitsWord m b n - 1) + 1 := rfl

theorem bitsWord_succ {T : Type} (m : Mem T) (b j : Nat) :
    bitsWord m b (j + 1) =
      if m.word (b + j) = 0 then bitsWord m b j else bitsWord m b j ||| 2 ^ j := by
  simp only [bitsWord, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.one_shiftLeft]

theorem bitsWord_lt {T : Type} (m : Mem T) (b : Nat) : ∀ j, bitsWord m b j < 2 ^ j
  | 0 => by simp [bitsWord]
  | j + 1 => by
    rw [bitsWord_succ]
    have ih := bitsWord_lt m b j
    split
    · exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    · exact Nat.or_lt_two_pow (Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.pow_lt_pow_right (by decide) (by omega))

/-! ## The flags of `word - 1` and of `word < 2` -/

theorem sbbC_true_zero (x : BitVec 64) :
    CmpOp.apply (.sbbC true) .W64 x (BitVec.ofNat 64 0) = decide (x.toNat = 0) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.unsigned]
  by_cases hx : x.toNat = 0
  · have : x = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hx)
    subst this; decide
  · have hl := x.isLt
    simp
    have e : ((18446744073709551615 + (x.toNat : Int)) % 18446744073709551616) = x.toNat - 1 := by
      omega
    rw [e, decide_eq_false hx]
    simp

theorem sbbC_false_zero (x : BitVec 64) :
    CmpOp.apply (.sbbC false) .W64 x (BitVec.ofNat 64 0) = false := by
  simp [CmpOp.apply, low, Width.bits, BitVec.unsigned]

/-- `-1 + x` carries unless `x = 0`. -/
theorem addC_m1 (x : BitVec 64) :
    CmpOp.apply .addC .W64 (BitVec.ofNat 64 18446744073709551615) x = !decide (x.toNat = 0) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.unsigned, BitVec.setWidth_eq]
  by_cases hx : x.toNat = 0
  · have : x = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hx)
    subst this; decide
  · have hl := x.isLt
    simp
    have e : ((18446744073709551615 + (x.toNat : Int)) % 18446744073709551616) = x.toNat - 1 := by
      omega
    rw [e, decide_eq_false hx]
    simp
    omega

/-- `w - 1`'s two words, the high word less the low word's borrow. -/
theorem m1_words (w : Nat) (h1 : 1 ≤ w) (hw : w < 2 ^ 128) :
    (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 w)).toNat =
      (w - 1) % 2 ^ 64 ∧
    (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615)
        (BitVec.ofNat 64 (w / 2 ^ 64)))
      (if CmpOp.apply .addC .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 w) then
        BitVec.ofNat 64 1 else BitVec.ofNat 64 0)).toNat = (w - 1) / 2 ^ 64 := by
  rw [addC_m1]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  constructor
  · omega
  · by_cases h0 : w % 18446744073709551616 = 0 <;> simp [h0] <;> omega

/-- A `u128`'s `log2` from its high word. -/
theorem log2_hi (v : Nat) (hv : 2 ^ 64 ≤ v) : Nat.log2 v = 64 + Nat.log2 (v / 2 ^ 64) := by
  have hH : v / 2 ^ 64 ≠ 0 := by omega
  have a := Nat.log2_self_le hH
  have b := Nat.lt_log2_self (n := v / 2 ^ 64)
  rw [Nat.log2_eq_iff (by omega)]
  constructor
  · rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_left _ a) (Nat.mul_div_le v (2 ^ 64))
  · rw [show 64 + Nat.log2 (v / 2 ^ 64) + 1 = 64 + (Nat.log2 (v / 2 ^ 64) + 1) by omega, Nat.pow_add]
    exact Nat.lt_of_lt_of_le (Nat.lt_mul_div_succ v (by decide)) (Nat.mul_le_mul_left _ b)

/-- **`128 - clz(w - 1)`** of a `u128` `w ≥ 2` in two words: `log2 (w - 1) + 1`. -/
theorem cl_apply (w : Nat) (h2 : 2 ≤ w) (hw : w < 2 ^ 128) :
    BinOp.apply .sub .W32 (BitVec.ofNat 64 128)
      (if (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
          (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615)
            (BitVec.ofNat 64 (w / 2 ^ 64)))
            (if CmpOp.apply .addC .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 w) then
              BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
          (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615)
            (BitVec.ofNat 64 (w / 2 ^ 64)))
            (if CmpOp.apply .addC .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 w) then
              BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0)) then
        UnOp.apply .trunc .W32 (UnOp.apply .clz .W64
          (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615)
            (BitVec.ofNat 64 (w / 2 ^ 64)))
            (if CmpOp.apply .addC .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 w) then
              BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      else BinOp.apply .add .W32 (BitVec.ofNat 64 64) (UnOp.apply .clz .W64
        (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 w)))) =
      BitVec.ofNat 64 (Nat.log2 (w - 1) + 1) := by
  obtain ⟨hL, hH⟩ := m1_words w (by omega) hw
  generalize BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 w) = L
    at hL ⊢
  generalize BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615)
    (BitVec.ofNat 64 (w / 2 ^ 64))) (if CmpOp.apply .addC .W64 (BitVec.ofNat 64 18446744073709551615)
      (BitVec.ofNat 64 w) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = H at hH ⊢
  have hv : w - 1 < 2 ^ 128 := by omega
  by_cases hH0 : (w - 1) / 2 ^ 64 = 0
  · -- The high word of `w - 1` is `0`: `64 + clz` of the low word.
    have hHz : H = 0#64 := BitVec.eq_of_toNat_eq (by rw [hH, hH0]; rfl)
    subst hHz
    have hLn : L ≠ 0#64 := fun e ↦ by
      have := congrArg BitVec.toNat e; rw [hL] at this; simp at this; omega
    have hc := clz_log2 L hLn
    have hlog : Nat.log2 L.toNat ≤ 63 := by
      have := (Nat.log2_lt (n := L.toNat) (by omega) (k := 64)).mpr L.isLt; omega
    have hLv : L.toNat = w - 1 := by rw [hL]; omega
    rw [hLv] at hc hlog
    have hcond : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 0#64 0#64) (BitVec.ofNat 64 0)) =
        false := by decide
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits]
    apply BitVec.eq_of_toNat_eq
    simp [hc]
    omega
  · -- The high word's `clz`.
    have hHn : H ≠ 0#64 := fun e ↦ by
      have := congrArg BitVec.toNat e; rw [hH] at this; simp at this; omega
    have hc := clz_log2 H hHn
    have hlog : Nat.log2 H.toNat ≤ 63 := by
      have := (Nat.log2_lt (n := H.toNat) (by omega) (k := 64)).mpr H.isLt; omega
    have hlv := log2_hi (w - 1) (by omega)
    have hcond : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 H H) (BitVec.ofNat 64 0)) = true := by
      simp [CmpOp.apply, BinOp.apply, low, ext, Width.bits, hHn]
    simp only [hcond, ↓reduceIte]
    rw [hH] at hc hlog
    rw [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl] at hc hlog hlv
    simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits]
    apply BitVec.eq_of_toNat_eq
    simp [hc, hlv]
    omega

/-- **`1 << j`** of the `u128`, its two words, for `j < 128`. -/
theorem bits_apply : ∀ j : Fin 128,
    (if (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 j) (BitVec.ofNat 64 64))
        (BitVec.ofNat 64 0)) then BitVec.ofNat 64 0
      else BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 j)) =
        BitVec.ofNat 64 (2 ^ j.val % 2 ^ 64) ∧
    (if (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 j) (BitVec.ofNat 64 64))
        (BitVec.ofNat 64 0)) then BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 j)
      else TernOp.apply .shld .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) (BitVec.ofNat 64 j)) =
        BitVec.ofNat 64 (2 ^ j.val / 2 ^ 64) := by
  decide +kernel

/-- A 64-bit `or` of two words. -/
theorem or_apply {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BinOp.apply .or .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_or,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact (Nat.mod_eq_of_lt (Nat.or_lt_two_pow ha hb)).symm

section
variable [Kraken.Labels] {env : Env}

/-- **`1 << j`'s words** (RCX `j < 128`). -/
theorem bit_eval {j : Nat} (h : env.regs .rcx = BitVec.ofNat 64 j) (hj : j < 128) :
    bitLo.eval env = BitVec.ofNat 64 (2 ^ j % 2 ^ 64) ∧
      bitHi.eval env = BitVec.ofNat 64 (2 ^ j / 2 ^ 64) := by
  have := bits_apply ⟨j, hj⟩
  simp only [bitLo, bitHi, hiC, Sym.eval, SBool.eval, h]
  exact this

/-- **The word is below `2`** (RDX, RAX its words). -/
theorem smallC_eval {w : Nat} (hd : env.regs .rdx = BitVec.ofNat 64 (w % 2 ^ 64))
    (ha : env.regs .rax = BitVec.ofNat 64 (w / 2 ^ 64)) (hw : w < 2 ^ 128) :
    smallC.eval env = decide (w < 2) := by
  simp only [smallC, SBool.eval, Sym.eval, hd, ha]
  have hult : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (w % 2 ^ 64)) (BitVec.ofNat 64 2) =
      decide (w % 2 ^ 64 < 2) := by
    simp [CmpOp.apply, low, Width.bits, BitVec.ult]
  rw [hult]
  by_cases h1 : w % 2 ^ 64 < 2
  · simp only [h1, decide_true, ↓reduceIte, sbbC_true_zero, BitVec.toNat_ofNat]
    by_cases h2 : w < 2
    · simp [h2]; omega
    · simp [h2]; omega
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, sbbC_false_zero]
    simp; omega

/-- **`cl`** of a word `w ≥ 2` (RDX, RAX its words). -/
theorem clS_eval {w : Nat} (hd : env.regs .rdx = BitVec.ofNat 64 (w % 2 ^ 64))
    (ha : env.regs .rax = BitVec.ofNat 64 (w / 2 ^ 64)) (h2 : 2 ≤ w) (hw : w < 2 ^ 128) :
    clS.eval env = BitVec.ofNat 64 (Nat.log2 (w - 1) + 1) := by
  have hd' : env.regs .rdx = BitVec.ofNat 64 w := by
    rw [hd]; apply BitVec.eq_of_toNat_eq; simp
  simp only [clS, clzS, hiM1, loM1, Sym.eval, SBool.eval, hd', ha]
  exact cl_apply w h2 hw

/-- **`max(cl, floor)`** (EBX at `1150`), the word `w`'s words in RDX and RAX, `floor` the hint's
`12`. -/
theorem muS_eval {w fl : Nat} (hd : env.regs .rdx = BitVec.ofNat 64 (w % 2 ^ 64))
    (ha : env.regs .rax = BitVec.ofNat 64 (w / 2 ^ 64)) (hw : w < 2 ^ 128)
    (hf : env.load 5 12 4 = BitVec.ofNat 64 fl) (hfl : fl < 2 ^ 32) :
    muS.eval env = BitVec.ofNat 64 (max (if w ≤ 1 then 0 else Nat.log2 (w - 1) + 1) fl) := by
  have hs := smallC_eval hd ha hw
  show (if smallC.eval env then env.load 5 12 4 else _) = _
  rw [hs]
  by_cases h2 : w < 2
  · simp [h2, hf, show w ≤ 1 by omega]
  · have hc := clS_eval hd ha (by omega) hw
    have hlog : Nat.log2 (w - 1) < 128 := (Nat.log2_lt (by omega)).mpr (by omega)
    simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, show ¬ w ≤ 1 by omega]
    show UnOp.apply .trunc .W32 (if flGtC.eval env then env.load 5 12 4 else clS.eval env) = _
    have hg : flGtC.eval env = decide (Nat.log2 (w - 1) + 1 < fl) := by
      simp only [flGtC, flS, SBool.eval, Sym.eval, hf, hc]
      simp [CmpOp.apply, low, Width.bits, BitVec.ult]
      rw [Nat.mod_eq_of_lt (show fl < 4294967296 from hfl),
        Nat.mod_eq_of_lt (by omega : (w - 1).log2 + 1 < 4294967296)]
      by_cases hlt : (w - 1).log2 + 1 < fl
      · have hne : BitVec.ofNat 32 fl ≠ BitVec.ofNat 32 ((w - 1).log2 + 1) := fun e ↦ by
          have := congrArg BitVec.toNat e
          simp only [BitVec.toNat_ofNat] at this
          omega
        simp [hlt, hne]; omega
      · simp only [hlt, decide_false]
        by_cases he : fl = (w - 1).log2 + 1
        · simp [he]
        · simp; omega
    rw [hg, hf, hc]
    by_cases hlt : Nat.log2 (w - 1) + 1 < fl
    · simp [hlt, UnOp.apply, low, ext, Width.bits]
      apply BitVec.eq_of_toNat_eq
      simp; omega
    · simp [hlt, UnOp.apply, low, ext, Width.bits]
      apply BitVec.eq_of_toNat_eq
      simp; omega

end

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil
