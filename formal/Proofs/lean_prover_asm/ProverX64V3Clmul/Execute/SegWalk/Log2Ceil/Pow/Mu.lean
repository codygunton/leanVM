module

public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Model
public import ProverX64V3Clmul.Pool.GPowers.Seed
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Leaves
import ProverX64V3Clmul.Hints.Find.Facts

/-!
# `walk::<Segment>`'s `Log2Ceil` handler (x86-64), from the word to the put: the values

The terms `Pow.Walks` names, evaluated:

- `muS_eval`: `μ = max(ceilLog w, floor)` from the word's halves (ghosts 53, 54) and `floor`
  (ghost 62): `cl = 128 - clz(w - 1)` is `log2 (w - 1) + 1` (`cl_apply`, through the core
  library's `clz` bounds, `Hints.FindProof.clz_log2`);
- `cellS_eval`, `cellC_eval`, `zeroC_eval`: the destination's cell, its test, `μ = 0`;
- `bitC_eval`, `half_eval`, `doneC_eval`, `resS_eval`, `sq_eval`: one turn of `F64::pow`'s loop
  (`Pool.GPowers.powAcc`), the exponent below `2^64` with a zero high word.

`sbbC_true_zero` to `cl_apply` are `WalkMem.E2.Log2Ceil.Word`'s arithmetic (the same code in
`walk::<Mem>`), stated here on the words so that the segment's walk does not import `walk::<Mem>`'s.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Hints.FindProof (clz_log2)
open ProverAsm.FieldE (mul64 square64)
open ProverX64V3Clmul.Pool.GPowers (powAcc)

public section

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

/-- A `u32`'s low four bytes. -/
theorem bytes4_ofNat {a : Nat} (ha : a < 2 ^ 32) :
    UnOp.apply (.bytes 0 4) .W64 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  show Sym.bytesOf _ 0 4 = _
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.bytesOf, BitVec.toNat_ofNat]
  omega

end

/-! ## The terms' values -/

public section

variable [Kraken.Labels] {env : Env}

/-- **The word is below `2`** (ghosts 53, 54 its words). -/
theorem smallC_eval {w : Nat} (h53 : env.vars 53 = BitVec.ofNat 64 (w % 2 ^ 64))
    (h54 : env.vars 54 = BitVec.ofNat 64 (w / 2 ^ 64)) (hw : w < 2 ^ 128) :
    smallC.eval env = decide (w < 2) := by
  simp only [smallC, SBool.eval, Sym.eval, h53, h54]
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

/-- **`cl`** of a word `w ≥ 2` (ghosts 53, 54 its words). -/
theorem clS_eval {w : Nat} (h53 : env.vars 53 = BitVec.ofNat 64 (w % 2 ^ 64))
    (h54 : env.vars 54 = BitVec.ofNat 64 (w / 2 ^ 64)) (h2 : 2 ≤ w) (hw : w < 2 ^ 128) :
    clS.eval env = BitVec.ofNat 64 (Nat.log2 (w - 1) + 1) := by
  have h53' : env.vars 53 = BitVec.ofNat 64 w := by
    rw [h53]; apply BitVec.eq_of_toNat_eq; simp
  simp only [clS, clzS, hiM1, loM1, Sym.eval, SBool.eval, h53', h54]
  exact cl_apply w h2 hw

/-- **`μ = max(ceilLog w, floor)`**, the word `w`'s halves in ghosts 53 and 54, `floor` in ghost
62. -/
theorem muS_eval {w fl : Nat} (h53 : env.vars 53 = BitVec.ofNat 64 (w % 2 ^ 64))
    (h54 : env.vars 54 = BitVec.ofNat 64 (w / 2 ^ 64)) (hw : w < 2 ^ 128)
    (h62 : env.vars 62 = BitVec.ofNat 64 fl) (hfl : fl < 2 ^ 32) :
    muS.eval env = BitVec.ofNat 64 (max (ceilLog w) fl) := by
  have hf : flS.eval env = BitVec.ofNat 64 fl := by
    show UnOp.apply (.bytes 0 4) .W64 (env.vars 62) = _
    rw [h62, bytes4_ofNat hfl]
  have hs := smallC_eval h53 h54 hw
  show (if smallC.eval env then flS.eval env else _) = _
  rw [hs]
  by_cases h2 : w < 2
  · simp [h2, hf, ceilLog, show w ≤ 1 by omega]
  · have hc := clS_eval h53 h54 (by omega) hw
    have hlog : Nat.log2 (w - 1) < 128 := (Nat.log2_lt (by omega)).mpr (by omega)
    simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, ceilLog, show ¬ w ≤ 1 by omega]
    show UnOp.apply .trunc .W32 (if flGtC.eval env then flS.eval env else clS.eval env) = _
    have hg : flGtC.eval env = decide (Nat.log2 (w - 1) + 1 < fl) := by
      simp only [flGtC, SBool.eval, hf, hc]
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

omit [Kraken.Labels] in
/-- `μ` is at most `max 128 floor`. -/
theorem ceilLog_le (w : Nat) (hw : w < 2 ^ 128) : ceilLog w ≤ 128 := by
  unfold ceilLog
  split
  · omega
  · have := (Nat.log2_lt (n := w - 1) (by omega) (k := 128)).mpr (by omega); omega

/-- **The destination's cell** `fp + dst`, both `u32`s. -/
theorem cellS_eval {fp dst : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 fp)
    (h60 : env.vars 60 = BitVec.ofNat 64 dst) (hdst : dst < 2 ^ 32) :
    cellS.eval env = BitVec.ofNat 64 (fp + dst) := by
  simp only [cellS, Sym.eval, h55, h60, bytes4_ofNat hdst, BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]

/-- **The cell's test**: below `MAX_CELLS`. -/
theorem cellC_eval {fp dst : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 fp) (hfp : fp < 2 ^ 32)
    (h60 : env.vars 60 = BitVec.ofNat 64 dst) (hdst : dst < 2 ^ 32) :
    cellC.eval env = decide (fp + dst < 268435456) := by
  simp only [cellC, SBool.eval, cellS_eval h55 h60 hdst, Sym.eval]
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_iff]
  rw [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show fp + dst < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 268435456 < 2 ^ 64 by decide)]

/-- **`μ = 0`** (ghost 75, a `u32`). -/
theorem zeroC_eval {mu : Nat} (h75 : env.vars 75 = BitVec.ofNat 64 mu) (hmu : mu < 2 ^ 32) :
    zeroC.eval env = decide (mu = 0) := by
  simp only [zeroC, SBool.eval, Sym.eval, h75, BinOp.apply, CmpOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.and_self]
  omega

/-- **The exponent's low bit is clear** (ghost 24). -/
theorem bitC_eval {e : Nat} (h24 : env.vars 24 = BitVec.ofNat 64 e) :
    bitC.eval env = decide (e % 2 = 0) := by
  simp only [bitC, SBool.eval, Sym.eval, h24]
  exact Pool.GPowers.bit0_apply e

/-- **The halving** of an exponent `e < 2 ^ 64` (ghost 24, its high word, ghost 25, zero). -/
theorem half_eval {e : Nat} (h24 : env.vars 24 = BitVec.ofNat 64 e) (hlt : e < 2 ^ 64)
    (h25 : env.vars 25 = 0#64) :
    loS.eval env = BitVec.ofNat 64 (e / 2) ∧ hiS.eval env = 0#64 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 1) = 1 := rfl
  refine ⟨?_, ?_⟩
  · simp only [loS, Sym.eval, h24, h25]
    rw [Pool.GPowers.shrd_zero, Pool.GPowers.half_apply e hlt]
  · simp only [hiS, Sym.eval, BinOp.apply, h25, hs, low_W64, ext_W64]
    rfl

/-- **The end test** after halving an exponent `e < 2 ^ 64` (high word zero). -/
theorem doneC_eval {e : Nat} (h24 : env.vars 24 = BitVec.ofNat 64 e) (hlt : e < 2 ^ 64)
    (h25 : env.vars 25 = 0#64) : doneC.eval env = decide (e / 2 = 0) := by
  obtain ⟨hl, hh⟩ := half_eval h24 hlt h25
  simp only [doneC, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hl, hh, low_W64, ext_W64,
    BitVec.or_zero]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **The result after a turn**: times the base (ghost 26) at a set bit. -/
theorem resS_eval (set : Bool) :
    (resS set).eval env = if set then mul64 (env.vars 28) (env.vars 26) else env.vars 28 := by
  cases set
  · rfl
  · show (ProverX64V3Clmul.Field.Inv.mulT _ _).eval env = _
    rw [ProverX64V3Clmul.Field.Inv.eval_mulT]
    rfl

/-- **The base squared.** -/
theorem sq_eval : (ProverX64V3Clmul.Field.Inv.sqT (.var 26)).eval env = square64 (env.vars 26) := by
  rw [ProverX64V3Clmul.Field.Inv.eval_sqT, ProverX64V3Clmul.Field.Inv.sqP_eq]
  rfl

end

/-! ## The power -/

public section

/-- **`g^μ`'s word** is `F64::pow`'s loop from `1` and `2`. -/
theorem kOf_pow_g (e : Nat) : ProverAsm.FieldE.kOf (powAcc 1#64 2#64 e) = LeanVM.Parameters.g ^ e := by
  rw [Pool.GPowers.kOf_powAcc]
  show (1 : LeanVM.Parameters.K) * _ = _
  rw [one_mul]
  rfl

/-- **One turn**: at a set low bit the result times the base, the base squared, the exponent
halved. -/
theorem powAcc_turn (r b : BitVec 64) {e : Nat} (he : e ≠ 0) :
    powAcc r b e = powAcc (if e % 2 = 1 then mul64 r b else r) (square64 b) (e / 2) :=
  Pool.GPowers.powAcc_pos r b he

end

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow
