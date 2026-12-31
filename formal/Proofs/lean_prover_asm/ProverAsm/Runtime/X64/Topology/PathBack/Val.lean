module

public import ProverAsm.Runtime.X64.Topology.Value
public import Elf.X64.Sym.ReplaceLow

/-!
# Values of the conditions in the path functions' walks

`eq_val` to `be_val`: a comparison of width `w` as a comparison of its operands' numbers. `low_merge`, `low_and`,
`low_or`: the low byte of a byte operation, whatever the register held above it. `rootBit`: the byte that
`std::path::Components` computes for "the path has a root and its front is not consumed".
-/

namespace ProverAsm.Runtime.Topo.PathBack

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

public section

/-! ## Numbers -/

theorem ofNat_ones {N : Nat} (hN : N + 1 = 2 ^ 64) : BitVec.ofNat 64 N = -1#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_neg, BitVec.toNat_ofNat]
  omega

/-- The word a number names. -/
theorem eq_ofNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem add_neg_zero (x y : BitVec 64) : x + -y = 0#64 ↔ x = y := by
  constructor <;> intro h <;> bv_omega

theorem neg_add_back (x y : BitVec 64) : ((-y + x) - 1#64 + 1#64) + y = x := by bv_omega

theorem sub_toNat {x y : BitVec 64} (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat := by
  rw [BitVec.toNat_sub]
  have := x.isLt
  omega

/-- One less, as the code adds `-1`. -/
theorem dec_toNat {x : BitVec 64} {e : Nat} (h : x.toNat = e + 1) : (x + -1#64).toNat = e := by
  have := x.isLt
  bv_omega

/-- The byte before an address, as the code adds `-1`. -/
theorem before (p : BitVec 64) {x : BitVec 64} {e : Nat} (h : x.toNat = e + 1) :
    p + x + -1#64 = p + BitVec.ofNat 64 e := by
  rw [BitVec.add_assoc, eq_ofNat (dec_toNat h)]

section
variable [Kraken.Labels] {env : Env} {a b : Sym} {w : Width} {x y c : Nat}

theorem lit_toNat (h : c < 2 ^ 64) : ((Sym.lit c).eval env).toNat = c := by
  show (BitVec.ofNat 64 c).toNat = c
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

omit [Kraken.Labels] in
private theorem beq_toNat {n : Nat} {x y : BitVec n} : (x == y) = decide (x.toNat = y.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_inj]

/-! ## Comparisons -/

theorem eq_val (ha : (a.eval env).toNat % 2 ^ w.bits = x) (hb : (b.eval env).toNat % 2 ^ w.bits = y) :
    (SBool.cmp .eq w a b).eval env = decide (x = y) := by
  simp only [SBool.eval, CmpOp.apply]
  rw [beq_toNat, toNat_low, toNat_low, ha, hb]

theorem ult_val (ha : (a.eval env).toNat % 2 ^ w.bits = x) (hb : (b.eval env).toNat % 2 ^ w.bits = y) :
    (SBool.cmp .ult w a b).eval env = decide (x < y) := by
  simp only [SBool.eval, CmpOp.apply]
  rw [BitVec.ult, toNat_low, toNat_low, ha, hb]

theorem ne_val (ha : (a.eval env).toNat % 2 ^ w.bits = x) (hb : (b.eval env).toNat % 2 ^ w.bits = y) :
    (SBool.not (.cmp .eq w a b)).eval env = decide (x ≠ y) := by
  show (!(SBool.cmp .eq w a b).eval env) = _
  rw [eq_val ha hb, ← decide_not]

/-- `ja`. -/
theorem above_val (ha : (a.eval env).toNat % 2 ^ w.bits = x) (hb : (b.eval env).toNat % 2 ^ w.bits = y) :
    (SBool.and (.not (.cmp .ult w a b)) (.not (.cmp .eq w a b))).eval env = decide (y < x) := by
  show (!(SBool.cmp .ult w a b).eval env && !(SBool.cmp .eq w a b).eval env) = _
  rw [ult_val ha hb, eq_val ha hb, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- `jbe`. -/
theorem be_val (ha : (a.eval env).toNat % 2 ^ w.bits = x) (hb : (b.eval env).toNat % 2 ^ w.bits = y) :
    (SBool.or (.cmp .ult w a b) (.cmp .eq w a b)).eval env = decide (x ≤ y) := by
  show ((SBool.cmp .ult w a b).eval env || (SBool.cmp .eq w a b).eval env) = _
  rw [ult_val ha hb, eq_val ha hb, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- A 64-bit operand is its number. -/
theorem w64 (h : (a.eval env).toNat = x) : (a.eval env).toNat % 2 ^ Width.W64.bits = x := by
  rw [← h]
  exact Nat.mod_eq_of_lt (a.eval env).isLt

/-- An operand below `256` compared as a byte. -/
theorem w8 (h : (a.eval env).toNat = x) (hx : x < 256) : (a.eval env).toNat % 2 ^ Width.W8.bits = x := by
  rw [h]
  exact Nat.mod_eq_of_lt hx

/-- `test %r, %r`. -/
theorem and_self_toNat (h : (a.eval env).toNat = x) : ((Sym.bin .and .W64 a a).eval env).toNat = x := by
  rw [and64, h]

theorem sub_val (ha : (a.eval env).toNat = x) (hb : (b.eval env).toNat = y) (h : y ≤ x) :
    ((Sym.bin .sub .W64 a b).eval env).toNat = x - y := by
  rw [sub64, sub_toNat (by omega), ha, hb]

theorem add_val (ha : (a.eval env).toNat = x) (hb : (b.eval env).toNat = y) (h : x + y < 2 ^ 64) :
    ((Sym.bin .add .W64 a b).eval env).toNat = x + y := by
  rw [add64, BitVec.toNat_add, ha, hb, Nat.mod_eq_of_lt h]

end

/-! ## Bytes -/

theorem low_merge (v y : BitVec 64) : low .W8 (BinOp.apply .merge .W8 v y) = low .W8 y :=
  setWidth_replaceLow v (low .W8 y)

theorem low_and (x y : BitVec 64) : low .W8 (BinOp.apply .and .W8 x y) = low .W8 x &&& low .W8 y := low_ext .W8 _

theorem low_or (x y : BitVec 64) : low .W8 (BinOp.apply .or .W8 x y) = low .W8 x ||| low .W8 y := low_ext .W8 _

/-- A byte merged into a register, stored. -/
theorem trunc_merge (v y : BitVec 64) : UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 v y) = ext .W8 (low .W8 y) := by
  show ext .W8 (low .W8 (BinOp.apply .merge .W8 v y)) = _
  rw [low_merge]

/-- **The root byte**: `t` (the front is not past the root) and `s` (the path has a root), `0` or `1`. -/
theorem rootBit (v : BitVec 64) {t s : Nat} (ht : t ≤ 1) (hs : s ≤ 1) :
    (UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 (BinOp.apply .merge .W8 v (BitVec.ofNat 64 t))
      (BinOp.apply .and .W8 (BinOp.apply .merge .W8 v (BitVec.ofNat 64 t)) (BitVec.ofNat 64 s)))).toNat = t * s := by
  show (ext .W32 ((low .W8 (BinOp.apply .merge .W8 (BinOp.apply .merge .W8 v (BitVec.ofNat 64 t))
      (BinOp.apply .and .W8 (BinOp.apply .merge .W8 v (BitVec.ofNat 64 t)) (BitVec.ofNat 64 s)))).zeroExtend
        Width.W32.bits)).toNat = t * s
  rw [low_merge, low_and, low_merge]
  have h1 : t = 0 ∨ t = 1 := by omega
  have h2 : s = 0 ∨ s = 1 := by omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rfl

/-- `test $1` of a byte that is `0` or `1`. -/
theorem and_one [Kraken.Labels] {env : Env} {a : Sym} {x : Nat} (h : (a.eval env).toNat = x) (hx : x ≤ 1) :
    ((Sym.bin .and .W8 a (.lit 1)).eval env).toNat % 2 ^ Width.W8.bits = x := by
  show (BinOp.apply .and .W8 (a.eval env) (BitVec.ofNat 64 1)).toNat % 2 ^ Width.W8.bits = x
  rw [eq_ofNat h]
  have h1 : x = 0 ∨ x = 1 := by omega
  rcases h1 with rfl | rfl <;> rfl

/-- A loaded byte zero-extended is itself. -/
theorem zext_val [Kraken.Labels] {env : Env} {a : Sym} {x : Nat} (h : (a.eval env).toNat = x) (hx : x < 256) :
    ((Sym.un (.zext .W8) .W32 a).eval env).toNat = x := by
  show (ext .W32 ((low .W8 (a.eval env)).zeroExtend Width.W32.bits)).toNat = x
  rw [toNat_ext, BitVec.zeroExtend, BitVec.toNat_setWidth, toNat_low, h]
  show x % 256 % 4294967296 = x
  omega

/-- A register's low byte, zero-extended. -/
theorem zext_mod [Kraken.Labels] {env : Env} {a : Sym} {x : Nat} (h : (a.eval env).toNat % 256 = x) :
    ((Sym.un (.zext .W8) .W32 a).eval env).toNat = x := by
  show (ext .W32 ((low .W8 (a.eval env)).zeroExtend Width.W32.bits)).toNat = x
  rw [toNat_ext, BitVec.zeroExtend, BitVec.toNat_setWidth, toNat_low]
  show (a.eval env).toNat % 256 % 4294967296 = x
  omega

/-- The low byte of a byte write. -/
theorem merge_mod [Kraken.Labels] {env : Env} {a b : Sym} {x : Nat} (h : (b.eval env).toNat % 256 = x) :
    ((Sym.bin .merge .W8 a b).eval env).toNat % 256 = x := by
  have h1 := congrArg BitVec.toNat (low_merge (a.eval env) (b.eval env))
  rw [toNat_low, toNat_low] at h1
  exact h1.trans h

/-- A sum of bytes. -/
theorem add8_mod [Kraken.Labels] {env : Env} {a b : Sym} {x y : Nat} (ha : (a.eval env).toNat % 256 = x)
    (hb : (b.eval env).toNat % 256 = y) : ((Sym.bin .add .W8 a b).eval env).toNat % 256 = (x + y) % 256 := by
  show (ext .W8 (low .W8 (a.eval env) + low .W8 (b.eval env))).toNat % 256 = _
  rw [toNat_ext, BitVec.toNat_add, toNat_low, toNat_low]
  show ((a.eval env).toNat % 256 + (b.eval env).toNat % 256) % 256 % 256 = _
  rw [ha, hb, Nat.mod_mod]

/-- A register's low byte, stored. -/
theorem trunc_val [Kraken.Labels] {env : Env} {a : Sym} {x : Nat} (h : (a.eval env).toNat % 256 = x) :
    ((Sym.un .trunc .W8 a).eval env).toNat = x := by
  show (ext .W8 (low .W8 (a.eval env))).toNat = x
  rw [toNat_ext, toNat_low]
  exact h

/-- The first byte of a word. -/
theorem byte0_val [Kraken.Labels] {env : Env} {a : Sym} {x : Nat} {w : Width} (h : (a.eval env).toNat % 256 = x) :
    ((Sym.un (.bytes 0 1) w a).eval env).toNat = x := by
  show (BitVec.ofNat 64 ((a.eval env).toNat / 1 % 256)).toNat = x
  rw [Nat.div_one, h, BitVec.toNat_ofNat]
  omega

/-- `test` of a byte that is `0` or `1`. -/
theorem and_self8 [Kraken.Labels] {env : Env} {a : Sym} {x : Nat} (h : (a.eval env).toNat = x) (hx : x ≤ 1) :
    ((Sym.bin .and .W8 a a).eval env).toNat % 2 ^ Width.W8.bits = x := by
  show (BinOp.apply .and .W8 (a.eval env) (a.eval env)).toNat % 2 ^ Width.W8.bits = x
  rw [eq_ofNat h]
  have h1 : x = 0 ∨ x = 1 := by omega
  rcases h1 with rfl | rfl <;> rfl

/-- A byte loaded with zeros above it, stored. -/
theorem trunc_zext_val [Kraken.Labels] {env : Env} {a : Sym} {x : Nat} (h : (a.eval env).toNat = x) (hx : x < 256) :
    ((Sym.un .trunc .W8 (.un (.zext .W8) .W32 a)).eval env).toNat = x := by
  show (ext .W8 (low .W8 ((Sym.un (.zext .W8) .W32 a).eval env))).toNat = x
  rw [toNat_ext, toNat_low, zext_val h hx]
  exact Nat.mod_eq_of_lt hx

/-- A literal compared as a byte. -/
theorem lit8 [Kraken.Labels] {env : Env} {c x : Nat} (h : c < 2 ^ 64) (hx : c % 256 = x) :
    ((Sym.lit c).eval env).toNat % 2 ^ Width.W8.bits = x := by
  rw [lit_toNat h]
  exact hx

end

end ProverAsm.Runtime.Topo.PathBack
