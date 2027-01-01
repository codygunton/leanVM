module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Mem

/-!
# Symbolic values that are numbers (x86-64)

`Ev env s n`: the value of `s` is the number `n`, a 64-bit word. Its lemmas follow the executor's sums, products and shifts, and its comparisons.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The value of `s` is the word `n`. -/
def Ev [Kraken.Labels] (env : Env) (s : Sym) (n : Nat) : Prop := s.eval env = BitVec.ofNat 64 n

end

public section
variable [Kraken.Labels] {env : Env} {a b : Sym} {n m : Nat}

theorem Ev.lit (n : Nat) : Ev env (.lit n) n := rfl

theorem Ev.reg {r : Reg64} (h : env.regs r = BitVec.ofNat 64 n) : Ev env (.reg r) n := h

theorem Ev.add (ha : Ev env a n) (hb : Ev env b m) : Ev env (.bin .add .W64 a b) (n + m) := by
  show ext .W64 (low .W64 (a.eval env) + low .W64 (b.eval env)) = _
  rw [low_W64, low_W64, ext_W64, show a.eval env = _ from ha, show b.eval env = _ from hb, ← BitVec.ofNat_add]

theorem Ev.sub (ha : Ev env a n) (hb : Ev env b m) (h : m ≤ n) (hn : n < 2 ^ 64) : Ev env (.bin .sub .W64 a b) (n - m) := by
  show ext .W64 (low .W64 (a.eval env) - low .W64 (b.eval env)) = _
  rw [low_W64, low_W64, ext_W64, show a.eval env = _ from ha, show b.eval env = _ from hb]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn]; exact h)]
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show n - m < 2 ^ 64 by omega)]

theorem Ev.mul (ha : Ev env a n) (m : Nat) : Ev env (.bin .mul .W64 a (.lit m)) (n * m) := by
  show ext .W64 (low .W64 (a.eval env) * low .W64 (BitVec.ofNat 64 m)) = _
  rw [low_W64, low_W64, ext_W64, show a.eval env = _ from ha, ← BitVec.ofNat_mul]

theorem Ev.shl (ha : Ev env a n) {m : Nat} (hm : m < 64) : Ev env (.bin .shl .W64 a (.lit m)) (n * 2 ^ m) := by
  have hsc : ∀ n < 64, shiftCount .W64 (BitVec.ofNat 64 n) = n := by decide
  show ext .W64 (low .W64 (a.eval env) <<< shiftCount .W64 (BitVec.ofNat 64 m)) = _
  rw [low_W64, ext_W64, hsc m hm, show a.eval env = _ from ha, BitVec.shiftLeft_eq_mul_twoPow]
  rw [BitVec.ofNat_mul]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]

/-- A base and an offset. -/
theorem Ev.ptr {p : BitVec 64} (ha : a.eval env = p) (hb : Ev env b m) : (Sym.bin .add .W64 a b).eval env = p + BitVec.ofNat 64 m := by
  show ext .W64 (low .W64 (a.eval env) + low .W64 (b.eval env)) = _
  rw [low_W64, low_W64, ext_W64, ha, show b.eval env = _ from hb]

omit [Kraken.Labels] in
theorem ofNat_ult (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) : (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 m) = decide (n < m) := by
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm]

omit [Kraken.Labels] in
theorem ofNat_beq (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) : (BitVec.ofNat 64 n == BitVec.ofNat 64 m) = decide (n = m) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at this

theorem Ev.ult (ha : Ev env a n) (hb : Ev env b m) (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) : (SBool.cmp .ult .W64 a b).eval env = decide (n < m) := by
  show (low .W64 (a.eval env)).ult (low .W64 (b.eval env)) = _
  rw [low_W64, low_W64, show a.eval env = _ from ha, show b.eval env = _ from hb, ofNat_ult hn hm]

theorem Ev.eq (ha : Ev env a n) (hb : Ev env b m) (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) : (SBool.cmp .eq .W64 a b).eval env = decide (n = m) := by
  show (low .W64 (a.eval env) == low .W64 (b.eval env)) = _
  rw [low_W64, low_W64, show a.eval env = _ from ha, show b.eval env = _ from hb, ofNat_beq hn hm]

omit [Kraken.Labels] in
theorem low_ofNat {w : Width} (hn : n < 2 ^ w.bits) : (low w (BitVec.ofNat 64 n)).toNat = n := by
  have h64 : 2 ^ w.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by cases w <;> decide)
  rw [toNat_low, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn h64), Nat.mod_eq_of_lt hn]

/-- Comparisons at a smaller width, of numbers that fit it. -/
theorem Ev.ultW {w : Width} (ha : Ev env a n) (hb : Ev env b m) (hn : n < 2 ^ w.bits) (hm : m < 2 ^ w.bits) : (SBool.cmp .ult w a b).eval env = decide (n < m) := by
  show (low w (a.eval env)).ult (low w (b.eval env)) = _
  rw [show a.eval env = _ from ha, show b.eval env = _ from hb, BitVec.ult, low_ofNat hn, low_ofNat hm]

theorem Ev.eqW {w : Width} (ha : Ev env a n) (hb : Ev env b m) (hn : n < 2 ^ w.bits) (hm : m < 2 ^ w.bits) : (SBool.cmp .eq w a b).eval env = decide (n = m) := by
  show (low w (a.eval env) == low w (b.eval env)) = _
  rw [show a.eval env = _ from ha, show b.eval env = _ from hb, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have := congrArg BitVec.toNat h
  rwa [low_ofNat hn, low_ofNat hm] at this

omit [Kraken.Labels] in
theorem ext_eq {w : Width} {x : BitVec w.bits} (h : x.toNat = n) : ext w x = BitVec.ofNat 64 n := by
  have hx := x.isLt
  have h64 : 2 ^ w.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by cases w <;> decide)
  apply BitVec.eq_of_toNat_eq
  unfold ext
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h]

theorem Ev.add32 (ha : Ev env a n) (hb : Ev env b m) (h : n + m < 2 ^ 32) : Ev env (.bin .add .W32 a b) (n + m) := by
  show ext .W32 (low .W32 (a.eval env) + low .W32 (b.eval env)) = _
  rw [show a.eval env = _ from ha, show b.eval env = _ from hb]
  refine ext_eq ?_
  rw [BitVec.toNat_add, low_ofNat (w := .W32) (show n < 2 ^ 32 by omega), low_ofNat (w := .W32) (show m < 2 ^ 32 by omega)]
  exact Nat.mod_eq_of_lt h

theorem Ev.shl32 (ha : Ev env a n) {m : Nat} (hm : m < 32) (h : n * 2 ^ m < 2 ^ 32) : Ev env (.bin .shl .W32 a (.lit m)) (n * 2 ^ m) := by
  have hsc : ∀ n < 32, shiftCount .W32 (BitVec.ofNat 64 n) = n := by decide
  have hn : n < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right n (Nat.two_pow_pos m)) h
  show ext .W32 (low .W32 (a.eval env) <<< shiftCount .W32 (BitVec.ofNat 64 m)) = _
  rw [show a.eval env = _ from ha, hsc m hm]
  refine ext_eq ?_
  rw [BitVec.toNat_shiftLeft, low_ofNat (w := .W32) hn, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt h

theorem Ev.zx16 (ha : Ev env a n) (h : n < 2 ^ 16) : Ev env (.un (.zext .W16) .W32 a) n := by
  show ext .W32 ((low .W16 (a.eval env)).setWidth _) = _
  rw [show a.eval env = _ from ha]
  refine ext_eq ?_
  rw [BitVec.toNat_setWidth, low_ofNat (w := .W16) h]
  exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

/-- The smaller of two numbers, as `cmovb` leaves it. -/
theorem Ev.ite (ha : Ev env a n) (hb : Ev env b m) {c : SBool} {x : Bool} (hc : c.eval env = x) : Ev env (.ite c a b) (if x then n else m) := by
  show (if c.eval env then a.eval env else b.eval env) = _
  rw [hc]
  cases x
  · exact hb
  · exact ha

/-- A shift by a number that a walk does not know. -/
theorem Ev.shlV (ha : Ev env a n) (hb : Ev env b m) (hm : m < 64) : Ev env (.bin .shl .W64 a b) (n * 2 ^ m) := by
  have := ha.shl hm
  show ext .W64 (low .W64 (a.eval env) <<< shiftCount .W64 (b.eval env)) = _
  rw [show b.eval env = _ from hb]
  exact this

theorem Ev.shr (ha : Ev env a n) (hn : n < 2 ^ 64) {m : Nat} (hm : m < 64) : Ev env (.bin .shr .W64 a (.lit m)) (n / 2 ^ m) := by
  have hsc : ∀ n < 64, shiftCount .W64 (BitVec.ofNat 64 n) = n := by decide
  show ext .W64 (low .W64 (a.eval env) >>> shiftCount .W64 (BitVec.ofNat 64 m)) = _
  rw [low_W64, ext_W64, hsc m hm, show a.eval env = _ from ha]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem Ev.or (ha : Ev env a n) (hb : Ev env b m) : Ev env (.bin .or .W64 a b) (n ||| m) := by
  show ext .W64 (low .W64 (a.eval env) ||| low .W64 (b.eval env)) = _
  rw [low_W64, low_W64, ext_W64, show a.eval env = _ from ha, show b.eval env = _ from hb, BitVec.ofNat_or]

theorem Ev.zx8 (ha : Ev env a n) (h : n < 2 ^ 8) : Ev env (.un (.zext .W8) .W32 a) n := by
  show ext .W32 ((low .W8 (a.eval env)).setWidth _) = _
  rw [show a.eval env = _ from ha]
  refine ext_eq ?_
  rw [BitVec.toNat_setWidth, low_ofNat (w := .W8) h]
  exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

theorem Ev.and_self (ha : Ev env a n) : Ev env (.bin .and .W64 a a) n := by
  show ext .W64 (low .W64 (a.eval env) &&& low .W64 (a.eval env)) = _
  rw [BitVec.and_self, low_W64, ext_W64]
  exact ha

/-- The newest condition of a walk. -/
theorem cond1 {c : SBool} {x : Bool} {l : List (SBool × Bool)} (h : CondsOk env ((c, x) :: l)) : c.eval env = x := h.1

theorem condAt {c : SBool} {x : Bool} {l : List (SBool × Bool)} (h : CondsOk env l) (hc : (c, x) ∈ l) : c.eval env = x := mem_of_allOf h hc

omit [Kraken.Labels] in
/-- An address seen from `m` bytes on. -/
theorem off_back (F : BitVec 64) (n m : Nat) : F + BitVec.ofNat 64 n = F + BitVec.ofNat 64 (n + m) + BitVec.ofInt 64 (-(m : Int)) := by
  rw [BitVec.ofNat_add, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]

theorem eval_not {c : SBool} {x : Bool} (h : c.eval env = x) : c.not.eval env = !x := by rw [← h]; rfl
theorem eval_and {c c' : SBool} {x y : Bool} (h : c.eval env = x) (h' : c'.eval env = y) : (c.and c').eval env = (x && y) := by rw [← h, ← h']; rfl
theorem eval_or {c c' : SBool} {x y : Bool} (h : c.eval env = x) (h' : c'.eval env = y) : (c.or c').eval env = (x || y) := by rw [← h, ← h']; rfl

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
