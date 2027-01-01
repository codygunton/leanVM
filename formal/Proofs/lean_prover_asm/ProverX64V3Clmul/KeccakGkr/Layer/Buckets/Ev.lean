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

theorem eval_not {c : SBool} {x : Bool} (h : c.eval env = x) : c.not.eval env = !x := by rw [← h]; rfl
theorem eval_and {c c' : SBool} {x y : Bool} (h : c.eval env = x) (h' : c'.eval env = y) : (c.and c').eval env = (x && y) := by rw [← h, ← h']; rfl
theorem eval_or {c c' : SBool} {x y : Bool} (h : c.eval env = x) (h' : c'.eval env = y) : (c.or c').eval env = (x || y) := by rw [← h, ← h']; rfl

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
