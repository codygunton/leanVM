module

public import ProverX64V3Clmul.Whir.ChunkWalk.Words

/-!
# The bytes of a word that moves of bytes put together

`byB e i`: byte `i` of the word `e`, as a byte of a word that the form does not look into, or zero. It looks through shifts by whole bytes, selections of bytes and ORs of words of which one is zero there.
`byB_eval`: its bits. Each byte is found on its own, so the work is the path to it and not the whole word.
-/

namespace ProverX64V3Clmul.Whir.Project

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Whir.ChunkWalk

@[expose] public section

/-- **Byte `i` of a word**: byte `j` of `a` for `some (a, j)`, zero for `none`. -/
def byB : Sym → Nat → Option (Sym × Nat)
  | .lit 0, _ => none
  | .bin .shl .W64 a (.lit k), i => if Nat.beq (k % 8) 0 && Nat.blt k 64 then (if Nat.blt i (k / 8) then none else byB a (i - k / 8)) else some (.bin .shl .W64 a (.lit k), i)
  | .bin .shr .W64 a (.lit k), i => if Nat.beq (k % 8) 0 && Nat.blt k 64 then (if Nat.blt (i + k / 8) 8 then byB a (i + k / 8) else none) else some (.bin .shr .W64 a (.lit k), i)
  | .un .trunc .W32 a, i => if Nat.blt i 4 then byB a i else none
  | .un (.bytes t n) _ a, i => if Nat.blt i n && Nat.blt (t + i) 8 then byB a (t + i) else none
  | .bin .or .W64 a b, i => match byB a i with
    | none => byB b i
    | some p => match byB b i with
      | none => some p
      | some _ => some (.bin .or .W64 a b, i)
  | e, i => some (e, i)

/-- The value of bit `b` of such a byte. -/
def byV [Kraken.Labels] (env : Env) (b : Nat) : Option (Sym × Nat) → Bool
  | none => false
  | some (a, j) => (a.eval env).getLsbD (8 * j + b)

end

public section

variable [Kraken.Labels] {env : Env}

theorem byB_eval (e : Sym) (i : Nat) (hi : i < 8) (b : Nat) (hb : b < 8) : (e.eval env).getLsbD (8 * i + b) = byV env b (byB e i) := by
  fun_induction byB e i with
  | case1 i => simp [Sym.eval, byV]
  | case2 a k i hk hl =>
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hk hl
    show (BinOp.apply .shl .W64 _ (BitVec.ofNat 64 k)).getLsbD _ = _
    rw [shl64 _ hk.2, BitVec.getLsbD_shiftLeft]
    simp only [byV, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]; omega
  | case3 a k i hk hl ih =>
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hk hl
    show (BinOp.apply .shl .W64 _ (BitVec.ofNat 64 k)).getLsbD _ = _
    rw [shl64 _ hk.2, BitVec.getLsbD_shiftLeft, ← ih (by omega), show 8 * (i - k / 8) + b = 8 * i + b - k by omega]
    simp only [decide_eq_true (by omega : 8 * i + b < 64), Bool.true_and, decide_eq_false (by omega : ¬ 8 * i + b < k), Bool.not_false]
  | case4 => rfl
  | case5 a k i hk hl ih =>
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hk hl
    show (BinOp.apply .shr .W64 _ (BitVec.ofNat 64 k)).getLsbD _ = _
    rw [shr64 _ hk.2, BitVec.getLsbD_ushiftRight, ← ih hl, show k + (8 * i + b) = 8 * (i + k / 8) + b by omega]
  | case6 a k i hk hl =>
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hk hl
    show (BinOp.apply .shr .W64 _ (BitVec.ofNat 64 k)).getLsbD _ = _
    rw [shr64 _ hk.2, BitVec.getLsbD_ushiftRight]
    exact BitVec.getLsbD_of_ge _ _ (by omega)
  | case7 => rfl
  | case8 a i hl ih =>
    simp only [Nat.blt_eq] at hl
    rw [← ih hi]
    simp only [Sym.eval, UnOp.apply, low, ext, Width.bits, BitVec.getLsbD_setWidth, decide_eq_true (by omega : 8 * i + b < 64), decide_eq_true (by omega : 8 * i + b < 32), Bool.true_and]
  | case9 a i hl =>
    simp only [Nat.blt_eq] at hl
    simp only [Sym.eval, UnOp.apply, low, ext, Width.bits, BitVec.getLsbD_setWidth, decide_eq_false (by omega : ¬ 8 * i + b < 32), Bool.false_and, Bool.and_false, byV]
  | case10 t n w a i hl ih =>
    simp only [Bool.and_eq_true, Nat.blt_eq] at hl
    rw [← ih hl.2]
    simp only [Sym.eval, UnOp.apply, Sym.bytesOf]
    rw [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true (by omega : 8 * i + b < 64), decide_eq_true (by omega : 8 * i + b < 8 * n), Bool.true_and, Bool.true_and,
      BitVec.testBit_toNat, show 8 * i + b + 8 * t = 8 * (t + i) + b by omega]
  | case11 t n w a i hl =>
    simp only [Bool.and_eq_true, Nat.blt_eq] at hl
    simp only [Sym.eval, UnOp.apply, Sym.bytesOf, byV]
    rw [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat]
    by_cases h1 : 8 * i + b < 8 * n
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp
    · simp [h1]
  | case12 a b' i ha ih1 ih2 =>
    show (BinOp.apply .or .W64 _ _).getLsbD _ = _
    rw [or64, BitVec.getLsbD_or, ih1 hi, ih2 hi, ha]; simp [byV]
  | case13 a b' i p ha hb' ih1 ih2 =>
    show (BinOp.apply .or .W64 _ _).getLsbD _ = _
    rw [or64, BitVec.getLsbD_or, ih1 hi, ih2 hi, ha, hb']; simp [byV]
  | case14 => rfl
  | case15 => rfl

end

end ProverX64V3Clmul.Whir.Project
