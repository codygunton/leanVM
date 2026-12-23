module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.Setup

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), the loop: the code's values

The values the loop's walks compute from the ghosts, as numbers: the bit's lane `j >> 6`
(`laneIdx_eval`), the bit (`bit_eval`), the cell `bb + j` (`cell_eval`), `ensure`'s new `used`
(`usedT_eval`), the page's index and the cell's offset in its page as the loop forms them from
`t`'s `u32` (`idxT_eval`, `offT_eval`, `pageLtT_eval`); the bit's word's lanes (`bitOf_lanes`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (toNat_ofNat_lt ult_ofNat)
open ProverAsm.Model.Execute (wordOf wordBit)
open LeanVM.Parameters (E)

public section

/-- **The bit's word**: its first lane the bit, the others zero. -/
theorem bitOf_lanes (w : E) (j : Nat) : (wordOf (wordBit w j)).c0.lane.toNat = wordBit w j ∧
    (wordOf (wordBit w j)).c1.lane.toNat = 0 ∧ (wordOf (wordBit w j)).c2.lane.toNat = 0 := by
  refine ⟨?_, rfl, rfl⟩
  show (UInt64.ofNat (wordBit w j)).toNat = wordBit w j
  rw [UInt64.toNat_ofNat']
  have : wordBit w j < 2 := by unfold wordBit; exact Nat.mod_lt _ (by decide)
  exact Nat.mod_eq_of_lt (by omega)

/-- A shift count's mask: `j mod 64`. -/
theorem shiftCount_W64 (j : Nat) : shiftCount .W64 (BitVec.ofNat 64 j) = j % 64 := by
  unfold shiftCount
  rw [show shiftMask .W64 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

variable [Kraken.Labels] {env : Env}

/-- **The bit's lane** `j >> 6` (`movl %r13d, %edi; shrl $6, %edi`). -/
theorem laneIdx_eval {j : Nat} (h : env.vars 50 = BitVec.ofNat 64 j) (hj : j < 2 ^ 32) :
    (Sym.bin .shr .W32 (.un .trunc .W32 (.var 50)) (.lit 6)).eval env =
      BitVec.ofNat 64 (j / 64) := by
  apply BitVec.eq_of_toNat_eq
  have hs : shiftCount .W32 (BitVec.ofNat 64 6) = 6 := by decide
  show ((((((env.vars 50).setWidth 32).setWidth 64).setWidth 32).ushiftRight
    (shiftCount .W32 (BitVec.ofNat 64 6))).setWidth 64).toNat = _
  rw [h, hs]
  simp only [BitVec.toNat_setWidth, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- **The cell** `bb + j` (`leaq (%rax,%r13), %rbx`). -/
theorem cell_eval {bb j : Nat} (h52 : env.vars 52 = BitVec.ofNat 64 bb)
    (h50 : env.vars 50 = BitVec.ofNat 64 j) :
    (Sym.bin .add .W64 (.var 52) (.var 50)).eval env = BitVec.ofNat 64 (bb + j) := by
  show BinOp.apply .add .W64 (env.vars 52) (env.vars 50) = _
  rw [h52, h50]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [BitVec.ofNat_add]

/-- `u32` truncation of a value below `2^32`. -/
theorem trunc_eval {e : Sym} {a : Nat} (h : e.eval env = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) :
    (Sym.un .trunc .W32 e).eval env = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  show (((e.eval env).setWidth 32).setWidth 64).toNat = _
  rw [h]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- **`ensure`'s new `used`**, the cell `bb + j` below `2^32`: `max used (bb + j + 1)`. -/
theorem usedT_eval {bb j u : Nat} (h52 : env.vars 52 = BitVec.ofNat 64 bb)
    (h50 : env.vars 50 = BitVec.ofNat 64 j) (h44 : env.vars 44 = BitVec.ofNat 64 u)
    (hl : bb + j < 2 ^ 32) (hu : u < 2 ^ 64) :
    (Sym.ite ((SBool.cmp .ult .W64
          (.bin .add .W64 (.un .trunc .W32 (.bin .add .W64 (.var 52) (.var 50))) (.lit 1))
          (.var 44)).not.and
        (SBool.cmp .eq .W64
          (.bin .add .W64 (.un .trunc .W32 (.bin .add .W64 (.var 52) (.var 50))) (.lit 1))
          (.var 44)).not)
      (.bin .add .W64 (.un .trunc .W32 (.bin .add .W64 (.var 52) (.var 50))) (.lit 1))
      (.var 44)).eval env = BitVec.ofNat 64 (max u (bb + j + 1)) := by
  have ht := trunc_eval (cell_eval h52 h50) hl
  have h1 : (Sym.bin .add .W64 (.un .trunc .W32 (.bin .add .W64 (.var 52) (.var 50))) (.lit 1)).eval
      env = BitVec.ofNat 64 (bb + j + 1) := by
    show BinOp.apply .add .W64 ((Sym.un .trunc .W32 _).eval env) (BitVec.ofNat 64 1) = _
    rw [ht]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [← BitVec.ofNat_add]
  have hc : bb + j + 1 < 2 ^ 64 := by omega
  have eq64 : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (bb + j + 1)) (BitVec.ofNat 64 u) =
      decide (bb + j + 1 = u) := Arith.Put.eq64 hc hu
  show (if ((CmpOp.apply .ult .W64 (Sym.eval env _) (env.vars 44)) = false &&
      (CmpOp.apply .eq .W64 (Sym.eval env _) (env.vars 44)) = false) then Sym.eval env _
    else env.vars 44) = _
  rw [h1, h44, ult_ofNat hc hu, eq64]
  by_cases h1 : bb + j + 1 < u
  · simp [h1, Nat.max_eq_left (Nat.le_of_lt h1)]
  · by_cases h2 : bb + j + 1 = u
    · simp [h2]
    · simp [h1, h2, Nat.max_eq_right (by omega : u ≤ bb + j + 1)]

/-- **The page's index** `t >> 16` from `t`'s `u32`. -/
theorem idxT_eval {c : Nat} (h : env.vars 33 = BitVec.ofNat 64 c) (hc : c < 2 ^ 32) :
    (Sym.bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 16)).eval env =
      BitVec.ofNat 64 (c / 65536) := by
  have ht := trunc_eval (e := .var 33) (env := env) h hc
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shr .W32 ((Sym.un .trunc .W32 (.var 33)).eval env)
    (BitVec.ofNat 64 16)).toNat = _
  have h16 : shiftCount .W32 (BitVec.ofNat 64 16) = 16 := rfl
  rw [ht]
  simp only [BinOp.apply, h16, low, ext, Width.bits, BitVec.toNat_setWidth]
  have hu : ∀ x : BitVec 32, (x.ushiftRight 16).toNat = x.toNat / 65536 := fun x ↦ by
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hu, BitVec.toNat_setWidth, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hc,
    toNat_ofNat_lt (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

/-- **The page table's bound** `t >> 16 < n`. -/
theorem pageLtT_eval {c n : Nat} (h33 : env.vars 33 = BitVec.ofNat 64 c)
    (h46 : env.vars 46 = BitVec.ofNat 64 n) (hc : c < 2 ^ 32) (hn : n < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 16)) (.var 46)).eval
      env = decide (c / 65536 < n) := by
  show CmpOp.apply .ult .W64 ((Sym.bin .shr .W32 _ _).eval env) (env.vars 46) = _
  rw [idxT_eval h33 hc, h46, ult_ofNat (by omega) hn]

/-- **The cell's offset in its page** `32 (t mod 2^16)` from `t`'s `u32`. -/
theorem offT_eval {c : Nat} (h : env.vars 33 = BitVec.ofNat 64 c) (hc : c < 2 ^ 32) :
    (Sym.bin .shl .W32 (.un (.zext .W16) .W32 (.un .trunc .W32 (.var 33))) (.lit 5)).eval env =
      BitVec.ofNat 64 (32 * (c % 65536)) := by
  have ht := trunc_eval (e := .var 33) (env := env) h hc
  have h5 : shiftCount .W32 (BitVec.ofNat 64 5) = 5 := rfl
  have hm := Nat.mod_lt c (show 0 < 65536 by decide)
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 ((Sym.un .trunc .W32 (.var 33)).eval env))
    (BitVec.ofNat 64 5)).toNat = _
  rw [ht]
  simp only [BinOp.apply, UnOp.apply, h5, low, ext, Width.bits, BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth, Nat.shiftLeft_eq]
  rw [toNat_ofNat_lt (show 32 * (c % 65536) < 2 ^ 64 by omega), toNat_ofNat_lt (by omega)]
  omega

/-- **Bit `j` of the lane `x`** (`shrxq`, `andl $1`). -/
theorem bit_eval {j : Nat} (h50 : env.vars 50 = BitVec.ofNat 64 j) {L : Sym} {x : BitVec 64}
    (hx : L.eval env = x) :
    (Sym.bin .and .W32 (.bin .shr .W64 L (.var 50)) (.lit 1)).eval env =
      BitVec.ofNat 64 (x.toNat >>> (j % 64) % 2) := by
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .and .W32 (BinOp.apply .shr .W64 (L.eval env) (env.vars 50))
    (BitVec.ofNat 64 1)).toNat = _
  rw [hx, h50]
  simp only [BinOp.apply, low, ext, Width.bits, shiftCount_W64]
  have hx' := x.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.ushiftRight_eq,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.setWidth_eq, Nat.reducePow,
    Nat.reduceMod, Nat.and_one_is_mod]
  omega

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body
