module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Pool.Basic

/-!
# Group B-E1's handlers: the cell check's arithmetic

Every hint of group B-E1 starts with `at(fp, x)?` (`cell_at`): the code adds `fp`, zero-extended at
`48(%rsp)` (byte `56` of the handler's region `0`, `Ctx.env`), and the hint's `u32` field at `o`
(region `5`, the hint), and compares the sum with `MAX_CELLS = 2^28` (`cellSum`, `cellLt_eval`).
Past the check the code uses the cell's low 32 bits (`cellTrunc_eval`) and its stride `k / 64`
(`cellHi_eval`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E1

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

/-- `fp + x`: `fp` (`48(%rsp)`) plus the hint's `u32` at `o`. -/
def cellSum (o : Nat) : Sym := .bin .add .W64 (.load 0 56 8) (.load 5 o 4)

/-- The check `fp + x < MAX_CELLS`. -/
def cellLt (o : Nat) : SBool := .cmp .ult .W64 (cellSum o) (.lit 268435456)

/-- The cell's low 32 bits. -/
def cellTrunc (o : Nat) : Sym := .un .trunc .W32 (cellSum o)

/-- The cell's stride `k / 64`. -/
def cellHi (o : Nat) : Sym := .bin .shr .W32 (cellSum o) (.lit 6)

end

public section

theorem wordOf_lt (d : DataMem) (a : BitVec 64) (n : Nat) : wordOf d a n < 256 ^ n := by
  induction n with
  | zero => simp [wordOf]
  | succ n ih =>
    have e : wordOf d a (n + 1) = wordOf d a n + 256 ^ n *
        ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat := by
      simp only [wordOf, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
      ring
    rw [e, pow_succ]
    have hb := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 n)).getD 0)
    have : 256 ^ n * ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat ≤ 256 ^ n * 255 :=
      Nat.mul_le_mul_left _ (by omega)
    omega

theorem wordAt_lt {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) : v < 256 ^ n :=
  h.2 ▸ wordOf_lt d a n

theorem toNat_ofNat_lt {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- A word's load. -/
theorem load_of_wordAt [Kraken.Labels] {env : Env} {r off n v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) n v) :
    env.load r off n = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h.2]

variable [Kraken.Labels] {env : Env} {fp v o : Nat}

/-- **`fp + x`**, both below `2^32`. -/
theorem cellSum_eval (h0 : env.load 0 56 8 = BitVec.ofNat 64 fp)
    (h5 : env.load 5 o 4 = BitVec.ofNat 64 v) (hfp : fp < 2 ^ 32) (hv : v < 2 ^ 32) :
    (cellSum o).eval env = BitVec.ofNat 64 (fp + v) := by
  apply BitVec.eq_of_toNat_eq
  simp only [cellSum, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
    BitVec.toNat_add, h0, h5]
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- **The check `fp + x < MAX_CELLS`.** -/
theorem cellLt_eval (h0 : env.load 0 56 8 = BitVec.ofNat 64 fp)
    (h5 : env.load 5 o 4 = BitVec.ofNat 64 v) (hfp : fp < 2 ^ 32) (hv : v < 2 ^ 32) :
    (cellLt o).eval env = decide (fp + v < maxCells) := by
  show CmpOp.apply .ult .W64 ((cellSum o).eval env) (BitVec.ofNat 64 268435456) = _
  rw [cellSum_eval h0 h5 hfp hv]
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult,
    toNat_ofNat_lt (show fp + v < 2 ^ 64 by omega), toNat_ofNat_lt (show 268435456 < 2 ^ 64 by decide)]
  rfl

/-- The cell's low 32 bits: the cell, below `2^32`. -/
theorem cellTrunc_eval (h0 : env.load 0 56 8 = BitVec.ofNat 64 fp)
    (h5 : env.load 5 o 4 = BitVec.ofNat 64 v) (hfp : fp < 2 ^ 32) (hv : v < 2 ^ 32)
    (hk : fp + v < 2 ^ 32) : (cellTrunc o).eval env = BitVec.ofNat 64 (fp + v) := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 ((cellSum o).eval env)).toNat = _
  rw [cellSum_eval h0 h5 hfp hv]
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
  rw [toNat_ofNat_lt (by omega)]
  omega

/-- **The stride `k / 64`**, the cell below `2^32`. -/
theorem cellHi_eval (h0 : env.load 0 56 8 = BitVec.ofNat 64 fp)
    (h5 : env.load 5 o 4 = BitVec.ofNat 64 v) (hfp : fp < 2 ^ 32) (hv : v < 2 ^ 32)
    (hk : fp + v < 2 ^ 32) : (cellHi o).eval env = BitVec.ofNat 64 ((fp + v) / 64) := by
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shr .W32 ((cellSum o).eval env) (BitVec.ofNat 64 6)).toNat = _
  rw [cellSum_eval h0 h5 hfp hv]
  have h6 : shiftCount .W32 (BitVec.ofNat 64 6) = 6 := rfl
  simp only [BinOp.apply, h6, low, ext, Width.bits, BitVec.toNat_setWidth]
  have hu : ∀ x : BitVec 32, (x.ushiftRight 6).toNat = x.toNat / 64 := fun x ↦ by
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hu, BitVec.toNat_setWidth, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hk,
    toNat_ofNat_lt (by omega)]
  omega

end

/-! ## The handlers' environment -/

public section

variable [Host] {c : Ctx} {m : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64}

/-- The handler's environment's region `0` is the frame from `R - 8`. -/
theorem env_base0 : (c.env m ex ro ret).base 0 = c.R - 8#64 :=
  Env.base_eq (c.env_base_fixed m ex ro ret c.fixedRegs_frame)

/-- Region `5`, the first extra one. -/
theorem env_base5 {a : Region} {ex' : List Region} :
    (c.env m (a :: ex') ro ret).base 5 = a.1 :=
  Env.base_eq (show (c.fixedRegs ++ a :: ex')[5]? = some a from rfl)

/-- **`fp`'s load** (`48(%rsp)`). -/
theorem env_fp {fp : Nat} (h : WordAt m.dmem (c.slot 48) 8 fp) :
    (c.env m ex ro ret).load 0 56 8 = BitVec.ofNat 64 fp := by
  apply load_of_wordAt
  rw [env_base0, show c.R - 8#64 + BitVec.ofNat 64 56 = c.slot 48 by
    simpa using (c.slot_add 48 0).symm]
  exact h

/-- **A hint field's load**, the hint region `5` at `a`. -/
theorem env_field {a : BitVec 64} {n : Nat} {ex' : List Region} {o v : Nat}
    (h : WordAt m.dmem (a + BitVec.ofNat 64 o) 4 v) :
    (c.env m ((a, n) :: ex') ro ret).load 5 o 4 = BitVec.ofNat 64 v := by
  apply load_of_wordAt
  rw [env_base5]
  exact h

/-! ## Leaves that no run takes

A bounds check's panic, where the index is known to be below the bound. -/

section
omit [Host]
variable [Kraken.Labels] {env : Env} {i b : Sym} {x n : Nat}

/-- **An index below its bound fails no check** `i < b`. -/
theorem ult_dead (hc : (SBool.cmp .ult .W64 i b).eval env = false)
    (hi : i.eval env = BitVec.ofNat 64 x) (hb : b.eval env = BitVec.ofNat 64 n) (h : x < n) (hn : n < 2 ^ 64) : False := by
  have e : CmpOp.apply .ult .W64 (i.eval env) (b.eval env) = false := hc
  rw [hi, hb] at e
  simp only [CmpOp.apply, low_W64, BitVec.ult, toNat_ofNat_lt hn, toNat_ofNat_lt (h.trans hn), decide_eq_false_iff_not] at e
  exact e h

/-- The same where the check is negated. -/
theorem not_ult_dead (hc : (SBool.not (.cmp .ult .W64 i b)).eval env = true)
    (hi : i.eval env = BitVec.ofNat 64 x) (hb : b.eval env = BitVec.ofNat 64 n) (h : x < n) (hn : n < 2 ^ 64) : False :=
  ult_dead (by
    have e : (!(SBool.cmp .ult .W64 i b).eval env) = true := hc
    simpa using e) hi hb h hn

/-- The same where the check is `b ≤ i` (`cmp; jbe`). -/
theorem ule_dead (hc : (SBool.or (.cmp .ult .W64 b i) (.cmp .eq .W64 b i)).eval env = true)
    (hi : i.eval env = BitVec.ofNat 64 x) (hb : b.eval env = BitVec.ofNat 64 n) (h : x < n) (hn : n < 2 ^ 64) : False := by
  have e : (CmpOp.apply .ult .W64 (b.eval env) (i.eval env) || CmpOp.apply .eq .W64 (b.eval env) (i.eval env)) = true := hc
  rw [hi, hb, Bool.or_eq_true] at e
  rcases e with e | e
  · simp only [CmpOp.apply, low_W64, BitVec.ult, toNat_ofNat_lt hn, toNat_ofNat_lt (h.trans hn), decide_eq_true_eq] at e
    omega
  · simp only [CmpOp.apply, low_W64, beq_iff_eq] at e
    have := congrArg BitVec.toNat e
    rw [toNat_ofNat_lt hn, toNat_ofNat_lt (h.trans hn)] at this
    omega

/-- **Two unequal values are not equal.** -/
theorem eq_dead (hc : (SBool.cmp .eq .W64 i b).eval env = true)
    (hi : i.eval env = BitVec.ofNat 64 x) (hb : b.eval env = BitVec.ofNat 64 n) (h : x < n) (hn : n < 2 ^ 64) : False := by
  have e : CmpOp.apply .eq .W64 (i.eval env) (b.eval env) = true := hc
  rw [hi, hb] at e
  simp only [CmpOp.apply, low_W64, beq_iff_eq] at e
  have := congrArg BitVec.toNat e
  rw [toNat_ofNat_lt hn, toNat_ofNat_lt (h.trans hn)] at this
  omega

/-- `not_ult_dead` at 32 bits. -/
theorem not_ult32_dead (hc : (SBool.not (.cmp .ult .W32 i b)).eval env = true)
    (hi : i.eval env = BitVec.ofNat 64 x) (hb : b.eval env = BitVec.ofNat 64 n) (h : x < n) (hn : n < 2 ^ 32) : False := by
  have e : (!CmpOp.apply .ult .W32 (i.eval env) (b.eval env)) = true := hc
  rw [hi, hb] at e
  simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Bool.not_eq_true',
    decide_eq_false_iff_not] at e
  rw [Nat.mod_eq_of_lt (a := x) (by omega), Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (a := x) (by omega),
    Nat.mod_eq_of_lt (a := n) (by omega)] at e
  exact e h

end

end

end ProverX64V3Clmul.Execute.WalkMem.E1
