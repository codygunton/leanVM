module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.States
public import ProverX64V3Clmul.Pool.Fixups.FixValues

/-!
# `Mem::spread` (x86-64): the probe's and the erase's symbolic values

The values of the walks' terms (`Spread.States`) on numbers: the cell's hash (`eval_hashS`) and its
`h2` in XMM0 (`h2At_of_h2L`); a group's masks of `h2` and `EMPTY` bytes (`grpMask_testBit`,
`emptyMask_zero`, `emptyMask1_zero`) and their tests; the bucket's index and end
(`eval_bucketIdx`, `eval_bucketEnd`); the key's comparison (`eval_zK`); the mask with its lowest
bit cleared (`eval_zB`, `eval_clrLow`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym

open ProverAsm.Model.Segments (RawTable foldHash h2 ctrlEmpty)

open ProverX64V3Clmul.Pool.Fixups (byteV vbyte H2At movmsk_cmpeq_getLsbD movmsk_cmpeq_lt
  low32_eq_zero replaceLow_toNat foldC foldHash_lo_hi hi_lt h2_eq toNat_ushiftRight' rep8bv_byte)

public section

/-! ## The hash -/

variable [Kraken.Labels] {env : Env}

/-! ## Bytes -/

theorem byteV_onesL {q : Nat} (hq : q < 16) : byteV env onesL q = 0xFF := by
  have h8 : q / 8 < 2 := by omega
  have hl : vlaneAt onesL (q / 8) = .lit 18446744073709551615 := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [vlaneAt, onesL, mkLanes, h]
  simp only [byteV, hl, Sym.eval, BitVec.toNat_ofNat]
  have hq8 : q % 8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases (q % 8) <;> decide

theorem byteV_grpL (r : Nat) {q : Nat} (hq : q < 16) :
    byteV env (grpL r) q = ((env.mem0.get? (env.base r + BitVec.ofNat 64 q)).getD 0).toNat := by
  have hl : vlaneAt (grpL r) (q / 8) = .load r (8 * (q / 8)) 8 := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [h, vlaneAt, grpL]
  have hb := byteOf_load (env := env) (r := r) (off := 8 * (q / 8)) (n := 8) (t := q % 8)
    (Nat.mod_lt _ (by decide)) le_rfl
  rw [show 8 * (q / 8) + q % 8 = q by omega] at hb
  simp only [byteV, hl, Sym.eval]
  rw [← hb, byteOf, UInt8.toNat_ofNat']

/-! ## Masks -/

/-- A test of a 16-bit mask against itself on 32 bits. -/
theorem eval_zeroOf {M : Sym} (h : (M.eval env).toNat < 2 ^ 16) :
    (zeroOf M).eval env = decide ((M.eval env).toNat = 0) := by
  simp only [zeroOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, BitVec.and_self]
  rw [show low .W32 (ext .W32 (low .W32 (M.eval env))) = low .W32 (M.eval env) by
    simp [low, ext], show low .W32 (BitVec.ofNat 64 0) = 0 from rfl, low32_eq_zero h]

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
