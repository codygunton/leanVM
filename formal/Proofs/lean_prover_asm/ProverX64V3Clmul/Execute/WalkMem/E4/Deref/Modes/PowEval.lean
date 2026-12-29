module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.PowSyms
public import ProverX64V3Clmul.Execute.WalkMem.E1.Arith
public import ProverX64V3Clmul.Hints.Find.Loop
public import ProverAsm.Model.Hints.Equiv
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `Pc`/`Fp`'s values, evaluated

- `kLo_eval`: `k % 64` from `k`'s word;
- `powS_eval`: `g^k` (`GPow::pow`), from the stride and the first power the walk loads;
- `mixS_eval`, `homeS_eval`: the mix and the home slot of `g^k` in an index of `2 ^ e` slots;
- `tagC_eval`: the tag test at the home slot, its bit `(mix >> e) & 7` of the tag byte.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints.FindProof (mixB idx_eq ctz_pow)
open ProverAsm.FieldE (mul64 kOf kOf_mul64)

public section

variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
/-- A lane as a word. -/
theorem lane_ofNat (q : K) : BitVec.ofNat 64 q.lane.toNat = q.lane.toBitVec := by
  rw [show q.lane.toNat = q.lane.toBitVec.toNat from rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **`k % 64`**: the low six bits of `x`'s word `k`. -/
theorem kLo_eval {x : Sym} {k : Nat} (hx : x.eval env = BitVec.ofNat 64 k) :
    (kLoOf x).eval env = BitVec.ofNat 64 (k % 64) := by
  show BinOp.apply .and .W32 (x.eval env) (BitVec.ofNat 64 63) = _
  rw [hx]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ofNat]
  rw [show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd k (show 2 ^ 32 ∣ 2 ^ 64 from Nat.pow_dvd_pow 2 (by decide)),
    Nat.mod_mod_of_dvd k (show 2 ^ 6 ∣ 2 ^ 32 from Nat.pow_dvd_pow 2 (by decide))]
  rfl

/-- **The first power** `first[i]`, `i` below `64`: the `Mem`'s word at `184 + 8 i`. -/
theorem firstS_eval {i : Sym} {r : Nat} (hi : i.eval env = BitVec.ofNat 64 r) (hr : r < 64) :
    (firstS i).eval env = env.load 2 (184 + 8 * r) 8 := by
  show env.load 2 (184 + (BinOp.apply .mul .W64 (i.eval env) (BitVec.ofNat 64 8)).toNat) 8 = _
  rw [hi]
  congr 2
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_mul, BitVec.toNat_ofNat]
  omega

/-- **`g^k`** (`GPow::pow`): the product of the stride `strides[k / 64]` (region `5`) and the first
power `first[k % 64]` (the `Mem`'s `184 + 8 (k % 64)`), `i` the latter's index. -/
theorem powS_eval {i : Sym} {t : GPow} {k : Nat}
    (hs : env.load 5 0 8 = (t.strides[k / 64]!).lane.toBitVec)
    (hi : i.eval env = BitVec.ofNat 64 (k % 64))
    (hf : env.load 2 (184 + 8 * (k % 64)) 8 = (t.first[k % 64]!).lane.toBitVec) :
    (powS i).eval env = (t.pow k).lane.toBitVec := by
  rw [powS, Field.Inv.eval_mulT, firstS_eval hi (Nat.mod_lt _ (by decide)), hf]
  show mul64 (env.load 5 0 8) _ = _
  rw [hs]
  have e : t.pow k = kOf (mul64 (t.strides[k / 64]!).lane.toBitVec (t.first[k % 64]!).lane.toBitVec) := by
    rw [kOf_mul64]; rfl
  rw [e]; rfl

/-- The mix of `g^k`. -/
theorem mixS_eval (i : Sym) : (mixS i).eval env = mixB ((powS i).eval env) := by
  show BinOp.apply .shr .W64 (BinOp.apply .mul .W64 ((powS i).eval env) (BitVec.ofNat 64 _))
    (BitVec.ofNat 64 32) = _
  simp only [mixB, BinOp.apply, low_W64, ext_W64]
  rfl

/-- The index's mask `n - 1`, its slot count `2 ^ e` at the `Mem`'s `88`. -/
theorem maskS_eval {e : Nat} (hn : env.load 2 88 8 = BitVec.ofNat 64 (2 ^ e)) :
    maskS.eval env = BitVec.ofNat 64 (2 ^ e - 1) := by
  show BinOp.apply .add .W64 (env.load 2 88 8) (BitVec.ofNat 64 _) = _
  simp only [BinOp.apply, low_W64, ext_W64, hn]
  have h2 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have e1 : 2 ^ e + 18446744073709551615 = (2 ^ e - 1) + 2 ^ 64 := by
    generalize 2 ^ e = N at *
    omega
  rw [← BitVec.ofNat_add, e1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_right]

/-- **The home slot** of `g^k` in an index of `2 ^ e` slots. -/
theorem homeS_eval {e : Nat} (he64 : e < 64) (hn : env.load 2 88 8 = BitVec.ofNat 64 (2 ^ e))
    (i : Sym) : ((homeS i).eval env).toNat = (mixB ((powS i).eval env)).toNat &&& (2 ^ e - 1) := by
  rw [← idx_eq _ e he64]
  rw [show (homeS i).eval env = BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (maskS.eval env))
    ((mixS i).eval env) from rfl, maskS_eval hn, mixS_eval]
  generalize mixB ((powS i).eval env) = M
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits]
  rw [BitVec.and_comm, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide),
    BitVec.setWidth_eq]

/-- **The home slot is below the slot count**, so the index's bounds check holds. -/
theorem home_dead {e : Nat} {i : Sym} (hc : (SBool.not (.cmp .ult .W64 (homeS i) (.load 2 112 8))).eval env = true)
    (he64 : e < 64) (hn : env.load 2 88 8 = BitVec.ofNat 64 (2 ^ e)) (ht : env.load 2 112 8 = BitVec.ofNat 64 (2 ^ e)) : False :=
  E1.not_ult_dead hc (x := ((homeS i).eval env).toNat) (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) ht
    (by
      rw [homeS_eval he64 hn]
      exact Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos e) Nat.one_pos))
    (Nat.pow_lt_pow_right (by decide) he64)

/-- The tag bit's shift: the mix past the slot count's `e` bits. -/
theorem tagShS_eval {e : Nat} (he : e < 64) (hn : env.load 2 88 8 = BitVec.ofNat 64 (2 ^ e))
    (i : Sym) : (tagShS i).eval env = mixB ((powS i).eval env) >>> e := by
  have hctz : (Sym.un .ctz .W64 (.load 2 88 8)).eval env = BitVec.ofNat 64 e := by
    show UnOp.apply .ctz .W64 (env.load 2 88 8) = _
    simp only [UnOp.apply, low_W64, ext_W64, hn]
    exact ctz_pow e he
  have he' : shiftCount .W64 (BitVec.ofNat 64 e) = e := by
    simp only [shiftCount, shiftMask, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [show 0x3f = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [show (tagShS i).eval env = BinOp.apply .shr .W64 ((mixS i).eval env)
    ((Sym.un .ctz .W64 (.load 2 88 8)).eval env) from rfl, hctz, mixS_eval]
  simp only [BinOp.apply, low_W64, ext_W64, he', BitVec.ushiftRight_eq]

/-- **The tag test**: bit `(r8 & 7)` of the tag byte `b` (region `5`). -/
theorem tagC_eval (b : UInt8) (hb : env.load 5 0 1 = BitVec.ofNat 64 b.toNat) :
    (SBool.cmp .bit .W32 (.un (.zext .W8) .W32 (.load 5 0 1))
      (.bin .and .W32 (.reg .r8) (.lit 7))).eval env =
      (b.toBitVec.setWidth 32).getLsbD (((env.regs .r8) &&& 7#64).toNat % 32) := by
  simp only [SBool.eval, CmpOp.apply]
  rw [show (Sym.bin .and .W32 (.reg .r8) (.lit 7)).eval env
    = BinOp.apply .and .W32 (env.regs .r8) (BitVec.ofNat 64 7) from rfl]
  simp only [Sym.eval, BinOp.apply, UnOp.apply, low, ext, hb, Width.bits]
  congr 1
  · rw [show b.toNat = b.toBitVec.toNat from rfl, BitVec.ofNat_toNat]
    generalize b.toBitVec = bb
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> simp
  · generalize env.regs .r8 = z
    have h : (((z.setWidth 32 &&& (7#64).setWidth 32).setWidth 64).setWidth 32).setWidth 64 =
        z &&& 7#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      interval_cases i <;> simp
    rw [← h]
    generalize z.setWidth 32 &&& (7#64).setWidth 32 = A
    have := A.isLt
    simp only [BitVec.toNat_setWidth]
    omega

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
