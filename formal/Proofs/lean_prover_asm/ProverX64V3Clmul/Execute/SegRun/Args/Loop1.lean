module

public import ProverX64V3Clmul.Execute.SegRun.Args.Keep
public import ProverX64V3Clmul.Execute.SegRun.Args.Pow

/-!
# `Prediction::args` (x86-64): the loop's head and `F64::pow`

- `rehashed_step`: after `reserve_rehash`, on to argument 0;
- `head_step`: at argument `i`, the power done at `k = 2`, else `F64::pow`'s loop from `1`, the
  ratio and `k - 2`;
- `powMul_step`, `powSq_step`: `F64::pow`'s loop (`Args.Pow`'s `kOf_pow_turn`).

Facts the steps share: `At2.clean_eq` (a clean region apart from the frame holds the entry's
bytes), `eval_k2`, `eval_argS`, `load_ratio`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.Execute.PredictionArgs (code)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverAsm.Model.Execute (Cell)

public section

variable {c : Call}

/-! ## Terms -/

section
variable [Kraken.Labels] {E : Env}

theorem eval_k2 (h3 : E.vars Reg64.rdx.idx = reg c.m0 .rdx) (hk : 2 ≤ c.kk) :
    k2S.eval E = BitVec.ofNat 64 (c.kk - 2) := by
  simp only [k2S, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [h3]
  apply BitVec.eq_of_toNat_eq
  have := (reg c.m0 .rdx).isLt
  simp only [Call.kk] at hk ⊢
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  omega

theorem eval_offS {i : Nat} (h25 : E.vars 25 = BitVec.ofNat 64 i) (hi : 48 * i < 2 ^ 64) :
    offS.eval E = BitVec.ofNat 64 (48 * i) := by
  simp only [offS, Sym.eval, BinOp.apply, low_W64, ext_W64, h25]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Width.bits]
  have h1 : i < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h1, show (2 : Nat) % 2 ^ 64 = 2 from rfl,
    Nat.mod_eq_of_lt (show i * 2 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show i + i * 2 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (i + i * 2) * 2 ^ 4 < 2 ^ 64 by omega), Nat.mod_eq_of_lt hi]
  ring

theorem eval_argS {i : Nat} (h22 : E.vars 22 = c.ha.ptr) (h25 : E.vars 25 = BitVec.ofNat 64 i)
    (hi : 48 * i < 2 ^ 64) : argS.eval E = argAddr c i := by
  have := eval_offS h25 hi
  simp only [argS, argsPtrS, Sym.eval, BinOp.apply, low_W64, ext_W64] at this ⊢
  rw [this, h22]
  rfl

end

variable [Host] {k : Nat}

/-- **A clean region apart from the frame holds the entry's bytes** at every cut. -/
theorem At2.clean_eq {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = baseRs ++ more)
    (hdA : A.dirty = [(0, 0, frameSize)]) {j : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) (heap c j) A P g st)
    (hb : BaseG c g) {b : BitVec 64} {n : Nat} (hcl : Clean c b n)
    (hap : Apart b n c.base (frameSize + 8)) :
    ∀ i < n, st.data.dmem.get? (b + BitVec.ofNat 64 i) = c.m0.dmem.get? (b + BitVec.ofNat 64 i) := by
  intro i hi
  refine hA.frame _ fun h => ?_
  have hnw := hcl.1
  unfold NoWrap at hnw
  have hiN : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ (by omega)
  rcases h with h | h | h | h
  · rw [hdA] at h
    obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := h
    rw [List.mem_singleton] at hq
    subst hq
    rw [env_r0 hrs hb, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    unfold Apart at hap
    simp only at h1 h2
    omega
  · exact heapish_not_clean h hcl hi rfl
  · exact hcl.2.2 i hi h
  · have := hcl.2.1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by decide)

/-- **Argument `i`'s ratio**, read from its window (region 7 at `argAddr c i`). -/
theorem load_ratio (he : Entry c) {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = baseRs ++ more)
    (hdA : A.dirty = [(0, 0, frameSize)]) {j : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) (heap c j) A P g st)
    (hb : BaseG c g) {i : Nat} (hi : i < c.nArgs)
    (h7 : (A.envAt k g st.data).base 7 = argAddr c i) :
    (A.envAt k g st.data).load 7 40 8 = (ratio c i).lane.toBitVec := by
  obtain ⟨hcl, hf, -, ht⟩ := argWin he hi
  have hw := he.args.ratio i hi
  have hr : ratio c i = c.p.args[i].2.2 := by simp [ratio, List.getElem?_eq_getElem hi]
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h7]
  have heq : wordOf (A.envAt k g st.data).mem0 (argAddr c i + BitVec.ofNat 64 40) 8 =
      wordOf c.m0.dmem (argAddr c i + BitVec.ofNat 64 40) 8 :=
    wordOf_congr fun q hq => by
      rw [addr_add]
      exact At2.clean_eq hrs hdA hA hb hcl hf _ (by omega)
  rw [heq, show argAddr c i + BitVec.ofNat 64 40 = c.ha.ptr + BitVec.ofNat 64 (48 * i + 40) by
    rw [argAddr, addr_add]; rfl, hw.2, hr]
  simp

end

end ProverX64V3Clmul.Execute.SegRun.Args
