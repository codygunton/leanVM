module

public import ProverX64V3Clmul.Hints.Extend.Blocks
public import ProverX64V3Clmul.Hints.Contract
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `GPow::extend`'s product and model step

- `eval_mulTG`: the executor's inlined product (`mulTG`), its lookup read from memory, is `mul64`
  (`Field.Inv.eval_mulT` with the lookup's lanes and the reduction's `27` as values).
- `vecOk_spill`: the lookup's 16 bytes in memory are `spillVec`'s lanes.
- `kOf_step`: the step `1 · 27` is `g^64`.
- `extendLoop_succ`: the model's loop, one stride at a time from the end (`pushStride`).
-/

namespace ProverX64V3Clmul.Hints.ExtendProof

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Field.Inv ProverAsm.FieldE
open ProverAsm.Model.Hints LeanVM.Parameters ProverX64V3Clmul.Pool.GPowers

/-! ## The product -/

public section

variable [Kraken.Labels] (env : Env)

/-- The lookup's value, its lanes `ls` the lookup's. -/
theorem eval_lookupG {ls : List Sym} (hX : VecOk env ls (n := 128) spillVec) (h : Sym)
    (hlt : (h.eval env).toNat < 16) :
    (shufLaneSym ls [maskT h, maskT h] 0).eval env = BitVec.ofNat 64 (spillByte (h.eval env).toNat) := by
  set e := h.eval env with he
  have hM : VecOk env [maskT h, maskT h] (n := 128) (e ++ e) := by
    intro j hj
    match j, hj with
    | 0, _ =>
      simp only [vlaneAt, List.getD_cons_zero, eval_maskT, ← he, lane64]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi]
    | 1, _ =>
      simp only [vlaneAt, List.getD_cons_succ, List.getD_cons_zero, eval_maskT, ← he, lane64]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi]
    | j + 2, hj => omega
  have hv := vecOk_shuffleBytesSym (w := .W128) hX hM 0 (by decide)
  rw [vlaneAt_mkLanes, ite_eq_left (by decide)] at hv
  rw [← hv]
  have hc := shuffle_spill ⟨e.toNat, hlt⟩
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hc
  exact hc

/-- **The inlined product's value** is `mul64`, its lookup's lanes the lookup's and its reduction's
constant `27`. -/
theorem eval_mulTG {ls : List Sym} (hX : VecOk env ls (n := 128) spillVec) (a b c : Sym)
    (hc : c.eval env = BitVec.ofNat 64 27) :
    (mulTG ls a b c).eval env = mul64 (a.eval env) (b.eval env) := by
  rw [← mulAsm_eq, mulAsm]
  have hlt : ((Sym.bin .clmulhi .W64 (.bin .clmulhi .W64 a b) c).eval env).toNat < 16 := by
    have := mulHi_tailHigh_lt (a.eval env) (b.eval env)
    simpa [Sym.eval, BinOp.apply, ext_W64, mulHi, hc] using this
  simp only [mulTG, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [eval_lookupG env hX _ hlt]
  simp only [Sym.eval, BinOp.apply, ext_W64, mulHi, hc]

omit [Kraken.Labels] in
theorem spill_lane0 : lane64 spillVec 0 =
    BitVec.ofInt 64 (Int.ofBytes (Field.Inv.spillBytes.take 8)) := by decide +kernel

omit [Kraken.Labels] in
theorem spill_lane1 : lane64 spillVec 1 =
    BitVec.ofInt 64 (Int.ofBytes (Field.Inv.spillBytes.drop 8)) := by decide +kernel

/-- **The lookup's 16 bytes** at region `r`'s base are `spillVec`'s lanes. -/
theorem vecOk_spill {r : Nat} (h : BytesAt env.mem0 (env.base r) Field.Inv.spillBytes) :
    VecOk env [.load r 0 8, .load r 8 8] (n := 128) spillVec := by
  have h0 : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 0) (Field.Inv.spillBytes.take 8) :=
    fun i hi ↦ by
      simp only [List.length_take] at hi
      rw [BitVec.add_zero, List.getElem_take]
      exact h i (by simp [Field.Inv.spillBytes]; omega)
  have h8 : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 8) (Field.Inv.spillBytes.drop 8) :=
    fun i hi ↦ by
      simp only [List.length_drop] at hi
      rw [List.getElem_drop, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h (8 + i) (by simp [Field.Inv.spillBytes] at hi ⊢; omega)
  intro j hj
  match j, hj with
  | 0, _ =>
    simp only [vlaneAt, List.getD_cons_zero, Sym.eval]
    rw [Env.load_of_bytesAt (by decide) h0, spill_lane0]
  | 1, _ =>
    simp only [vlaneAt, List.getD_cons_succ, List.getD_cons_zero, Sym.eval]
    rw [Env.load_of_bytesAt (by decide) h8, spill_lane1]
  | j + 2, hj => omega

end

/-! ## The step -/

public section

/-- The step as the prologue computes it. -/
abbrev stepV : BitVec 64 := mul64 1#64 27#64

theorem g_pow_64 : (g ^ 64 : K) = K.ofBits 27 := by heavy_decide

/-- **The step is `g^64`.** -/
theorem kOf_step : kOf stepV = g ^ 64 := by
  rw [stepV, kOf_mul64, g_pow_64, show kOf 1#64 = 1 from rfl, one_mul]
  rfl

end

/-! ## The model's loop -/

public section

/-- One stride pushed: `g^(64 j)` as the last stride times `step`, indexed in `coarse` at `64 j`. -/
def pushStride (step : K) (t : GPow) : GPow :=
  let j := t.strides.size
  let p := t.strides[j - 1]! * step
  { t with strides := t.strides.push p, coarse := t.coarse.insert p (j * stride) }

theorem extendLoop_zero (step : K) (t : GPow) : GPow.extendLoop step 0 t = t := by
  rw [GPow.extendLoop]

/-- **The loop one stride at a time from the end.** -/
theorem extendLoop_succ (step : K) (n : Nat) (t : GPow) :
    GPow.extendLoop step (n + 1) t = pushStride step (GPow.extendLoop step n t) := by
  induction n generalizing t with
  | zero => rw [GPow.extendLoop, GPow.extendLoop, GPow.extendLoop]; rfl
  | succ n ih => rw [GPow.extendLoop, ih, ← GPow.extendLoop]

end

end ProverX64V3Clmul.Hints.ExtendProof
