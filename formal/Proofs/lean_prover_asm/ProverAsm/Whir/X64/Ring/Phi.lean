module

public import ProverAsm.Whir.X64.Ring.Loops
public import ProverAsm.Whir.X64.FoldRows.Out
public import ProverX64V3Clmul.Pool.GPowers.SeedModel
public import ProverAsm.Commit.X64.StandardMath

/-!
# What the coordinate weights' loops compute

The values the loops' walks leave (`Ring.Loops`) as elements of `E`:

- squares: a limb's square is `square64` (`square64_rp`), so `v²`'s limbs are `v0²`, `v2²` and `v1² + v2²`
  (`lw0_sq`, `lw1_sq`, `lw2_sq`); the code squares the spread halves as `GPowers`' seed loop does (`sqAsm`,
  `sqAsm_eq`), in `Ψ`'s loop on the vector unit with `.LCPI648_1`'s shifts (`sq0_eval`, `sq1_eval`, `sq2_eval`)
  and in `Φ`'s on the scalar one (`sqS0_eval`, `sqS1_eval`, `sqS2_eval`);
- the reduction: a coefficient's words reduced with `.LCPI648_0`'s lookup of the nibble is `red`
  (`redS_eval`, `redS2_eval`, `accF_eval`, `accF2_eval`), the table's lanes its words (`tabVecOk`);
- the basis element's limbs (`basisS_eval`);
- `Ψ` and `Φ` step by step (`psiAcc`, `phiAcc`): after the eight steps of each, `ringPhi` (`ringPhi_eq`).
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Field.Lanes ProverAsm.FieldE
    LeanVM.Protocol.Verifier LeanVM.Prover
open ProverX64V3Clmul.Pool.GPowers (sqAsm sqV sqAsm_eq sqAsm_eq_reduceHalves mul8_eq pdep_eq)
open ProverAsm.Whir.X64.FoldRows (xo xor64 add64 shl64 shr64 zS zv nibS shr60 nib_eval)

@[expose] public section

/-- `Ψ`'s step: the sum plus `g_b` times the value, the value squared. -/
def psiStep (acc : E × E) (gb : E) : E × E := (acc.1 + gb * acc.2, acc.2 * acc.2)

/-- `Ψ` after `b` steps from the value `x`: the sum and the value. -/
def psiAcc (x : E) (gs : List E) (b : Nat) : E × E := (gs.take b).foldl psiStep (0, x)

/-- `Φ`'s step: the sum plus `f_p` times the stage's value, the value squared eight times. -/
def phiStep (acc : E × E) (fP : E) : E × E :=
  (acc.1 + fP * acc.2, Nat.repeat (fun v ↦ v * v) ringMapWidth acc.2)

/-- `Φ` after `p` stages from `Ψ`'s sum `y`: the sum and the stage's value. -/
def phiAcc (y : E) (fs : List E) (p : Nat) : E × E := (fs.take p).foldl phiStep (0, y)

end

public section

/-! ## Squares -/

/-- **A limb's square** is the reduction of its carry-less square. -/
theorem square64_rp (a : BitVec 64) : square64 a = rp a a := by
  have h : square64 a = (kOf (square64 a)).lane.toBitVec := rfl
  rw [h, kOf_square64, sq, k_mul]
  rfl

theorem add_self_K (x : K) : x + x = 0 := eq_neg_iff_add_eq_zero.mp rfl

/-- **`v²`'s limb 0** is `v0²`. -/
theorem lw0_sq (v : E) : lw0 (v * v) = square64 (lw0 v) := by
  show (v.c0 * v.c0 + (v.c1 * v.c2 + v.c2 * v.c1)).lane.toBitVec = _
  rw [mul_comm v.c2 v.c1, add_self_K, add_zero, k_mul, square64_rp]

/-- **`v²`'s limb 1** is `v2²`. -/
theorem lw1_sq (v : E) : lw1 (v * v) = square64 (lw2 v) := by
  show (v.c0 * v.c1 + v.c1 * v.c0 + (v.c1 * v.c2 + v.c2 * v.c1) + v.c2 * v.c2).lane.toBitVec = _
  rw [mul_comm v.c1 v.c0, add_self_K, mul_comm v.c2 v.c1, add_self_K, zero_add, zero_add, k_mul, square64_rp]

/-- **`v²`'s limb 2** is `v1² + v2²`. -/
theorem lw2_sq (v : E) : lw2 (v * v) = square64 (lw1 v) ^^^ square64 (lw2 v) := by
  show (v.c0 * v.c2 + v.c1 * v.c1 + v.c2 * v.c0 + v.c2 * v.c2).lane.toBitVec = _
  rw [mul_comm v.c2 v.c0, add_right_comm (v.c0 * v.c2), add_self_K, zero_add, k_add, k_mul, k_mul,
    square64_rp, square64_rp]

/-- Two words' spread halves summed, squared as the code squares one: the sum of their squares. -/
theorem sqAsm_xor (a b : BitVec 64) :
    sqAsm (BitVec.pdep a evenBits ^^^ BitVec.pdep b evenBits)
        (BitVec.pdep (a >>> 32) evenBits ^^^ BitVec.pdep (b >>> 32) evenBits) = square64 a ^^^ square64 b := by
  rw [← sqAsm_eq, ← sqAsm_eq, sqAsm_eq_reduceHalves, sqAsm_eq_reduceHalves, sqAsm_eq_reduceHalves]
  · simp only [ProverAsm.Field.reduceHalves, BitVec.ushiftRight_xor_distrib, BitVec.shiftLeft_xor_distrib]
    ac_rfl
  all_goals
    intro j hj
    simp only [BitVec.getLsbD_xor, pdep_eq, getLsbD_pdep_evenBits]
    simp [hj]

/-! ## The code's squares -/

theorem or64 (x y : BitVec 64) : BinOp.apply .or .W64 x y = x ||| y := by
  simp [BinOp.apply, ext, low]

theorem pdep64 (x y : BitVec 64) : BinOp.apply .pdep .W64 x y = BitVec.pdep x y := by
  simp [BinOp.apply, ext, low]

section
variable [Kraken.Labels] {env : Env}

theorem uX_eval (h : Sym) : (uX h).eval env = sqV (h.eval env) := by
  simp only [uX, xo, sqV, Sym.eval, xor64, or64, shr64 _ (show 61 < 64 by decide), shr64 _ (show 60 < 64 by decide)]
  rw [BitVec.or_comm]

theorem uR_eval (h : Sym) : (uR h).eval env = sqV (h.eval env) := by
  simp only [uR, xo, sqV, Sym.eval, xor64, or64, shr64 _ (show 61 < 64 by decide), shr64 _ (show 60 < 64 by decide)]

theorem dwS_eval (x : Sym) : (dwS x).eval env = x.eval env := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [dwS, Sym.eval, UnOp.apply, BinOp.apply, low, ext, shiftCount_lit .W64 _ (show 32 < 64 by decide),
    Width.bits, BitVec.setWidth_eq, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi, show 32 + (i - 32) = i by omega]

theorem sllvS_eval {u c : Sym} {n : Nat} (hn : n < 64) (hc : c.eval env = BitVec.ofNat 64 n) :
    (sllvS u c).eval env = u.eval env <<< n := by
  simp only [sllvS, Sym.eval, SBool.eval, CmpOp.apply, hc]
  split
  · exact shl64 _ hn
  · rename_i h
    simp [low, BitVec.ult] at h
    omega

/-- **`v0²` in `Ψ`'s loop**, `.LCPI648_1`'s first word `3`. -/
theorem sq0_eval (h113 : env.vars 113 = BitVec.ofNat 64 3) :
    sq0.eval env = sqAsm (env.vars 148) (env.vars 149) := by
  have hs := sllvS_eval (env := env) (u := uX (.var 149)) (c := .var 113) (show 3 < 64 by decide) h113
  simp only [sq0, xo, Sym.eval, xor64, add64, shl64 _ (show 4 < 64 by decide), hs, uX_eval] at *
  simp only [sqAsm, mul8_eq]
  ac_rfl

/-- **`v2²` in `Ψ`'s loop**, `.LCPI648_1`'s second word `4`. -/
theorem sq1_eval (h114 : env.vars 114 = BitVec.ofNat 64 4) :
    sq1.eval env = sqAsm (env.vars 152) (env.vars 153) := by
  have hs := sllvS_eval (env := env) (u := uX (.var 153)) (c := .var 114) (show 4 < 64 by decide) h114
  simp only [sq1, xo, Sym.eval, xor64, add64, shl64 _ (show 3 < 64 by decide), hs, uX_eval, dwS_eval] at *
  simp only [sqAsm, mul8_eq]
  ac_rfl

/-- **`v1² + v2²` in `Ψ`'s loop.** -/
theorem sq2_eval :
    sq2.eval env = sqAsm (env.vars 150 ^^^ env.vars 152) (env.vars 151 ^^^ env.vars 153) := by
  simp only [sq2, xo, Sym.eval, xor64, add64, FoldRows.mul64, shl64 _ (show 4 < 64 by decide), uR_eval]
  simp only [sqAsm]

theorem spLo_eval (x : Sym) : (spLo x).eval env = BitVec.pdep (x.eval env) evenBits := by
  simp only [spLo, Sym.eval, pdep64]
  rfl

theorem spHi_eval (x : Sym) : (spHi x).eval env = BitVec.pdep (x.eval env >>> 32) evenBits := by
  simp only [spHi, Sym.eval, pdep64, shr64 _ (show 32 < 64 by decide)]
  rfl

theorem sqRow_eval (h lo : Sym) : (sqRow (uR h) lo).eval env = sqAsm (lo.eval env) (h.eval env) := by
  simp only [sqRow, xo, Sym.eval, xor64, add64, FoldRows.mul64, shl64 _ (show 4 < 64 by decide), uR_eval]
  rfl

/-- **`v0²` in `Φ`'s squarings.** -/
theorem sqS0_eval : sqS0.eval env = square64 (env.vars 116) := by
  rw [sqS0, sqRow_eval, spLo_eval, spHi_eval, ← sqAsm_eq]
  rfl

/-- **`v2²` in `Φ`'s squarings.** -/
theorem sqS1_eval : sqS1.eval env = square64 (env.vars 118) := by
  rw [← sqAsm_eq]
  simp only [sqS1, xo, Sym.eval, xor64, add64, FoldRows.mul64, shl64 _ (show 4 < 64 by decide), uR_eval, spLo_eval,
    spHi_eval]
  simp only [sqAsm]
  ac_rfl

/-- **`v1² + v2²` in `Φ`'s squarings.** -/
theorem sqS2_eval : sqS2.eval env = square64 (env.vars 117) ^^^ square64 (env.vars 118) := by
  rw [sqS2, sqRow_eval, ← sqAsm_xor]
  simp only [xo, Sym.eval, xor64, spLo_eval, spHi_eval]

/-! ## The reduction -/

/-- **The table's lanes**, two words that are `.LCPI648_0`'s. -/
theorem tabVecOk {a b : Sym} (ha : a.eval env = BitVec.ofNat 64 tab0) (hb : b.eval env = BitVec.ofNat 64 tab1) :
    VecOk env [a, b] tabVec := by
  intro j hj
  match j, hj with
  | 0, _ => show lane64 tabVec 0 = a.eval env; rw [ha]; decide
  | 1, _ => show lane64 tabVec 1 = b.eval env; rw [hb]; decide
  | n + 2, h => exact absurd h (by omega)

/-- **The table looked up by a high word's nibble**, a lane of a mask of two lanes. -/
theorem shuf_nib {tl : List Sym} (ht : VecOk env tl tabVec) {lm : List Sym} {j : Nat} (hj : j < 2)
    {x : BitVec 64} (hx : (vlaneAt lm j).eval env = x >>> 60) :
    (shufLaneSym tl lm j).eval env = spill (x >>> 60) := by
  let m : BitVec 128 := BitVec.ofLanes .W128 .W64 (fun k => (vlaneAt lm k).eval env) (by decide)
  have hm : VecOk env lm m := fun k hk =>
    lane64_ofLanes .W128 _ (by decide) (j := k) (by simp only [AvxWidth.bits] at hk ⊢; omega)
  exact shuf_spill_of ht hm hj ((hm j (by omega)).trans hx) (FoldRows.nib_lt x)

/-- **A coefficient reduced** as `Ψ`'s code reduces it. -/
theorem redS_eval {lo hi sh : Sym} (hsh : sh.eval env = spill (hi.eval env >>> 60)) :
    (redS lo hi sh).eval env = red (lo.eval env) (hi.eval env) := by
  simp only [redS, xo, zS, Sym.eval, xor64, add64, shl64 _ (show 3 < 64 by decide), hsh]
  rw [red_asm]
  ac_rfl

/-- **`c2` reduced and added** as `Ψ`'s code does it. -/
theorem redS2_eval {acc lo hi sh : Sym} (hsh : sh.eval env = spill (hi.eval env >>> 60)) :
    (redS2 acc lo hi sh).eval env = acc.eval env ^^^ red (lo.eval env) (hi.eval env) := by
  simp only [redS2, xo, zS, Sym.eval, xor64, add64, FoldRows.mul64, mul8_eq, hsh]
  rw [red_asm]
  ac_rfl

/-- **`Φ`'s sum's limb `j < 2`** plus the reduced coefficient. -/
theorem accF_eval {j : Nat} (hj : j < 2) (ht : VecOk env tabF tabVec) :
    (accF j).eval env = env.vars (120 + j) ^^^ red (env.vars (125 + j)) (env.vars (127 + j)) := by
  have hsh : (shufLaneSym tabF [shr60 (.var 127), shr60 (.var 128)] j).eval env =
      spill (env.vars (127 + j) >>> 60) := shuf_nib ht hj (by
    match j, hj with
    | 0, _ => exact shr64 _ (by decide)
    | 1, _ => exact shr64 _ (by decide))
  simp only [accF, xo, zS, Sym.eval, xor64, add64, shl64 _ (show 3 < 64 by decide), hsh]
  rw [red_asm]
  ac_rfl

/-- **`Φ`'s sum's limb 2** plus the reduced coefficient. -/
theorem accF2_eval (ht : VecOk env tabF tabVec) :
    accF2.eval env = env.vars 119 ^^^ red (env.vars 129) (env.vars 130) := by
  have hsh : (shufLaneSym tabF [nibS (.var 130), nibS (.var 130)] 0).eval env = spill (env.vars 130 >>> 60) :=
    shuf_nib ht (by decide) nib_eval
  simp only [accF2, xo, zS, Sym.eval, xor64, add64, FoldRows.mul64, mul8_eq, hsh]
  rw [red_asm]
  ac_rfl

/-! ## The basis element -/

/-- **The basis element's limb `j`**, `w` in ghost 112. -/
theorem basisS_eval {w : Nat} (h112 : env.vars 112 = BitVec.ofNat 64 w) (hw : w < 192) (j : Nat) (hj : j < 3) :
    (basisS j).eval env = if w / 64 = j then 1#64 <<< (w % 64) else 0#64 := by
  have hs : (limbS.eval env) = BitVec.ofNat 64 (w / 64) := by
    simp only [limbS, Sym.eval, h112, shr64 _ (show 6 < 64 by decide)]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have hsc : shiftCount .W64 (BitVec.ofNat 64 w) = w % 64 := by
    simp [shiftCount, shiftMask, low]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [basisS, Sym.eval, SBool.eval, CmpOp.apply, hs, h112, BinOp.apply, low, ext, hsc]
  by_cases h : w / 64 = j
  · subst h
    simp
  · have : BitVec.ofNat 64 (w / 64) ≠ BitVec.ofNat 64 j := fun he => h (by
      have := congrArg BitVec.toNat he
      simp at this
      omega)
    simp [h, this]

end

/-- A basis element's limb as a word. -/
theorem lane_basis (w j : Nat) :
    (if w / 64 = j then K.ofBits (2 ^ (w % 64)) else 0 : K).lane.toBitVec =
      if w / 64 = j then 1#64 <<< (w % 64) else 0#64 := by
  split
  · rw [← ProverAsm.Commit.X64.Standard.kOf_shiftLeft_one]
    rfl
  · rfl

/-! ## `Ψ` and `Φ` step by step -/

theorem psiAcc_succ (x : E) {gs : List E} {b : Nat} (hb : b < gs.length) :
    psiAcc x gs (b + 1) = psiStep (psiAcc x gs b) gs[b] := by
  rw [psiAcc, psiAcc, List.take_add_one, List.getElem?_eq_getElem hb, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

theorem phiAcc_succ (y : E) {fs : List E} {p : Nat} (hp : p < fs.length) :
    phiAcc y fs (p + 1) = phiStep (phiAcc y fs p) fs[p] := by
  rw [phiAcc, phiAcc, List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- **`Φ` of `x`** is `Φ`'s sum after the eight stages from `Ψ`'s after its eight steps. -/
theorem ringPhi_eq (fs gs : List E) (hf : fs.length = 8) (hg : gs.length = 8) (x : E) :
    ringPhi fs gs x = (phiAcc (psiAcc x gs 8).1 fs 8).1 := by
  rw [ringPhi, phiAcc, psiAcc, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  rfl

end

end ProverAsm.Whir.X64.Ring
