module

public import ProverAsm.Field.F192Lanes
public import Elf.X64.Sym.Lanes
public import Elf.X64.Sym.VecMem
public import ProverAsm.Bus.X64.Balance.Steps.DeltaSum

/-!
# The inlined `mul_base` of `leaf::push_terms` and `leaf::accumulate_form`

`w.mul_base(c)` scales each of `w`'s limbs by `c` in `K`: the carry-less product of the limb and `c`, then the
reduction `lo ^ spill ^ z << 3 ^ z` (`z = 2 hi ^ hi`) whose `spill` the code looks up in the nibble table by the
high word's top nibble (`vpshufb`). The first two limbs go through vector lanes (`limbV`), the third through
general registers (`limbS`: `z · 8` for `z << 3`, its nibble in both dwords after `vpshufd $238`). `Const` adds
the product into the constant's limb `k` before the last XOR (`limbVk`, `limbSk`).

- `eval_limbV`, `eval_limbS`, `eval_limbVk`, `eval_limbSk`: the values, by `shuf_spill`, `red_asm`,
  `lane_mul`.
-/

namespace ProverAsm.Bus.X64.LeafFns.Mul

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Field.Lanes LeanVM.Parameters

@[expose] public section

/-- `a ^ b`. -/
def xo (a b : Sym) : Sym := .bin .xor .W64 a b

/-- The high and low words of the limb `w` times `c`. -/
def hiS (w c : Sym) : Sym := .bin .clmulhi .W64 w c
def loS (w c : Sym) : Sym := .bin .clmul .W64 w c

/-- `z = 2 hi ^ hi`. -/
def zS (w c : Sym) : Sym := xo (.bin .add .W64 (hiS w c) (hiS w c)) (hiS w c)

/-- The high word's top nibble (`vpsrlq $60`). -/
def nibS (w c : Sym) : Sym := .bin .shr .W64 (hiS w c) (.lit 60)

/-- The nibble in both dwords of a lane (`vpshufd $238`), as the executor computes it. -/
def nib2S (w c : Sym) : Sym :=
  .bin .or .W64 (.un .trunc .W32 (nibS w c)) (.bin .shl .W64 (.bin .shr .W64 (nibS w c) (.lit 32)) (.lit 32))

/-- Limb `j` (`0`, `1`) of the vector half, `w0`, `w1` the limbs and `w` limb `j`. -/
def limbV (w0 w1 c : Sym) (j : Nat) (w : Sym) : Sym :=
  xo (xo (xo (loS w c) (shufLaneSym tabV [nibS w0 c, nibS w1 c] j)) (.bin .shl .W64 (zS w c) (.lit 3))) (zS w c)

/-- The third limb. -/
def limbS (w c : Sym) : Sym :=
  xo (xo (xo (loS w c) (shufLaneSym tabV [nib2S w c, nib2S w c] 0)) (.bin .mul .W64 (zS w c) (.lit 8))) (zS w c)

/-- `Const`'s limb `j` of the vector half added into `k`. -/
def limbVk (w0 w1 c : Sym) (j : Nat) (w k : Sym) : Sym :=
  xo (xo (xo (xo (loS w c) (shufLaneSym tabV [nibS w0 c, nibS w1 c] j)) (.bin .shl .W64 (zS w c) (.lit 3))) k)
    (zS w c)

/-- `Const`'s third limb added into `k`. -/
def limbSk (w c k : Sym) : Sym :=
  xo (xo (xo (xo (loS w c) (shufLaneSym tabV [nib2S w c, nib2S w c] 0)) (.bin .mul .W64 (zS w c) (.lit 8))) k)
    (zS w c)

/-! ## Values -/

theorem xor64 (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by
  simp [BinOp.apply, ext, low]

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, ext, low]

theorem clmul64 (x y : BitVec 64) : BinOp.apply .clmul .W64 x y = pl x y := by
  simp [BinOp.apply, ext, pl]

theorem clmulhi64 (x y : BitVec 64) : BinOp.apply .clmulhi .W64 x y = ph x y := by
  simp [BinOp.apply, ext, ph]

theorem shr64 (x : BitVec 64) {n : Nat} (hn : n < 64) :
    BinOp.apply .shr .W64 x (BitVec.ofNat 64 n) = x >>> n := by
  simp [BinOp.apply, low, ext, shiftCount_lit .W64 n hn]

theorem shl64 (x : BitVec 64) {n : Nat} (hn : n < 64) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 n) = x <<< n := by
  simp [BinOp.apply, low, ext, shiftCount_lit .W64 n hn]

theorem mul8 (x : BitVec 64) : BinOp.apply .mul .W64 x (BitVec.ofNat 64 8) = x <<< 3 := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  congr

theorem nib_lt (x : BitVec 64) : (x >>> 60).toNat < 16 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

section
variable [Kraken.Labels] {env : Env}

theorem eval_nibS {w c : Sym} : (nibS w c).eval env = ph (w.eval env) (c.eval env) >>> 60 := by
  show BinOp.apply .shr .W64 (BinOp.apply .clmulhi .W64 (w.eval env) (c.eval env)) (BitVec.ofNat 64 60) = _
  rw [shr64 _ (by decide), clmulhi64]

theorem eval_nib2S {w c : Sym} : (nib2S w c).eval env = ph (w.eval env) (c.eval env) >>> 60 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [nib2S, nibS, hiS, Sym.eval, UnOp.apply, BinOp.apply, low, ext, shiftCount_lit .W64 _
    (show 60 < 64 by decide), shiftCount_lit .W64 _ (show 32 < 64 by decide), Width.bits,
    BitVec.setWidth_eq, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, ← clmulhi64]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi]
    simp [show ¬ (92 + (i - 32) < 64) by omega, show ¬ (60 + i < 64) by omega]

/-- **The lookup**: lane `j` of the shuffle of the nibble table by lanes whose lane `j` is a nibble `x >>> 60`. -/
theorem eval_shuf {m : List Sym} {j : Nat} (hj : j < 2) {x : BitVec 64} (hx : (vlaneAt m j).eval env = x >>> 60) :
    (shufLaneSym tabV m j).eval env = spill (x >>> 60) :=
  shuf_spill (vecOk_ofInt (k := 128) (by decide) m) hj
    ((vecOk_ofInt (env := env) (k := 128) (by decide) m j (by omega)).trans hx) (nib_lt x)

omit [Kraken.Labels] in
/-- The reduction of `w · c` as the code computes it, from its `spill`. -/
theorem red_code (w c : BitVec 64) :
    pl w c ^^^ spill (ph w c >>> 60) ^^^ ((ph w c + ph w c) ^^^ ph w c) <<< 3 ^^^ ((ph w c + ph w c) ^^^ ph w c) =
      (K.ofLane (UInt64.ofBitVec w) * K.ofLane (UInt64.ofBitVec c)).lane.toBitVec := by
  rw [lane_mul, red_asm]
  ac_rfl

theorem eval_zS {w c : Sym} : (zS w c).eval env = (ph (w.eval env) (c.eval env) + ph (w.eval env) (c.eval env)) ^^^
    ph (w.eval env) (c.eval env) := by
  simp only [zS, xo, hiS, Sym.eval, xor64, add64, clmulhi64]

/-- **A vector limb**: `w · c`. -/
theorem eval_limbV {w0 w1 c : Sym} {j : Nat} (hj : j < 2) {w : Sym} (hw : vlaneAt [nibS w0 c, nibS w1 c] j = nibS w c) :
    (limbV w0 w1 c j w).eval env =
      (K.ofLane (UInt64.ofBitVec (w.eval env)) * K.ofLane (UInt64.ofBitVec (c.eval env))).lane.toBitVec := by
  have hs := eval_shuf (env := env) (m := [nibS w0 c, nibS w1 c]) hj (by rw [hw]; exact eval_nibS)
  rw [← red_code]
  simp only [limbV, xo, loS, Sym.eval, xor64, clmul64, hs, eval_zS]
  rw [shl64 _ (by decide)]

/-- **The third limb**: `w · c`. -/
theorem eval_limbS {w c : Sym} :
    (limbS w c).eval env =
      (K.ofLane (UInt64.ofBitVec (w.eval env)) * K.ofLane (UInt64.ofBitVec (c.eval env))).lane.toBitVec := by
  have hs := eval_shuf (env := env) (m := [nib2S w c, nib2S w c]) (j := 0) (by decide) eval_nib2S
  rw [← red_code]
  simp only [limbS, xo, loS, Sym.eval, xor64, clmul64, hs, eval_zS]
  rw [mul8]

/-- **`Const`'s vector limb**: `k + w · c`. -/
theorem eval_limbVk {w0 w1 c : Sym} {j : Nat} (hj : j < 2) {w k : Sym}
    (hw : vlaneAt [nibS w0 c, nibS w1 c] j = nibS w c) :
    (limbVk w0 w1 c j w k).eval env = k.eval env ^^^
      (K.ofLane (UInt64.ofBitVec (w.eval env)) * K.ofLane (UInt64.ofBitVec (c.eval env))).lane.toBitVec := by
  rw [← eval_limbV hj hw]
  simp only [limbVk, limbV]
  generalize shufLaneSym tabV _ j = sh
  simp only [xo, Sym.eval, xor64]
  ac_rfl

/-- **`Const`'s third limb**: `k + w · c`. -/
theorem eval_limbSk {w c k : Sym} :
    (limbSk w c k).eval env = k.eval env ^^^
      (K.ofLane (UInt64.ofBitVec (w.eval env)) * K.ofLane (UInt64.ofBitVec (c.eval env))).lane.toBitVec := by
  rw [← eval_limbS]
  simp only [limbSk, limbS]
  generalize shufLaneSym tabV _ 0 = sh
  simp only [xo, Sym.eval, xor64]
  ac_rfl

end

/-! ## Limbs of an `E` -/

open ProverAsm.Bus.X64.Balance.Steps (limbW limbW_lt limbW_add xor_ofNat)

/-- A product by an element of the base field, limb by limb. -/
theorem mul_limb (w : E) (c : K) :
    (w * ofK c).c0 = w.c0 * c ∧ (w * ofK c).c1 = w.c1 * c ∧ (w * ofK c).c2 = w.c2 * c := by
  refine ⟨?_, ?_, ?_⟩
  · show w.c0 * c + (w.c1 * 0 + w.c2 * 0) = _; simp
  · show w.c0 * 0 + w.c1 * c + (w.c1 * 0 + w.c2 * 0) + w.c2 * 0 = _; simp
  · show w.c0 * 0 + w.c1 * 0 + w.c2 * c + w.c2 * 0 = _; simp

theorem lane_word (u : UInt64) : BitVec.ofNat 64 u.toNat = u.toBitVec := by
  show BitVec.ofNat 64 u.toBitVec.toNat = _
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **Limb `l` of `w * ofK x`** from the limbs' words. -/
theorem mul_word (w : E) (x : K) {l : Nat} (hl : l < 3) {a b : BitVec 64} (ha : a = BitVec.ofNat 64 (limbW w l))
    (hb : b = x.lane.toBitVec) : (K.ofLane (UInt64.ofBitVec a) * K.ofLane (UInt64.ofBitVec b)).lane.toBitVec =
      BitVec.ofNat 64 (limbW (w * ofK x) l) := by
  obtain ⟨h0, h1, h2⟩ := mul_limb w x
  subst ha hb
  match l, hl with
  | 0, _ =>
    show _ = BitVec.ofNat 64 (w * ofK x).c0.lane.toNat
    rw [h0, lane_word, show BitVec.ofNat 64 (limbW w 0) = w.c0.lane.toBitVec from lane_word _, UInt64.ofBitVec_toBitVec,
      UInt64.ofBitVec_toBitVec]
  | 1, _ =>
    show _ = BitVec.ofNat 64 (w * ofK x).c1.lane.toNat
    rw [h1, lane_word, show BitVec.ofNat 64 (limbW w 1) = w.c1.lane.toBitVec from lane_word _, UInt64.ofBitVec_toBitVec,
      UInt64.ofBitVec_toBitVec]
  | 2, _ =>
    show _ = BitVec.ofNat 64 (w * ofK x).c2.lane.toNat
    rw [h2, lane_word, show BitVec.ofNat 64 (limbW w 2) = w.c2.lane.toBitVec from lane_word _, UInt64.ofBitVec_toBitVec,
      UInt64.ofBitVec_toBitVec]

/-- The product's limb `l` as the code computes it, `ws l` being `w`'s limb `l`. -/
def mulL (ws : Nat → Sym) (c : Sym) (l : Nat) : Sym :=
  if l = 2 then limbS (ws 2) c else limbV (ws 0) (ws 1) c l (ws l)

/-- It, added to `k l`. -/
def mulLk (ws : Nat → Sym) (c : Sym) (k : Nat → Sym) (l : Nat) : Sym :=
  if l = 2 then limbSk (ws 2) c (k 2) else limbVk (ws 0) (ws 1) c l (ws l) (k l)

section
variable [Kraken.Labels] {env : Env} {ws ks : Nat → Sym} {c : Sym} {w k : E} {x : K}

theorem eval_mulL (hw : ∀ l < 3, (ws l).eval env = BitVec.ofNat 64 (limbW w l)) (hc : c.eval env = x.lane.toBitVec) :
    ∀ l < 3, (mulL ws c l).eval env = BitVec.ofNat 64 (limbW (w * ofK x) l) := fun l hl ↦ by
  rw [← mul_word w x hl (hw l hl) hc]
  match l, hl with
  | 0, _ => exact eval_limbV (j := 0) (by decide) rfl
  | 1, _ => exact eval_limbV (j := 1) (by decide) rfl
  | 2, _ => exact eval_limbS

theorem eval_mulLk (hw : ∀ l < 3, (ws l).eval env = BitVec.ofNat 64 (limbW w l)) (hc : c.eval env = x.lane.toBitVec)
    (hk : ∀ l < 3, (ks l).eval env = BitVec.ofNat 64 (limbW k l)) :
    ∀ l < 3, (mulLk ws c ks l).eval env = BitVec.ofNat 64 (limbW (k + w * ofK x) l) := fun l hl ↦ by
  rw [limbW_add, ← xor_ofNat (limbW_lt _ _) (limbW_lt _ _), ← mul_word w x hl (hw l hl) hc, ← hk l hl]
  match l, hl with
  | 0, _ => exact eval_limbVk (j := 0) (by decide) rfl
  | 1, _ => exact eval_limbVk (j := 1) (by decide) rfl
  | 2, _ => exact eval_limbSk

end

end

#guard_axioms eval_mulL
#guard_axioms eval_mulLk

end ProverAsm.Bus.X64.LeafFns.Mul
