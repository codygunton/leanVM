module

public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Values
public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Inv
public import ProverAsm.Bus.X64.Sret.Bufs

/-!
# A product of two scalars, as rustc inlines it

Six carry-less products in Karatsuba's network, three coefficients reduced by shifts and the table `tabV`. The ghosts:
30, 31, 34 the second factor's limbs; 60 to 65 the three coefficients unreduced, low word then high. `nets` checks a
leaf's networks (`nets_red`: they reduce to the product's limbs), `loA`, `loB`, `hiC` are the reduced words as the code
computes them (`prod_limbs`), `es_leaf` the scalar that a leaf stored.
-/

namespace ProverAsm.Bus.X64.Sret

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Statement.Commit ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.ProductsInto.Kernel (sameNet net cl ch xo zS sameNet_eval net_red lwk xor64 add64 shl64)
open ProverAsm.Bus.X64.BalanceCallees.FoldHalves (laneOf wordIn rL mask01 mask2 mask01_0 mask01_1 mask2_0 mul8
  wordIn_find)

set_option Elab.async false

@[expose] public section

/-- The limbs of the scalar at byte `o` of region `r`. -/
def ld (r o m : Nat) : Sym := .load r (o + 8 * m) 8

/-- Coefficient `j`'s two lanes in the vector register `v`. -/
def laneNet (S : SState) (v : RegMm) (j : Nat) (x : Nat → Sym) : Bool :=
  sameNet (laneOf S v 0) (net j cl x rL) && sameNet (laneOf S v 1) (net j ch x rL)

/-- The three coefficients in the vector registers `a`, `b`, `c`. -/
def nets (S : SState) (a b c : RegMm) (x : Nat → Sym) : Bool := laneNet S a 0 x && laneNet S b 1 x && laneNet S c 2 x

/-- The ghosts 60 to 65 from a leaf's vector registers. -/
def σL (S : SState) (a b c : RegMm) : List (Nat × Sym) :=
  [(60, laneOf S a 0), (61, laneOf S a 1), (62, laneOf S b 0), (63, laneOf S b 1), (64, laneOf S c 0),
    (65, laneOf S c 1)]

/-- A low limb reduced, the shifted `z` last. -/
def loA (l h sh : Sym) : Sym := xo (xo (xo l sh) (.bin .shl .W64 (zS h) (.lit 3))) (zS h)

/-- A low limb reduced, the shifted `z` first. -/
def loB (l h sh : Sym) : Sym := xo (xo (.bin .shl .W64 (zS h) (.lit 3)) (xo l sh)) (zS h)

/-- The high limb reduced. -/
def hiC (l h sh : Sym) : Sym := xo (xo (xo l sh) (.bin .mul .W64 (zS h) (.lit 8))) (zS h)

/-- The product's three words. -/
def prodW (lo : Sym → Sym → Sym → Sym) : List Sym :=
  [lo (.var 60) (.var 61) (shufLaneSym tabV mask01 0), lo (.var 62) (.var 63) (shufLaneSym tabV mask01 1),
    hiC (.var 64) (.var 65) (shufLaneSym tabV mask2 0)]

/-- A leaf stored the words `ws` from byte `o` of region `r`. -/
def storedW (S : SState) (r : Nat) : Nat → List Sym → Bool
  | _, [] => true
  | o, w :: ws => wordIn S r o == some w && storedW S r (o + 8) ws

/-- The ghosts 30, 31, 34 are `w`'s limbs. -/
def WL (w : E) (g : Nat → BitVec 64) : Prop := g 30 = lw0 w ∧ g 31 = lw1 w ∧ g 34 = lw2 w

/-- The ghosts 60 to 65 are the unreduced coefficients of `y`. -/
def Red (y : E) (g : Nat → BitVec 64) : Prop :=
  red (g 60) (g 61) = lw0 y ∧ red (g 62) (g 63) = lw1 y ∧ red (g 64) (g 65) = lw2 y

end

public section

variable [Kraken.Labels] {env : Env}

/-- **The networks reduce to the product.** -/
theorem nets_red {S : SState} {a b c : RegMm} {r o : Nat} {x w : E} (h : nets S a b c (ld r o) = true)
    (hw : WL w env.vars) (hx : ∀ j : Fin 3, env.load r (o + 8 * j.val) 8 = (x.limb j).lane.toBitVec) :
    red ((laneOf S a 0).eval env) ((laneOf S a 1).eval env) = lw0 (x * w) ∧
      red ((laneOf S b 0).eval env) ((laneOf S b 1).eval env) = lw1 (x * w) ∧
      red ((laneOf S c 0).eval env) ((laneOf S c 1).eval env) = lw2 (x * w) := by
  simp only [nets, laneNet, Bool.and_eq_true] at h
  obtain ⟨⟨⟨a0, a1⟩, b0, b1⟩, c0, c1⟩ := h
  have hy : ∀ m < 3, (rL m).eval env = lwk m w := fun m hm ↦ by
    match m, hm with
    | 0, _ => exact hw.1
    | 1, _ => exact hw.2.1
    | 2, _ => exact hw.2.2
  have hx' : ∀ m < 3, (ld r o m).eval env = lwk m x := fun m hm ↦ by
    match m, hm with
    | 0, _ => exact hx 0
    | 1, _ => exact hx 1
    | 2, _ => exact hx 2
  refine ⟨?_, ?_, ?_⟩
  · rw [sameNet_eval a0, sameNet_eval a1]; exact net_red (k := 0) (by decide) hx' hy
  · rw [sameNet_eval b0, sameNet_eval b1]; exact net_red (k := 1) (by decide) hx' hy
  · rw [sameNet_eval c0, sameNet_eval c1]; exact net_red (k := 2) (by decide) hx' hy

theorem loA_eval {l h sh : Sym} (hsh : sh.eval env = spill (h.eval env >>> 60)) :
    (loA l h sh).eval env = red (l.eval env) (h.eval env) := by
  simp only [loA, xo, zS, Sym.eval, xor64, add64, shl64 _ (show 3 < 64 by decide), hsh]
  rw [red_asm]
  generalize h.eval env = x
  rw [BitVec.xor_comm x (x + x)]
  ac_rfl

theorem loB_eval {l h sh : Sym} (hsh : sh.eval env = spill (h.eval env >>> 60)) :
    (loB l h sh).eval env = red (l.eval env) (h.eval env) := by
  simp only [loB, xo, zS, Sym.eval, xor64, add64, shl64 _ (show 3 < 64 by decide), hsh]
  rw [red_asm]
  generalize h.eval env = x
  rw [BitVec.xor_comm x (x + x)]
  ac_rfl

theorem hiC_eval {l h sh : Sym} (hsh : sh.eval env = spill (h.eval env >>> 60)) :
    (hiC l h sh).eval env = red (l.eval env) (h.eval env) := by
  simp only [hiC, xo, zS, Sym.eval, xor64, add64, mul8, hsh]
  rw [red_asm]
  generalize h.eval env = x
  rw [BitVec.xor_comm x (x + x)]
  ac_rfl

omit [Kraken.Labels] in
theorem storedW_get {S : SState} {r : Nat} : ∀ {ws : List Sym} {o : Nat}, storedW S r o ws = true →
    ∀ {j : Nat} {w : Sym},
    ws[j]? = some w → wordIn S r (o + 8 * j) = some w
  | [], _, _, _, _, h => by simp at h
  | v :: ws, o, hs, j, w, h => by
    simp only [storedW, Bool.and_eq_true, beq_iff_eq] at hs
    match j, h with
    | 0, h =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      exact h ▸ hs.1
    | j + 1, h =>
      have := storedW_get hs.2 (j := j) (by simpa using h)
      rwa [show o + 8 + 8 * j = o + 8 * (j + 1) by omega] at this

/-- **A word that a leaf stored.** -/
theorem word_leaf {S : SState} {m : MachineData} (hm : Match env S m) {r o j n : Nat} {ws : List Sym} {w : Sym}
    {b : BitVec 64} (hb : env.regions[r]? = some (b, n)) (hs : storedW S r o ws = true) (hw : ws[j]? = some w)
    (ho : o + 8 * j + 8 ≤ n) : UsizeAt m.dmem (b + BitVec.ofNat 64 (o + 8 * j)) (w.eval env).toNat :=
  LayoutTables.usize_leaf hm hb ho (wordIn_find (storedW_get hs hw))

/-- **The product that a leaf stored**, at byte `o` of region `r`. -/
theorem es_leaf {S : SState} {m : MachineData} (hm : Match env S m) {lo : Sym → Sym → Sym → Sym} {r o n : Nat} {y : E}
    {b : BitVec 64} (hlo : lo = loA ∨ lo = loB) (hb : env.regions[r]? = some (b, n))
    (hs : storedW S r o (prodW lo) = true) (hy : Red y env.vars) (hw : NoWrap b n) (ho : o + 24 ≤ n) :
    EsAt m.dmem (b + BitVec.ofNat 64 o) [y] := by
  have e0 : (lo (.var 60) (.var 61) (shufLaneSym tabV mask01 0)).eval env = lw0 y := by
    rcases hlo with rfl | rfl
    · exact (loA_eval (l := .var 60) (h := .var 61) mask01_0).trans hy.1
    · exact (loB_eval (l := .var 60) (h := .var 61) mask01_0).trans hy.1
  have e1 : (lo (.var 62) (.var 63) (shufLaneSym tabV mask01 1)).eval env = lw1 y := by
    rcases hlo with rfl | rfl
    · exact (loA_eval (l := .var 62) (h := .var 63) mask01_1).trans hy.2.1
    · exact (loB_eval (l := .var 62) (h := .var 63) mask01_1).trans hy.2.1
  have e2 : (hiC (.var 64) (.var 65) (shufLaneSym tabV mask2 0)).eval env = lw2 y :=
    (hiC_eval (l := .var 64) (h := .var 65) mask2_0).trans hy.2.2
  have u0 := word_leaf hm hb hs (j := 0) rfl (by omega)
  have u1 := word_leaf hm hb hs (j := 1) rfl (by omega)
  have u2 := word_leaf hm hb hs (j := 2) rfl (by omega)
  rw [e0] at u0
  rw [e1] at u1
  rw [e2] at u2
  refine LayoutTables.esAt_of_limbs (noWrap_sub hw (by decide) ho) fun j ↦ ?_
  rw [add_ofNat]
  match j with
  | 0 => exact u0
  | 1 => exact u1
  | 2 => exact u2

/-! ## Tests -/

/-- `test r, r` with `jne`. -/
theorem nz_test (x : Sym) {b : Bool}
    (h : (SBool.not (.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0))).eval env = b) : b = false ↔ x.eval env = 0 := by
  rw [← LayoutTables.zero_test x (b := !b) (by rw [← h]; simp [SBool.eval])]
  cases b <;> simp

omit [Kraken.Labels] in
theorem ofNat_eq_zero {n : Nat} (h : n < 2 ^ 64) : BitVec.ofNat 64 n = 0 ↔ n = 0 := by
  refine ⟨fun h' ↦ ?_, fun h' ↦ by rw [h']; rfl⟩
  have := congrArg BitVec.toNat h'
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this

/-- The countdown of a loop: `sub 1` with `jne`. -/
theorem dec_test {j : Nat} (h1 : 1 ≤ (env.vars j).toNat) {b : Bool}
    (h : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.var j) (.lit 1)) (.lit 0))).eval env = b) :
    b = false ↔ (env.vars j).toNat = 1 := by
  rw [← h]
  show (!(CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (env.vars j) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0))) =
    false ↔ _
  have e : BinOp.apply .sub .W64 (env.vars j) (BitVec.ofNat 64 1) = env.vars j - 1#64 := by simp [BinOp.apply, low, ext]
  rw [LayoutTables.eq64, e]
  have := (env.vars j).isLt
  simp only [Bool.not_eq_false', beq_iff_eq]
  constructor <;> intro h' <;> bv_omega

end

end ProverAsm.Bus.X64.Sret
