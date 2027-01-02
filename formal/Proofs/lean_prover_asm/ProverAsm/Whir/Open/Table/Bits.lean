module

public import ProverAsm.Whir.Open.Table.Row
public import ProverAsm.Whir.X64.Ring.Loops
import all ProverAsm.Whir.Open.Table.RowWalks
import ProverAsm.Whir.Open.Claims.NewPattern
import ProverAsm.Whir.Open.Claims.Scale
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Whir.Open.Target.Transpose
import ProverAsm.Whir.X64.FoldRows.Out
import ProverAsm.Whir.X64.Ring.Phi
import ProverAsm.Heavy

/-!
# One element of the ring in the basis's table (x86-64)

`elem_done`: from directive 3748 (`AtElem`) to 3740, the three words of the ring's map at the basis element `w` times the ring's factor of the row are in RDX, R9 and R14 (`Acc`).

- `product_words`: the code's product of a basis element, one bit in one word, and the factor.
- `bits_done`: one of the three loops over the set bits of a word of the product; each bit adds its weight.
-/

namespace ProverAsm.Whir.Open.Table

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen ProverAsm.Whir.Open.RingTerms
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open ProverAsm.Whir.Open.Claims (go_reg go_word go_word' eqN ultN range_ex off_inj)
open ProverAsm.Field.Lanes
open ProverAsm.Whir.X64.FoldRows (xor64 clmul64 clmulhi64 add64 shr64 cl ch xo zS nibS shr60)
open ProverAsm.Whir.X64.Ring (redS redS_eval shuf_nib tabVecOk)
open ProverAsm.Whir.Open.Target (Lanes vec_two align_ok bits_all ctz_off blsr_eval not_eq_test eq_test')
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks openBasis openLanes

@[expose] public section

/-! ## The product, as the code computes it -/

/-- The basis element's one bit. -/
def eb : Sym := .bin .shl .W64 (.lit 1) (.var 20)
/-- The words of a basis element whose bit is in word `j`, and their sums. -/
def e0 (j : Nat) : Sym := if j = 0 then eb else .lit 0
def e1 (j : Nat) : Sym := if j = 1 then eb else .lit 0
def e2 (j : Nat) : Sym := if j = 2 then eb else .lit 0
def e01 (j : Nat) : Sym := if j = 0 then xo (.lit 0) eb else if j = 1 then eb else .lit 0
def e02 (j : Nat) : Sym := if j = 0 then xo (.lit 0) eb else if j = 1 then .lit 0 else eb
def e12 (j : Nat) : Sym := if j = 0 then .lit 0 else if j = 1 then xo (.lit 0) eb else eb

/-- The coefficients' words, of the low (`cl`) or high (`ch`) halves of the carry-less products. -/
def rt0 (f : Sym → Sym → Sym) (j : Nat) : Sym := xo (f (e2 j) (.var 28)) (xo (xo (f (e12 j) (xo (.var 28) (.var 27))) (f (e0 j) (.var 26))) (f (e1 j) (.var 27)))
def rt1 (f : Sym → Sym → Sym) (j : Nat) : Sym := xo (xo (f (e12 j) (xo (.var 28) (.var 27))) (f (e0 j) (.var 26))) (f (e01 j) (xo (.var 27) (.var 26)))
def rt2 (f : Sym → Sym → Sym) (x y : Sym) : Sym := xo (xo x y) (f (.var 21) (.var 19))

/-- The product's first two words, `i` 0 or 1. -/
def rW (j i : Nat) : Sym := redS (if i = 0 then rt0 cl j else rt1 cl j) (if i = 0 then rt0 ch j else rt1 ch j) (shufLaneSym [.var 24, .var 25] [shr60 (rt0 ch j), shr60 (rt1 ch j)] i)
/-- The third word, but for its last term, and that term. -/
def rLo : Sym := rt2 cl (.var 23) (.var 25)
def rHi : Sym := rt2 ch (.var 24) (.var 26)
def rX : Sym := xo (xo rLo (shufLaneSym [.var 27, .var 28] [nibS rHi, nibS rHi] 0)) (.bin .mul .W64 (zS rHi) (.lit 8))

/-! ## The states -/

/-- The words of the rows' loop while the ring of row `l` is in work. -/
def ringW (a : OpenArgs) (tp q lp : BitVec 64) (l : Nat) : List (Nat × Nat) := (88, (64 - l) * rowLen a) :: (128, (off tp (24 * (rowLen a * l))).toNat) :: loopW a tp q lp

/-- **Element `w` of the ring in row `l`.** The factor is in XMM1 to XMM3. -/
structure AtElem [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (tp q lp : BitVec 64) (l w : Nat) (m : MachineData) : Prop where
  rows : Rows rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own tp (ringW a tp q lp l) (rowLen a * l + a.rest.length + w) m
  rax : reg m .rax = BitVec.ofNat 64 (24 * w)
  rcx : reg m .rcx = BitVec.ofNat 64 w
  rdi : reg m .rdi = off tp (24 * (rowLen a * l + a.rest.length))
  r8 : reg m .r8 = BitVec.ofNat 64 l
  r11 : reg m .r11 = off e.1 24
  rbp : reg m .rbp = 0
  r15 : reg m .r15 = a.stackVec
  mm1 : Lanes m .mm1 (lw0 (ringFactor a l)) (lw1 (ringFactor a l))
  mm2 : Lanes m .mm2 (lw2 (ringFactor a l)) (lw1 (ringFactor a l) ^^^ lw0 (ringFactor a l))
  mm3 : Lanes m .mm3 (lw2 (ringFactor a l) ^^^ lw0 (ringFactor a l)) (lw2 (ringFactor a l) ^^^ lw1 (ringFactor a l))

/-- XMM4 to XMM7 have the lanes `V`. -/
structure High [Host] (V : Fin 4 → BitVec 64 × BitVec 64) (m : MachineData) : Prop where
  mm4 : Lanes m .mm4 (V 0).1 (V 0).2
  mm5 : Lanes m .mm5 (V 1).1 (V 1).2
  mm6 : Lanes m .mm6 (V 2).1 (V 2).2
  mm7 : Lanes m .mm7 (V 3).1 (V 3).2

/-- The products that the third word is made of, for `b` times `s`, and XMM7. -/
def prods (b s : E) (u v : BitVec 64) : Fin 4 → BitVec 64 × BitVec 64
  | 0 => (lw0 b ^^^ lw2 b, lw1 b ^^^ lw2 b)
  | 1 => (pl (lw0 b) (lw0 s), ph (lw0 b) (lw0 s))
  | 2 => (pl (lw1 b) (lw1 s), ph (lw1 b) (lw1 s))
  | 3 => (u, v)

/-- The sum so far. -/
structure Acc (m : MachineData) (c : E) : Prop where
  rdx : reg m .rdx = lw0 c
  r9 : reg m .r9 = lw1 c
  r14 : reg m .r14 = lw2 c

/-- What the leaves of the element's first walk have. -/
structure HeadLeaf (j : Nat) (L : SState) : Prop where
  rsp : L.reg .rsp = some (.ptr 0 ((8 : Nat) : Int))
  wr : writesWithin L [(0, 648, 672)] = true
  rax : L.reg .rax = some (.var 19)
  rcx : L.reg .rcx = some (.var 20)
  rdi : L.reg .rdi = some (.var 21)
  r8 : L.reg .r8 = some (.var 22)
  r11 : L.reg .r11 = some (.var 23)
  r12 : L.reg .r12 = some (.lit 1)
  rbp : L.reg .rbp = some (.reg .rbp)
  r15 : L.reg .r15 = some (.reg .r15)
  rdx : L.reg .rdx = some (.lit 0)
  r9 : L.reg .r9 = some (.lit 0)
  r14 : L.reg .r14 = some (.lit 0)
  r10 : L.reg .r10 = some (rW j 0)
  mm0 : L.vreg .mm0 = some [.lit 0, .lit 0]
  mm1 : L.vreg .mm1 = some [.var 26, .var 27]
  mm2 : L.vreg .mm2 = some [.var 28, xo (.var 27) (.var 26)]
  mm3 : L.vreg .mm3 = some [xo (.var 28) (.var 26), xo (.var 28) (.var 27)]
  mm4 : L.vreg .mm4 = some [e02 j, e12 j]
  mm5 : L.vreg .mm5 = some [cl (e0 j) (.var 26), ch (e0 j) (.var 26)]
  mm6 : L.vreg .mm6 = some [cl (e1 j) (.var 27), ch (e1 j) (.var 27)]
  mm7 : L.vreg .mm7 = some [rW j 0, rW j 1]

/-- What the leaves of a walk over one set bit have. -/
structure BitLeaf (L : SState) : Prop where
  rsp : L.reg .rsp = some (.ptr 0 ((8 : Nat) : Int))
  wr : writesWithin L [] = true
  rax : L.reg .rax = some (.reg .rax)
  rcx : L.reg .rcx = some (.reg .rcx)
  rdi : L.reg .rdi = some (.reg .rdi)
  r8 : L.reg .r8 = some (.reg .r8)
  r11 : L.reg .r11 = some (.var 20)
  r12 : L.reg .r12 = some (.reg .r12)
  rbp : L.reg .rbp = some (.reg .rbp)
  r15 : L.reg .r15 = some (.reg .r15)
  rdx : L.reg .rdx = some (xo (.var 21) (.var 24))
  r9 : L.reg .r9 = some (xo (.var 22) (.var 25))
  r14 : L.reg .r14 = some (xo (.var 23) (.var 26))
  r10 : L.reg .r10 = some (.bin .and .W64 (.var 19) (.bin .sub .W64 (.var 19) (.lit 1)))
  mm0 : L.vreg .mm0 = some [.var 27, .var 28]
  mm1 : L.vreg .mm1 = some [.var 29, .var 30]
  mm2 : L.vreg .mm2 = some [.var 31, .var 32]
  mm3 : L.vreg .mm3 = some [.var 33, .var 34]
  mm4 : L.vreg .mm4 = some [.var 35, .var 36]
  mm5 : L.vreg .mm5 = some [.var 37, .var 38]
  mm6 : L.vreg .mm6 = some [.var 39, .var 40]
  mm7 : L.vreg .mm7 = some [.var 41, .var 42]

end

public section

/-! ## The product's words -/

section
variable [Kraken.Labels] {env : Env} {s : E} {w j : Nat}

theorem one_bit : ∀ w : Fin 192, BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 w.val) = 1#64 <<< (w.val % 64) := by decide +kernel

/-- The code's words of the basis element `w`. -/
theorem elt_words (hw : w < 192) (hj : w / 64 = j) (h20 : env.vars 20 = BitVec.ofNat 64 w) : (e0 j).eval env = lw0 (coordinateBasis w) ∧ (e1 j).eval env = lw1 (coordinateBasis w) ∧ (e2 j).eval env = lw2 (coordinateBasis w) ∧
    (e01 j).eval env = lw1 (coordinateBasis w) ^^^ lw0 (coordinateBasis w) ∧ (e02 j).eval env = lw0 (coordinateBasis w) ^^^ lw2 (coordinateBasis w) ∧ (e12 j).eval env = lw1 (coordinateBasis w) ^^^ lw2 (coordinateBasis w) := by
  have hb : eb.eval env = 1#64 <<< (w % 64) := by
    show BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (env.vars 20) = _
    rw [h20]
    exact one_bit ⟨w, hw⟩
  have h0 : (Sym.lit 0).eval env = 0#64 := rfl
  have hz : (xo (.lit 0) eb).eval env = 1#64 <<< (w % 64) := by
    show BinOp.xor.apply .W64 ((Sym.lit 0).eval env) (eb.eval env) = _
    rw [xor64, hb, h0, BitVec.zero_xor]
  obtain ⟨b0, b1, b2⟩ := basis_words (w := w)
  rw [b0, b1, b2, hj]
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp [e0, e1, e2, e01, e02, e12, hb, h0, hz]

variable (hw : w < 192) (hj : w / 64 = j) (h20 : env.vars 20 = BitVec.ofNat 64 w) (h24 : env.vars 24 = BitVec.ofNat 64 tab0) (h25 : env.vars 25 = BitVec.ofNat 64 tab1)
  (h26 : env.vars 26 = lw0 s) (h27 : env.vars 27 = lw1 s) (h28 : env.vars 28 = lw2 s)
include hw hj h20 h24 h25 h26 h27 h28

/-- **The product's first two words.** -/
theorem product_words : (rW j 0).eval env = lw0 (coordinateBasis w * s) ∧ (rW j 1).eval env = lw1 (coordinateBasis w * s) := by
  obtain ⟨x0, x1, x2, x01, -, x12⟩ := elt_words hw hj h20
  have ht : VecOk env [.var 24, .var 25] tabVec := tabVecOk h24 h25
  have s60 : ∀ x : Sym, (shr60 x).eval env = x.eval env >>> 60 := fun x ↦ shr64 _ (by decide)
  have v := fun n ↦ (show (Sym.var n).eval env = env.vars n from rfl)
  have xe := fun a b : Sym ↦ (show (xo a b).eval env = BinOp.xor.apply .W64 (a.eval env) (b.eval env) from rfl)
  have le := fun a b : Sym ↦ (show (cl a b).eval env = BinOp.clmul.apply .W64 (a.eval env) (b.eval env) from rfl)
  have he := fun a b : Sym ↦ (show (ch a b).eval env = BinOp.clmulhi.apply .W64 (a.eval env) (b.eval env) from rfl)
  have c0 : red ((rt0 cl j).eval env) ((rt0 ch j).eval env) = lw0 (coordinateBasis w * s) := by
    simp only [rt0, xe, le, he, v, xor64, clmul64, clmulhi64, x0, x1, x2, x12, h26, h27, h28]
    rw [mul_c0]
    congr 1 <;> ac_rfl
  have c1 : red ((rt1 cl j).eval env) ((rt1 ch j).eval env) = lw1 (coordinateBasis w * s) := by
    simp only [rt1, xe, le, he, v, xor64, clmul64, clmulhi64, x0, x01, x12, h26, h27, h28]
    rw [mul_c1]
    congr 1 <;> ac_rfl
  exact ⟨(redS_eval (shuf_nib (lm := [shr60 (rt0 ch j), shr60 (rt1 ch j)]) (j := 0) ht (by decide) (s60 (rt0 ch j)))).trans c0, (redS_eval (shuf_nib (lm := [shr60 (rt0 ch j), shr60 (rt1 ch j)]) (j := 1) ht (by decide) (s60 (rt1 ch j)))).trans c1⟩

end

section
variable [Kraken.Labels] {env : Env} {b s : E} (h19 : env.vars 19 = lw2 s ^^^ lw0 s) (h21 : env.vars 21 = lw0 b ^^^ lw2 b) (h23 : env.vars 23 = pl (lw0 b) (lw0 s)) (h24 : env.vars 24 = ph (lw0 b) (lw0 s)) (h25 : env.vars 25 = pl (lw1 b) (lw1 s))
  (h26 : env.vars 26 = ph (lw1 b) (lw1 s)) (h27 : env.vars 27 = BitVec.ofNat 64 tab0) (h28 : env.vars 28 = BitVec.ofNat 64 tab1)
include h19 h21 h23 h24 h25 h26 h27 h28

/-- **The product's third word.** -/
theorem product_third : rX.eval env ^^^ (zS rHi).eval env = lw2 (b * s) := by
  have ht : VecOk env [.var 27, .var 28] tabVec := tabVecOk h27 h28
  have c2 : red (rLo.eval env) (rHi.eval env) = lw2 (b * s) := by
    simp only [rLo, rHi, rt2, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, h19, h21, h23, h24, h25, h26]
    rw [mul_c2]
    congr 1 <;> ac_rfl
  have hsh : (shufLaneSym [.var 27, .var 28] [nibS rHi, nibS rHi] 0).eval env = spill (rHi.eval env >>> 60) := shuf_nib ht (by decide) ProverAsm.Whir.X64.FoldRows.nib_eval
  rw [← c2, red_asm]
  show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (rLo.eval env) ((shufLaneSym [.var 27, .var 28] [nibS rHi, nibS rHi] 0).eval env)) (BinOp.apply .mul .W64 ((zS rHi).eval env) (BitVec.ofNat 64 8)) ^^^ (zS rHi).eval env = _
  rw [hsh, xor64, xor64, ProverAsm.Whir.X64.FoldRows.mul64, ProverX64V3Clmul.Pool.GPowers.mul8_eq]
  have hz : (zS rHi).eval env = (rHi.eval env + rHi.eval env) ^^^ rHi.eval env := by
    show BinOp.xor.apply .W64 (BinOp.add.apply .W64 (rHi.eval env) (rHi.eval env)) (rHi.eval env) = _
    rw [xor64, add64]
  rw [hz]
  ac_rfl

end

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m' : MachineData} {k : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {tp q lp : BitVec 64}
  {Te : Model.Whir.StackOpen.Terms} {F : List E} {ws ws' : List (Nat × Nat)} {l u w : Nat} {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf}

local notation "AtElem'" => AtElem rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own tp q lp

theorem two_mm (hl : lf.Holds (A.envAt k g m) k st) (r : RegMm) (x y : Sym) (h : lf.S.vreg r = some [x, y]) {u v : BitVec 64} (hx : x.eval (A.envAt k g m) = u) (hy : y.eval (A.envAt k g m) = v) : Lanes st.data r u v := ⟨_, x, y, hl.1.vregs r _ h, hx, hy⟩

/-- A weight of the ring claim, as a region with its words. -/
theorem weight_word (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F ws m) {i : Nat} (hi : i < 192) :
    Seen S m0 16 m.dmem (off (off e.1 24) (24 * i), 24) ∧ ∀ j : Fin 3, WordAt m.dmem (off (off e.1 24) (24 * i) + BitVec.ofNat 64 (8 * j.val)) 8 (((openRing a).weights.getD i 0).limb j).lane.toBitVec.toNat := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  have heo : e ∈ own := B.mid.frees.held e List.mem_cons_self
  have hroom : 4632 ≤ e.2 := B.mid.room.1
  obtain ⟨-, hs, hes⟩ := B.mid.ring
  have hi' : i < (openRing a).weights.toList.length := by rw [Array.length_toList, hs]; exact hi
  refine ⟨off_off e.1 24 (24 * i) ▸ clr_own E (kept_clr E.home (by omega) B.mid.kept) heo (by omega) (by decide), fun j ↦ ?_⟩
  have := Target.es_word hes hi' j
  rw [show off (off e.1 24) (24 * i) = off e.1 24 + BitVec.ofNat 64 (24 * i) from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, show (openRing a).weights.getD i 0 = (openRing a).weights.toList[i] by simp [Array.getD_eq_getD_getElem?, show i < (openRing a).weights.size from hs ▸ hi]]
  exact this

theorem acc_add (x y : E) : lw0 (x + y) = lw0 x ^^^ lw0 y ∧ lw1 (x + y) = lw1 x ^^^ lw1 y ∧ lw2 (x + y) = lw2 x ^^^ lw2 y := ⟨rfl, rfl, rfl⟩

/-! ## The set bits -/

/-- **One set bit**: its weight is added. -/
theorem bit_go (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) {i i' o : Nat} {d : Int} {L : SState} {cs cs' : List (SBool × Bool)} (hw : run code jr cutr i (pBit i d).S = some [⟨cs, L, .at i⟩, ⟨cs', L, .at i'⟩]) (hL : BitLeaf L)
    (hc : cs = [(.not (.cmp .eq .W64 (.bin .and .W64 (.var 19) (.bin .sub .W64 (.var 19) (.lit 1))) (.lit 0)), true)]) (hc' : cs' = [(.not (.cmp .eq .W64 (.bin .and .W64 (.var 19) (.bin .sub .W64 (.var 19) (.lit 1))) (.lit 0)), false)])
    (ho : o + 64 ≤ 192) (hd : BitVec.ofInt 64 d = -BitVec.ofNat 64 (24 * o)) {V : Fin 4 → BitVec 64 × BitVec 64} {c : LeanVM.Parameters.E} {x : BitVec 64} (h0 : x ≠ 0) (h : AtElem' l w st.data) (hp : High V st.data) (ha : Acc st.data c) (h10 : reg st.data .r10 = x)
    (hpc : st.pc = Host.addrOf (k + i)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ AtElem' l w z.data ∧ High V z.data ∧ Acc z.data (c + (openRing a).weights.getD (o + x.ctz.toNat) 0) ∧
      ((x &&& (x - 1#64) = 0 ∧ z.pc = Host.addrOf (k + i')) ∨ (x &&& (x - 1#64) ≠ 0 ∧ z.pc = Host.addrOf (k + i) ∧ reg z.data .r10 = x &&& (x - 1#64)))) st := by
  have R := h.rows
  have hct : x.ctz.toNat < 64 := BitVec.ctz_lt_iff_ne_zero.mpr h0
  obtain ⟨W1, W2⟩ := weight_word E R.built (i := o + x.ctz.toNat) (by omega)
  generalize (openRing a).weights.getD (o + x.ctz.toNat) 0 = f at W2 ⊢
  obtain ⟨n0, x0, y0, u0, u0a, u0b⟩ := R.mm0
  obtain ⟨n1, x1, y1, u1, u1a, u1b⟩ := h.mm1
  obtain ⟨n2, x2, y2, u2, u2a, u2b⟩ := h.mm2
  obtain ⟨n3, x3, y3, u3, u3a, u3b⟩ := h.mm3
  obtain ⟨n4, x4, y4, u4, u4a, u4b⟩ := hp.mm4
  obtain ⟨n5, x5, y5, u5, u5a, u5b⟩ := hp.mm5
  obtain ⟨n6, x6, y6, u6, u6a, u6b⟩ := hp.mm6
  obtain ⟨n7, x7, y7, u7, u7a, u7b⟩ := hp.mm7
  let g := ghosts m0 openFrame [off (off e.1 24) (24 * (o + x.ctz.toNat)), x, off e.1 24, lw0 c, lw1 c, lw2 c, lw0 f, lw1 f, lw2 f, x0.eval n0, y0.eval n0, x1.eval n1, y1.eval n1, x2.eval n2, y2.eval n2, x3.eval n3, y3.eval n3, x4.eval n4, y4.eval n4,
    x5.eval n5, y5.eval n5, x6.eval n6, y6.eval n6, x7.eval n7, y7.eval n7]
  have hrs : (pBit i d).regions g = frameReg m0 openFrame 16 :: [(off (off e.1 24) (24 * (o + x.ctz.toNat)), 24)] := rfl
  have hst : ∀ z cs stp, (⟨cs, L, stp⟩ : Leaf).Holds ((pBit i d).envAt k g st.data) k z → LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [] (pBit i d) g ⟨cs, L, stp⟩ st.data z.data →
      AtElem' l w z.data ∧ High V z.data ∧ Acc z.data (c + f) ∧ reg z.data .r10 = x &&& (x - 1#64) := fun z cs stp hl hK ↦ by
    obtain ⟨a0, a1, a2⟩ := acc_add c f
    exact ⟨⟨R.stay hK [] hL.rsp hL.wr rfl (by decide +kernel) rfl (fun _ h ↦ h) (go_reg hl .r12 _ hL.r12 R.r12) (two_mm hl .mm0 _ _ hL.mm0 u0a u0b), go_reg hl .rax _ hL.rax h.rax, go_reg hl .rcx _ hL.rcx h.rcx, go_reg hl .rdi _ hL.rdi h.rdi,
        go_reg hl .r8 _ hL.r8 h.r8, go_reg hl .r11 _ hL.r11 rfl, go_reg hl .rbp _ hL.rbp h.rbp, go_reg hl .r15 _ hL.r15 h.r15, two_mm hl .mm1 _ _ hL.mm1 u1a u1b, two_mm hl .mm2 _ _ hL.mm2 u2a u2b, two_mm hl .mm3 _ _ hL.mm3 u3a u3b⟩,
      ⟨two_mm hl .mm4 _ _ hL.mm4 u4a u4b, two_mm hl .mm5 _ _ hL.mm5 u5a u5b, two_mm hl .mm6 _ _ hL.mm6 u6a u6b, two_mm hl .mm7 _ _ hL.mm7 u7a u7b⟩,
      ⟨go_reg hl .rdx _ hL.rdx ((xor64 _ _).trans a0.symm), go_reg hl .r9 _ hL.r9 ((xor64 _ _).trans a1.symm), go_reg hl .r14 _ hL.r14 ((xor64 _ _).trans a2.symm)⟩, go_reg hl .r10 _ hL.r10 (blsr_eval x)⟩
  have ectz : UnOp.apply .ctz .W64 x = BitVec.ofNat 64 x.ctz.toNat := by
    show BitVec.setWidth 64 (BitVec.setWidth 64 x).ctz = _
    rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine built_go (A := pBit i d) E R.built [] (fun _ hb ↦ (nomatch hb)) hw hrs ⟨W1, trivial⟩ (List.pairwise_singleton _ _) hpc rfl ⟨h10, h.r11, ha.rdx, ha.r9, ha.r14, trivial⟩ ⟨W2 0, W2 1, W2 2, trivial⟩ trivial ⟨?_, trivial⟩
    ⟨vec_two u0 rfl rfl, vec_two u1 rfl rfl, vec_two u2 rfl rfl, vec_two u3 rfl rfl, vec_two u4 rfl rfl, vec_two u5 rfl rfl, vec_two u6 rfl rfl, vec_two u7 rfl rfl, trivial⟩ trivial ⟨trivial, trivial, trivial⟩ hr
    ⟨fun z hl hz hK ↦ ?_, fun z hl hz hK ↦ ?_, trivial⟩
  · refine (elem_eval ((pBit i d).envAt k g st.data) (.var 20) (.un .ctz .W64 (.var 19)) ectz).trans ?_
    show off (off e.1 24) (24 * x.ctz.toNat) = off (off e.1 24) (24 * (o + x.ctz.toNat)) + BitVec.ofInt 64 d
    rw [hd, Nat.mul_add, ← off_off]
    simp only [off]
    generalize BitVec.ofNat 64 (24 * o) = y
    generalize BitVec.ofNat 64 (24 * x.ctz.toNat) = t
    rw [← BitVec.sub_eq_add_neg, show e.1 + 24#64 + y + t = e.1 + 24#64 + t + y by ac_rfl, BitVec.add_sub_cancel]
  · obtain ⟨z1, z2, z3, z4⟩ := hst z _ _ hl hK
    have ht := hl.2.1
    rw [hc] at ht
    have ht := not_eq_test (x := BinOp.apply .and .W64 x (BinOp.apply .sub .W64 x (BitVec.ofNat 64 1))) (y := BitVec.ofNat 64 0) ht.1
    rw [blsr_eval] at ht
    exact .done _ ⟨hz, z1, z2, z3, .inr ⟨of_decide_eq_true ht.symm, hl.2.2, z4⟩⟩
  · obtain ⟨z1, z2, z3, z4⟩ := hst z _ _ hl hK
    have ht := hl.2.1
    rw [hc'] at ht
    have ht := not_eq_test (x := BinOp.apply .and .W64 x (BinOp.apply .sub .W64 x (BitVec.ofNat 64 1))) (y := BitVec.ofNat 64 0) ht.1
    rw [blsr_eval] at ht
    exact .done _ ⟨hz, z1, z2, z3, .inl ⟨Decidable.not_not.mp (of_decide_eq_false ht.symm), hl.2.2⟩⟩

/-- **All set bits of a word.** -/
theorem bits_done (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) {i i' o : Nat} {d : Int} {L : SState} {cs cs' : List (SBool × Bool)} (hw : run code jr cutr i (pBit i d).S = some [⟨cs, L, .at i⟩, ⟨cs', L, .at i'⟩]) (hL : BitLeaf L)
    (hc : cs = [(.not (.cmp .eq .W64 (.bin .and .W64 (.var 19) (.bin .sub .W64 (.var 19) (.lit 1))) (.lit 0)), true)]) (hc' : cs' = [(.not (.cmp .eq .W64 (.bin .and .W64 (.var 19) (.bin .sub .W64 (.var 19) (.lit 1))) (.lit 0)), false)])
    (ho : o + 64 ≤ 192) (hd : BitVec.ofInt 64 d = -BitVec.ofNat 64 (24 * o)) {V : Fin 4 → BitVec 64 × BitVec 64} {c : LeanVM.Parameters.E} {x : BitVec 64} (h0 : x ≠ 0) (h : AtElem' l w st.data) (hp : High V st.data) (ha : Acc st.data c) (h10 : reg st.data .r10 = x)
    (hpc : st.pc = Host.addrOf (k + i)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + i') ∧ AtElem' l w z.data ∧ High V z.data ∧ Acc z.data (c + bitSum (openRing a).weights o x)) st := by
  refine bits_all (P := fun x' st' ↦ Reaches s0 st' ∧ st'.pc = Host.addrOf (k + i) ∧ AtElem' l w st'.data ∧ High V st'.data ∧ reg st'.data .r10 = x' ∧
    ∃ c', Acc st'.data c' ∧ c' + bitSum (openRing a).weights o x' = c + bitSum (openRing a).weights o x) ?_ x st h0 ⟨hr, hpc, h, hp, h10, c, ha, rfl⟩
  intro x' y hx ⟨y1, y2, y3, y4, y5, c', y6, y7⟩
  refine (bit_go E hw hL hc hc' ho hd hx y3 y4 y6 y5 y2 y1).mono fun z ⟨z1, z2, z3, z4, z5⟩ ↦ ?_
  rw [bitSum_step _ _ hx, ← add_assoc] at y7
  rcases z5 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [h1, bitSum_zero, add_zero] at y7
    exact .inl ⟨z1, h2, z2, z3, y7 ▸ z4⟩
  · exact .inr ⟨h1, z1, h2, z2, z3, h3, _, z4, y7⟩

end

#guard_axioms product_words
#guard_axioms product_third
#guard_axioms bits_done

end ProverAsm.Whir.Open.Table
