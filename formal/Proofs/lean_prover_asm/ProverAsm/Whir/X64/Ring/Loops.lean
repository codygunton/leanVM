module

public import ProverAsm.Whir.X64.Ring.LoopCuts
public import ProverAsm.Whir.X64.FoldRows.Body
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.Ring.LoopCuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked

/-!
# The coordinate weights' walks and their setup edges

The walks from the loops' cuts (`LoopCuts`), and the checks of the edges from the challenges' copy (`cA`) to the
tables' loads (`cL`), the tables placed by their labels' aliases, and from there to the first weight's head (`hO`,
`w = 0`), `.LCPI648_1`'s words loaded into XMM1.

`Ψ`'s product `g_b · v` (`hG` to `pG`): the six carry-less products of Karatsuba's operands, `g_b`'s limbs the
indexed loads at `10080 + R9(%rsp)` and `v`'s the head's ghosts, XORed into the three coefficients' words
(`netC0`, `netC1`, `netC2` of `cl` the low words, `ch` the high); reduced, they are the product's limbs
(`net_c0`, `net_c1`, `net_c2`, by `Field.Lanes.mul_c0` and its siblings).

`Φ`'s stage (`hF` to `hS` to `eF` to `pF` and back to `hF`): the stage's value saved, squared eight times by the
scalar code (`sqS0` to `sqS2`, `wH_ok`), then `f_p` times the saved value (`netD0`, `netD1`, `netC2`, reduced by
`net_d0`, `net_d1`, `net_c2`) added to the sum (`accF`, `accF2`, `wFQ_ok`).
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked
open LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Whir.X64.FoldRows (cl ch xo clmul64 clmulhi64 xor64 zS nibS shr60)

set_option Elab.async false

@[expose] public section

sym_walk wA := run code jtL cutsL cA.i cA.S
sym_walk wL := run code jtL cutsL cL.i cL.S

/-- The tables' ghosts at `cL`, their labels, and the frame past the weights'. -/
def σL : List (Nat × Sym) := [(110, .label tabA), (111, .label tabB), (160, .ptr 0 9864)]

/-- `w = 0` and `.LCPI648_1`'s words at `hO`. -/
def σO : List (Nat × Sym) := [(112, .lit 0), (113, .load 7 0 8), (114, .load 7 8 8)]

/-- `cA`'s dirty ranges below the weights, and the sponge's: `cL`'s own. The rest, the weights' and the copies'
past them, are the heap part and region 8's (`Ring.LoopSteps`). -/
def dirtyA : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 32, 48), (0, 64, 80), (0, 104, 112), (0, 160, 184), (0, 200, 208), (0, 240, 264),
    (0, 648, 672), (4, 0, 240)]

/-- **To the tables' loads**: no write, the tables and the frame past the weights new. -/
theorem wA_ok : edgeOk2 σL cA cL 6 wA.S0 [] = true ∧ dirtyA.all (covered σL [] cA cL) = true ∧
    writesWithin wA.S0 [] = true := by
  decide +kernel

/-- **To the first weight's head**: no write, `w = 0`. -/
theorem wL_ok : edgeOk2 σO cL hO 9 wL.S0 [] = true ∧ cL.dirty.all (covered σO [] cL hO) = true ∧
    writesWithin wL.S0 [] = true := by
  decide +kernel

sym_walk wO := run code jtL cutsL hO.i hO.S

/-- Limb `j` of the basis element: `x^(w mod 64)` in limb `w >> 6`. -/
def basisS (j : Nat) : Sym := .ite (.cmp .eq .W64 limbS (.lit j)) (.bin .shl .W64 (.lit 1) (.var 112)) (.lit 0)

/-- The edge from a weight's head to `Ψ`'s: R9 and the sum `0`, the value the basis element. -/
def σV : List (Nat × Sym) :=
  [(115, .lit 0), (116, .lit 0), (117, .lit 0), (118, .lit 0), (119, basisS 2), (120, basisS 0), (121, basisS 1)]

/-- The basis element's slots at `640(%rsp)` and `w` at `32(%rsp)`. -/
def limO : List (Nat × Nat × Nat) := [(0, 40, 48), (0, 648, 672)]

/-- **The basis element**, to `Ψ`'s head: written to `640(%rsp)`, loaded into XMM2 and R10. -/
theorem wO_ok : edgeOk2 σV hO hG 9 wO.S0 limO = true ∧ (hO.dirty ++ limO).all (covered σV [] hO hG) = true := by
  decide +kernel

sym_walk wG := run code jtL cutsL hG.i hG.S

sym_walk wGP := run code jtL cutsL pG.i pG.S

/-! ## `Ψ`'s sum and `v`'s spread limbs -/

/-- `.LCPI648_0`'s words at `pG`. -/
def tabG : List Sym := [.var 131, .var 132]

/-- A coefficient reduced as the code computes it from its low word `lo`, its high word `hi` and the table's lane
`sh` at `hi`'s nibble: `lo ^ sh ^ z·x^3 ^ z`, `z = 2 hi ^ hi`. -/
def redS (lo hi sh : Sym) : Sym := xo (xo (xo lo sh) (.bin .shl .W64 (zS hi) (.lit 3))) (zS hi)

/-- `c2` reduced as the code computes it, `z·x^3` by `leaq (,%r14,8)`. -/
def redS2 (acc lo hi sh : Sym) : Sym := xo (xo (xo (xo acc lo) sh) (.bin .mul .W64 (zS hi) (.lit 8))) (zS hi)

/-- `x`'s halves spread to the even bits: `pdep` by `0x5555…` of `x` and of `x >> 32`. -/
def spLo (x : Sym) : Sym := .bin .pdep .W64 x (.lit 0x5555555555555555)
def spHi (x : Sym) : Sym := .bin .pdep .W64 (.bin .shr .W64 x (.lit 32)) (.lit 0x5555555555555555)

/-- The edge from `pG` to `sG`: the sum plus the product's limbs; `v`'s spread limbs. -/
def σP : List (Nat × Sym) :=
  [(145, xo (.var 116) (redS (.var 125) (.var 127) (shufLaneSym tabG [shr60 (.var 127), shr60 (.var 128)] 0))),
    (146, xo (.var 117) (redS (.var 126) (.var 128) (shufLaneSym tabG [shr60 (.var 127), shr60 (.var 128)] 1))),
    (147, redS2 (.var 118) (.var 129) (.var 130) (shufLaneSym tabG [nibS (.var 130), nibS (.var 130)] 0)),
    (148, spLo (.var 120)), (149, spHi (.var 120)), (150, spLo (.var 121)), (151, spHi (.var 121)),
    (152, spLo (.var 119)), (153, spHi (.var 119))]

/-- **`Ψ`'s sum and `v`'s spread limbs**: no write. -/
theorem wGP_ok : edgeOk2 σP pG sG 9 wGP.S0 [] = true ∧ pG.dirty.all (covered σP [] pG sG) = true ∧
    writesWithin wGP.S0 [] = true := by
  decide +kernel

sym_walk wGS := run code jtL cutsL sG.i sG.S

/-! ## `v`'s square -/

/-- A spread high word folded once, as the vector code computes it: `h ^ (h >> 61 | h >> 60)`. -/
def uX (h : Sym) : Sym := xo (.bin .or .W64 (.bin .shr .W64 h (.lit 61)) (.bin .shr .W64 h (.lit 60))) h

/-- The same, as the scalar code computes it: `h ^ (h >> 60 | h >> 61)`. -/
def uR (h : Sym) : Sym := xo (.bin .or .W64 (.bin .shr .W64 h (.lit 60)) (.bin .shr .W64 h (.lit 61))) h

/-- A lane of `vpshufd $238` of a vector whose high lane is `x`: `x` rebuilt from its dwords. -/
def dwS (x : Sym) : Sym := .bin .or .W64 (.un .trunc .W32 x) (.bin .shl .W64 (.bin .shr .W64 x (.lit 32)) (.lit 32))

/-- `vpsllvq`'s lane: `u` shifted by the count `c` (`.LCPI648_1`'s word), `0` past `63`. -/
def sllvS (u c : Sym) : Sym := .ite (.cmp .ult .W64 c (.lit 64)) (.bin .shl .W64 u c) (.lit 0)

/-- `v0²` (the low halves' spread 148, the high halves' 149, `.LCPI648_1`'s first word 113). -/
def sq0 : Sym :=
  xo (xo (xo (xo (.var 148) (.bin .add .W64 (uX (.var 149)) (uX (.var 149)))) (.bin .shl .W64 (uX (.var 149)) (.lit 4)))
    (uX (.var 149))) (sllvS (uX (.var 149)) (.var 113))

/-- `v2²`, the square's limb 1 (152, 153, `.LCPI648_1`'s second word 114). -/
def sq1 : Sym :=
  xo (xo (xo (xo (.bin .shl .W64 (dwS (uX (.var 153))) (.lit 3)) (.bin .add .W64 (uX (.var 153)) (uX (.var 153))))
    (.var 152)) (uX (.var 153))) (sllvS (uX (.var 153)) (.var 114))

/-- `v1² + v2²`, the square's limb 2 (150 to 153). -/
def sq2 : Sym :=
  let u := uR (xo (.var 151) (.var 153))
  xo (xo (xo (.bin .shl .W64 u (.lit 4)) (.bin .mul .W64 u (.lit 8)))
    (xo (.bin .add .W64 u u) (xo (.var 150) (.var 152)))) u

/-- The edge from `sG` back to `Ψ`'s head: the square, R9 past the next challenge. -/
def σS : List (Nat × Sym) :=
  [(115, .bin .add .W64 (.lit 24) (.var 115)), (116, .var 145), (117, .var 146), (118, .var 147), (119, sq2),
    (120, sq0), (121, sq1)]

/-- The edge from `sG` to `Φ`'s head: `Ψ`'s sum the stage's value, the sum and R9 `0`. -/
def σF : List (Nat × Sym) :=
  [(115, .lit 0), (116, .var 145), (117, .var 146), (118, .var 147), (119, .lit 0), (120, .lit 0), (121, .lit 0)]


/-- **`v`'s square**, to `Ψ`'s next step (`S0`) or, after the last, to `Φ` (`S1`): no write. -/
theorem wGS_ok : edgeOk2 σS sG hG 9 wGS.S0 [] = true ∧ sG.dirty.all (covered σS [] sG hG) = true ∧
    writesWithin wGS.S0 [] = true ∧ edgeOk2 σF sG hF 9 wGS.S1 [] = true ∧
    sG.dirty.all (covered σF [] sG hF) = true ∧ writesWithin wGS.S1 [] = true := by
  decide +kernel

/-! ## `Ψ`'s product -/

/-- Limb `j` of `g_b`, at `10080 + 8 j + 24 b(%rsp)` (`224 + 8 j` in region 8), R9 `24 b` (ghost 115). -/
def gS (j : Nat) : Sym := .loadx 8 (224 + 8 * j) (.var 115) 8

/-- `c0`'s words of `a · v`: `p2 + p1 + p0 + p12`, of the low (`cl`) or high (`ch`) words. -/
def netC0 (f : Sym → Sym → Sym) (a0 a1 a2 v0 v1 v2 : Sym) : Sym :=
  xo (f a2 v2) (xo (f a1 v1) (xo (f a0 v0) (f (xo a2 a1) (xo v2 v1))))

/-- `c1`'s: `p01 + p0 + p12`. -/
def netC1 (f : Sym → Sym → Sym) (a0 a1 a2 v0 v1 v2 : Sym) : Sym :=
  xo (f (xo a1 a0) (xo v1 v0)) (xo (f a0 v0) (f (xo a2 a1) (xo v2 v1)))

/-- `c2`'s: `p0 + p1 + p02`. -/
def netC2 (f : Sym → Sym → Sym) (a0 a1 a2 v0 v1 v2 : Sym) : Sym :=
  xo (xo (f a0 v0) (f a1 v1)) (f (xo a2 a0) (xo v2 v0))

/-- The product's words at `pG`: `c0`, `c1`'s low words (125, 126), high words (127, 128), `c2`'s (129, 130), over
`g_b`'s loads and `v`'s ghosts (120, 121, 119); `.LCPI648_0`'s words (131, 132). -/
def σG : List (Nat × Sym) :=
  let n := fun (N : (Sym → Sym → Sym) → Sym → Sym → Sym → Sym → Sym → Sym → Sym) f =>
    N f (gS 0) (gS 1) (gS 2) (.var 120) (.var 121) (.var 119)
  [(125, n netC0 cl), (126, n netC1 cl), (127, n netC0 ch), (128, n netC1 ch), (129, n netC2 cl),
    (130, n netC2 ch), (131, .load 6 0 8), (132, .load 6 8 8)]

/-- **`Ψ`'s product**: no write. -/
theorem wG_ok : edgeOk2 σG hG pG 9 wG.S0 [] = true ∧ hG.dirty.all (covered σG [] hG pG) = true ∧
    writesWithin wG.S0 [] = true := by
  decide +kernel

section
variable [Kraken.Labels] {env : Env} {a v : E} {a0 a1 a2 v0 v1 v2 : Sym}
  (h0 : a0.eval env = lw0 a) (h1 : a1.eval env = lw1 a) (h2 : a2.eval env = lw2 a)
  (k0 : v0.eval env = lw0 v) (k1 : v1.eval env = lw1 v) (k2 : v2.eval env = lw2 v)
include h0 h1 h2 k0 k1 k2

/-- **`c0` reduced** is limb 0 of `a · v`. -/
theorem net_c0 : red ((netC0 cl a0 a1 a2 v0 v1 v2).eval env) ((netC0 ch a0 a1 a2 v0 v1 v2).eval env) = lw0 (a * v) := by
  simp only [netC0, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, h0, h1, h2, k0, k1, k2]
  rw [mul_c0]
  congr 1 <;> ac_rfl

/-- **`c1` reduced** is limb 1 of `a · v`. -/
theorem net_c1 : red ((netC1 cl a0 a1 a2 v0 v1 v2).eval env) ((netC1 ch a0 a1 a2 v0 v1 v2).eval env) = lw1 (a * v) := by
  simp only [netC1, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, h0, h1, h2, k0, k1, k2]
  rw [mul_c1]
  congr 1 <;> ac_rfl

/-- **`c2` reduced** is limb 2 of `a · v`. -/
theorem net_c2 : red ((netC2 cl a0 a1 a2 v0 v1 v2).eval env) ((netC2 ch a0 a1 a2 v0 v1 v2).eval env) = lw2 (a * v) := by
  simp only [netC2, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, h0, h1, h2, k0, k1, k2]
  rw [mul_c2]
  congr 1 <;> ac_rfl

end


sym_walk wF := run code jtL cutsL hF.i hF.S

/-- `Φ`'s stage's limb `j`, `f_p`'s, at `9888 + 8 j + 24 p(%rsp)` (`32 + 8 j` in region 8), R9 `24 p`. -/
def fS (j : Nat) : Sym := .loadx 8 (32 + 8 * j) (.var 115) 8

/-- The edge from `Φ`'s head to the squarings: EBP `8`, the stage's value saved, `f_p` loaded. -/
def σT : List (Nat × Sym) :=
  [(122, .lit 8), (134, .var 116), (135, .var 117), (136, .var 118), (137, fS 0), (138, fS 1), (139, fS 2)]

/-- The stage's value's third limb at `24(%rsp)`. -/
def limF : List (Nat × Nat × Nat) := [(0, 32, 40)]

/-- **`Φ`'s stage**, to the first squaring: the stage's value saved, `f_p` loaded. -/
theorem wF_ok : edgeOk2 σT hF hS 9 wF.S0 limF = true ∧ (hF.dirty ++ limF).all (covered σT [] hF hS) = true := by
  decide +kernel

sym_walk wH := run code jtL cutsL hS.i hS.S
sym_walk wFE := run code jtL cutsL eF.i eF.S
sym_walk wFQ := run code jtL cutsL pF.i pF.S

/-! ## `Φ`'s squarings and product -/

/-- A limb's square folded, from its spread high half's fold `u` and its spread low half `lo`. -/
def sqRow (u lo : Sym) : Sym :=
  xo (xo (xo (.bin .shl .W64 u (.lit 4)) (.bin .mul .W64 u (.lit 8))) (xo (.bin .add .W64 u u) lo)) u

/-- The square of the value in ghosts 116 to 118, limb by limb as the scalar code computes it: `v0²`, `v2²`,
`v1² + v2²`. -/
def sqS0 : Sym := sqRow (uR (spHi (.var 116))) (spLo (.var 116))

def sqS1 : Sym :=
  let u := uR (spHi (.var 118))
  xo (xo (xo (.bin .shl .W64 u (.lit 4)) (spLo (.var 118))) (xo (.bin .add .W64 u u) (.bin .mul .W64 u (.lit 8)))) u

def sqS2 : Sym := sqRow (uR (xo (spHi (.var 117)) (spHi (.var 118)))) (xo (spLo (.var 117)) (spLo (.var 118)))

/-- The edge of a squaring: the square, EBP one less. -/
def σH : List (Nat × Sym) :=
  [(116, sqS0), (117, sqS1), (118, sqS2), (122, .bin .sub .W32 (.var 122) (.lit 1))]

/-- **A squaring**, to the next (`S0`) or, after the eighth, to the squarings' end (`S1`): no write. -/
theorem wH_ok : edgeOk2 σH hS hS 9 wH.S0 [] = true ∧ hS.dirty.all (covered σH [] hS hS) = true ∧
    writesWithin wH.S0 [] = true ∧ edgeOk2 σH hS eF 9 wH.S0 [] = true ∧
    hS.dirty.all (covered σH [] hS eF) = true ∧ writesWithin wH.S0 [] = true := by
  decide +kernel

/-- `c0`'s words of `f · s` as `Φ`'s code computes them: `p12 + p0 + p2 + p1`. -/
def netD0 (f : Sym → Sym → Sym) (a0 a1 a2 v0 v1 v2 : Sym) : Sym :=
  xo (xo (f (xo a2 a1) (xo v2 v1)) (f a0 v0)) (xo (f a2 v2) (f a1 v1))

/-- `c1`'s: `p12 + p0 + p01`. -/
def netD1 (f : Sym → Sym → Sym) (a0 a1 a2 v0 v1 v2 : Sym) : Sym :=
  xo (xo (f (xo a2 a1) (xo v2 v1)) (f a0 v0)) (f (xo a1 a0) (xo v0 v1))

/-- `Φ`'s product's words at `pF`, `f_p` in ghosts 137 to 139, the stage's value in 134 to 136; R9 past `f_p`. -/
def σE : List (Nat × Sym) :=
  let n := fun (N : (Sym → Sym → Sym) → Sym → Sym → Sym → Sym → Sym → Sym → Sym) f =>
    N f (.var 137) (.var 138) (.var 139) (.var 134) (.var 135) (.var 136)
  [(115, .bin .add .W64 (.lit 24) (.var 115)), (125, n netD0 cl), (126, n netD1 cl), (127, n netD0 ch),
    (128, n netD1 ch), (129, n netC2 cl), (130, n netC2 ch)]

/-- **`Φ`'s product**: no write. -/
theorem wFE_ok : edgeOk2 σE eF pF 9 wFE.S0 [] = true ∧ eF.dirty.all (covered σE [] eF pF) = true ∧
    writesWithin wFE.S0 [] = true := by
  decide +kernel

/-- `.LCPI648_0`'s lanes as `Φ`'s code loads them. -/
def tabF : List Sym := [.load 6 0 8, .load 6 8 8]

/-- `Φ`'s sum's limb `j < 2` plus the product's: the reduction of `c_j`'s words (125 + j, 127 + j) but for `z`, and
`z`. -/
def accF (j : Nat) : Sym :=
  xo (xo (xo (.var (125 + j)) (shufLaneSym tabF [shr60 (.var 127), shr60 (.var 128)] j))
      (.bin .shl .W64 (zS (.var (127 + j))) (.lit 3)))
    (xo (.var (120 + j)) (zS (.var (127 + j))))

/-- `Φ`'s sum's limb 2 plus the product's. -/
def accF2 : Sym :=
  xo (xo (xo (xo (.var 129) (.var 119)) (shufLaneSym tabF [nibS (.var 130), nibS (.var 130)] 0))
    (.bin .mul .W64 (zS (.var 130)) (.lit 8))) (zS (.var 130))

/-- The edge from `pF` back to `Φ`'s head: the sum plus `f_p` times the stage's value. -/
def σQ : List (Nat × Sym) := [(119, accF2), (120, accF 0), (121, accF 1)]

/-- `3 w`, RAX at the weight's store. -/
def w3S : Sym := .bin .add .W64 (.var 112) (.bin .mul .W64 (.var 112) (.lit 2))

/-- The edge from `pF` to the weight's store: the sum, RAX `3 w`, the weight's slot at `5248 + 24 w(%rsp)`. -/
def σW : List (Nat × Sym) :=
  [(119, accF2), (120, accF 0), (121, accF 1), (143, w3S), (144, .bin .add .W64 (.ptr 0 5256) (.bin .mul .W64 w3S
    (.lit 8)))]

/-- **`Φ`'s sum**, back to its head (`S0`) or, after the last stage, to the weight's store (`S1`): no write. -/
theorem wFQ_ok : edgeOk2 σQ pF hF 9 wFQ.S0 [] = true ∧ pF.dirty.all (covered σQ [] pF hF) = true ∧
    writesWithin wFQ.S0 [] = true ∧ edgeOk2 σW pF cW 9 wFQ.S1 [] = true ∧
    pF.dirty.all (covered σW [] pF cW) = true ∧ writesWithin wFQ.S1 [] = true := by
  decide +kernel

sym_walk wW := run code jtL cutsL cW.i cW.S

/-- The weight's slot. -/
def limW : List (Nat × Nat × Nat) := [(9, 0, 24)]

/-- **The weight's store**, to the next weight's head (`w + 1`) or the stop: the slot written, the weight's words. -/
theorem wW_ok : edgeOk2 [(112, .bin .add .W64 (.var 112) (.lit 1))] cW hO 9 wW.S0 limW = true ∧
    cW.dirty.all (covered [(112, .bin .add .W64 (.var 112) (.lit 1))] [] cW hO) = true ∧
    edgeOk2 [] cW cZ 9 wW.S0 limW = true ∧ cW.dirty.all (covered [] [] cW cZ) = true ∧
    (List.range 8).all (fun i => findWrite 9 i wW.S0.mem == some (.var 120, i) &&
      findWrite 9 (8 + i) wW.S0.mem == some (.var 121, i) && findWrite 9 (16 + i) wW.S0.mem == some (.var 119, i)) =
      true := by
  decide +kernel


section
variable [Kraken.Labels] {env : Env} {a v : E} {a0 a1 a2 v0 v1 v2 : Sym}
  (h0 : a0.eval env = lw0 a) (h1 : a1.eval env = lw1 a) (h2 : a2.eval env = lw2 a)
  (k0 : v0.eval env = lw0 v) (k1 : v1.eval env = lw1 v) (k2 : v2.eval env = lw2 v)
include h0 h1 h2 k0 k1 k2

/-- **`Φ`'s `c0` reduced** is limb 0 of `a · v`. -/
theorem net_d0 : red ((netD0 cl a0 a1 a2 v0 v1 v2).eval env) ((netD0 ch a0 a1 a2 v0 v1 v2).eval env) = lw0 (a * v) := by
  simp only [netD0, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, h0, h1, h2, k0, k1, k2]
  rw [mul_c0]
  congr 1 <;> ac_rfl

/-- **`Φ`'s `c1` reduced** is limb 1 of `a · v`. -/
theorem net_d1 : red ((netD1 cl a0 a1 a2 v0 v1 v2).eval env) ((netD1 ch a0 a1 a2 v0 v1 v2).eval env) = lw1 (a * v) := by
  simp only [netD1, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, h0, h1, h2, k0, k1, k2]
  rw [mul_c1]
  congr 1 <;> ac_rfl

end

end

end ProverAsm.Whir.X64.Ring
