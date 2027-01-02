module

public import ProverAsm.Bus.X64.Table.Prove.Step
public import ProverAsm.Bus.X64.Table.Prove.Mix.PolyWalks
import all ProverAsm.Bus.X64.Table.Prove.Mix.PolyWalks
import ProverAsm.Heavy

/-!
# The coefficients of a round's polynomial: what the walks' states are

`pr0`, `pr1`, `pr2`: the limbs of a product. `mixOk` and the others say what each walk leaves, `mix_ok` and the others decide it.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Mix

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit ProverAsm.FieldE
open ProverX64V3Clmul.Field.Powers (xr cl tableLanes gSpillLo gSpillHi lo64 hi64)

set_option Elab.async false

@[expose] public section

/-- The limbs of the product of `a` and `b`, as the code has them. -/
def pr0 (a b : Nat → Sym) : Sym := rdA (m0 .clmul a b) (m0 .clmulhi a b) (spX (m0 .clmulhi a b) (m1 .clmulhi a b) 0)
def pr1 (a b : Nat → Sym) : Sym := rdA (m1 .clmul a b) (m1 .clmulhi a b) (spX (m0 .clmulhi a b) (m1 .clmulhi a b) 1)
def pr2 (a b : Nat → Sym) : Sym := rdB (m2 .clmul a b) (m2 .clmulhi a b) (tqX (m2 .clmulhi a b))
/-- The first limb, by general registers. -/
def prN (a b : Nat → Sym) : Sym := rdB (m0 .clmul a b) (m0 .clmulhi a b) (spX (m0 .clmulhi a b) (m0 .clmulhi a b) 0)
/-- The limbs of the product of `a` and the word `k`. -/
def ba0 (a : Nat → Sym) (k : Sym) : Sym := rdA (cl .clmul (a 0) k) (cl .clmulhi (a 0) k) (spX (cl .clmulhi (a 0) k) (cl .clmulhi (a 1) k) 0)
def ba1 (a : Nat → Sym) (k : Sym) : Sym := rdA (cl .clmul (a 1) k) (cl .clmulhi (a 1) k) (spX (cl .clmulhi (a 0) k) (cl .clmulhi (a 1) k) 1)
def ba2 (a : Nat → Sym) (k : Sym) : Sym := rdB (cl .clmul (a 2) k) (cl .clmulhi (a 2) k) (tqX (cl .clmulhi (a 2) k))

/-- An element by its limbs. -/
def l3 (a b c : Sym) : Nat → Sym := fun j ↦ [a, b, c].getD j (.lit 0)

/-- The depth of the comparisons. -/
abbrev dp : Nat := 40

def mixOk (S : SState) : Bool := QuietAt S 8 [(2048, 2064), (2080, 2096), (1296, 1304)] && regX dp S .r13 (pr2 (el 40) (el 43)) && twoX dp S .mm15 (xr (pr0 (el 40) (el 43)) (.var 46)) (xr (pr1 (el 40) (el 43)) (.var 47)) &&
  twoX dp S .mm9 (.var 52) (xr (xr (.var 50) (.lit 1)) (.var 51)) && twoX dp S .mm0 (.var 52) (.lit 0) && twoX dp S .mm10 (.lit gSpillLo) (.lit gSpillHi) && regX dp S .r14 (xr (.var 50) (.lit 1)) && decide (S.reg .r15 = some (.var 50)) &&
  decide (S.reg .r12 = some (.var 51)) && decide (S.reg .rdx = some (.var 52)) && wordX dp mixT S 2048 (.var 42) && wordX dp mixT S 2056 (xr (.var 40) (.var 41)) && wordX dp mixT S 2080 (xr (.var 40) (.var 42)) &&
  wordX dp mixT S 2088 (xr (.var 41) (.var 42)) && wordX dp mixT S 1296 (.var 20)

/-- **The coefficients at the call that sends the first one.** `e` is the factor, `A` the claim's part, `s` and `p` the sums, `q` the other value of the linear part. -/
def sentOk (A : Cut2) (S : SState) (h0 h1 h2 : Nat → Sym) : Bool := decide (S.reg .rbp = some (.var 18)) && decide (S.reg .rdi = some (.var 19)) && decide (S.reg .rsi = some (.ptr 0 1544)) &&
  wordX dp A S 1984 (h0 0) && wordX dp A S 1992 (h0 1) && wordX dp A S 2016 (h0 2) && wordX dp A S 1536 (h0 0) && wordX dp A S 1544 (h0 1) && wordX dp A S 1552 (h0 2) &&
  wordX dp A S 2400 (h1 0) && wordX dp A S 2408 (h1 1) && wordX dp A S 2432 (h1 2) &&
  wordX dp A S 2336 (h2 0) && wordX dp A S 2344 (h2 1) && wordX dp A S 2368 (h2 2) && wordX dp A S 1584 (h2 0) && wordX dp A S 1592 (h2 1) && wordX dp A S 1600 (h2 2) &&
  wordX dp A S 2304 (.var 66) && wordX dp A S 1608 (.var 64) && wordX dp A S 1616 (.var 65) && wordX dp A S 1624 (.var 66)

/-- The sum of elements, by limbs. -/
def addE (a b : Nat → Sym) : Nat → Sym := fun j ↦ xr (a j) (b j)
/-- The product of elements, by limbs. -/
def mulE (a b : Nat → Sym) : Nat → Sym := l3 (pr0 a b) (pr1 a b) (pr2 a b)

abbrev e0 : Nat → Sym := l3 (.var 50) (.var 51) (.lit 0)
abbrev A0 : Nat → Sym := l3 (.var 56) (.var 57) (xr (.var 58) (.var 48))
abbrev pV : Nat → Sym := el 60
abbrev sV : Nat → Sym := el 64
abbrev clV : Nat → Sym := el 46
/-- The sum of the linear part's two values and the quadratic part. -/
abbrev hs (e a b : Nat → Sym) : Nat → Sym := addE (mulE e sV) (addE a b)

/-- The ranges of the frame that the coefficients take. -/
abbrev sentL : List (Nat × Nat) := [(1984, 2000), (1536, 1632), (2016, 2024), (2400, 2416), (2432, 2440), (2336, 2352), (2368, 2376), (2304, 2312), (96, 112), (32, 48)]

def zeroOk (S : SState) : Bool := QuietAt S 0 sentL && decide (S.reg .r15 = some (.var 53)) && decide (S.reg .r12 = some (.var 51)) && decide (S.reg .rbx = some (.lit 0)) && decide (S.reg .r14 = some (.var 19)) && sentOk zeroT S (mulE e0 A0) (addE clV (hs e0 A0 pV)) (addE sV (hs e0 A0 pV))

def normOk (S : SState) : Bool := QuietAt S 8 [(32, 48), (224, 240), (96, 112), (352, 368)] && decide (S.reg .r15 = some (.var 50)) && decide (S.reg .r12 = some (.var 51)) && decide (S.reg .rbx = some (.var 52)) &&
  decide (S.reg .r14 = some (.var 53)) && decide (S.reg .r13 = some (.var 58)) &&
  (let a := l3 (.var 50) (.var 52) (xr (.var 51) (.var 52)); let b := l3 (.var 50) (xr (.var 51) (.var 52)) (.var 51); twoX dp S .mm6 (pr0 a b) (pr1 a b) && regX dp S .rsi (pr2 a b)) &&
  twoX dp S .mm1 (.var 50) (.lit 0) && twoX dp S .mm2 (.var 50) (.var 51) && twoX dp S .mm0 (.var 52) (.lit 0) && twoX dp S .mm3 (xr (.var 50) (.var 52)) (xr (.var 51) (.var 52)) && twoX dp S .mm10 (.lit gSpillLo) (.lit gSpillHi) &&
  wordX dp normT S 32 (.var 56) && wordX dp normT S 40 (.var 57) && wordX dp normT S 224 (.var 52) && wordX dp normT S 232 (xr (.var 53) (.var 51)) && wordX dp normT S 96 (.var 51) && wordX dp normT S 104 (.lit 0) &&
  wordX dp normT S 352 (.var 52) && wordX dp normT S 360 (.var 52)

def conjOk (S : SState) : Bool := QuietAt S 0 [(1120, 1136), (160, 176)] && regX dp S .rdi (prN (el 50) (el 70)) && decide (S.reg .r15 = some (.var 50)) && decide (S.reg .r12 = some (.var 51)) && decide (S.reg .rbx = some (.var 52)) &&
  decide (S.reg .r14 = some (.var 53)) && decide (S.reg .r13 = some (.var 58)) && wordX dp conjT S 160 (.var 70) && wordX dp conjT S 168 (.var 71) && wordX dp conjT S 1120 (.var 72) && wordX dp conjT S 1128 (.lit 0)

def backOk (S : SState) : Bool := QuietAt S 8 [] && decide (S.reg .r15 = some (.var 50)) && decide (S.reg .r12 = some (.var 51)) && decide (S.reg .rbx = some (.var 52)) &&
  decide (S.reg .r14 = some (.var 53)) && decide (S.reg .r13 = some (.var 58)) && twoX dp S .mm6 (ba0 (el 70) (.var 73)) (ba1 (el 70) (.var 73)) && regX dp S .rsi (ba2 (el 70) (.var 73)) && twoX dp S .mm8 (.lit gSpillLo) (.lit gSpillHi)

/-- The factor, where `zeta[m]` is not zero. -/
abbrev e1 : Nat → Sym := l3 (.var 53) (.var 51) (.var 52)

def prodOk (S : SState) : Bool := QuietAt S 8 [(96, 112)] && decide (S.reg .r15 = some (.var 50)) && decide (S.reg .r12 = some (.var 51)) && decide (S.reg .rbx = some (.var 52)) &&
  decide (S.reg .r14 = some (.var 53)) && decide (S.reg .rsi = some (.var 76)) && decide (S.reg .r10 = some (.var 48)) && twoX dp S .mm6 (.var 74) (.var 75) && twoX dp S .mm15 (.var 60) (.var 61) && twoX dp S .mm14 (.var 62) (.var 66) &&
  twoX dp S .mm0 (xr (.var 53) (.var 52)) (xr (.var 51) (.var 52)) && twoX dp S .mm1 (.var 52) (xr (.var 53) (.var 51)) && wordX dp prodT S 96 (.var 53) && wordX dp prodT S 104 (.var 51) &&
  twoX dp S .mm7 (xr (.var 56) (pr0 e1 pV)) (xr (.var 57) (pr1 e1 pV)) && regX dp S .r13 (xr (xr (.var 58) (.var 48)) (pr2 e1 pV))

/-- The parts of the product `e * p`, summed. -/
def partOk (S : SState) : Bool := match S.vreg .mm2, S.vreg .mm3, S.vreg .mm4, S.vreg .mm5, S.reg .r11, S.reg .rax, S.reg .rcx, S.reg .rdx with
  | some a, some b, some c, some d, some x, some y, some z, some w =>
    (List.range 8).all (fun j ↦ decide (j < 2) || ([a, b, c, d].all fun l ↦ match vlaneAt l j with | .lit 0 => true | _ => false)) &&
    xeq dp (xr (xr (vlaneAt a 0) (vlaneAt b 0)) (xr (vlaneAt c 0) (vlaneAt d 0))) (pr0 e1 pV) && xeq dp (xr (xr (vlaneAt a 1) (vlaneAt b 1)) (xr (vlaneAt c 1) (vlaneAt d 1))) (pr1 e1 pV) && xeq dp (xr (xr x y) (xr z w)) (pr2 e1 pV)
  | _, _, _, _, _, _, _, _ => false

/-- The product `e * p`, from its parts. -/
abbrev pe : Nat → Sym := l3 (xr (xr (.var 80) (.var 82)) (xr (.var 84) (.var 86))) (xr (xr (.var 81) (.var 83)) (xr (.var 85) (.var 87))) (xr (xr (.var 88) (.var 89)) (xr (.var 90) (.var 91)))

def quotOk (S : SState) : Bool := QuietAt S 0 sentL && decide (S.reg .r15 = some (.var 50)) && decide (S.reg .r12 = some (.var 51)) && decide (S.reg .rbx = some (.var 52)) && decide (S.reg .r14 = some (.var 19)) &&
  (let b := mulE (el 77) (el 74); sentOk quotT S pe (addE clV (hs e1 pV b)) (addE sV (hs e1 pV b)))

end

public section

theorem mix_ok : mixOk wMix.S1 = true := by decide +kernel
theorem zero_ok : zeroOk wZero.S0 = true := by decide +kernel
theorem norm_ok : normOk wNorm.S0 = true := by decide +kernel
theorem conj_ok : conjOk wConj.S0 = true := by decide +kernel
theorem back_ok : backOk wBack.S0 = true := by decide +kernel
theorem prod_ok : prodOk wProd.S0 = true := by decide +kernel
theorem part_ok : partOk wProd.S0 = true := by decide +kernel
theorem quot_ok : quotOk wQuot.S0 = true := by decide +kernel

end

end ProverAsm.Bus.X64.Table.Prove.Mix
