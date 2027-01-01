module

public import ProverX64V3Clmul.Field.Powers.Exec
public import ProverX64V3Clmul.KeccakGkr.Layer.Bind.Contract
public meta import ProverX64V3Clmul.KeccakGkr.Layer.Bind.Contract
public import ProverX64V3Clmul.Pool.Basic
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import Elf.X64.Sym.Tactic
public meta import Elf.X64.Sym.Tactic
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverBind
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverBind
public meta import ProverX64V3Clmul.Field.Powers.Exec
public meta import ProverX64V3Clmul.Pool.Basic

/-!
# `bind`'s `poly_eval`, symbolically

`b5` (`.LBB241_3`) is `poly_eval(coeffs, r)` inlined: `acc = 0`, then three times
`acc = acc * r + coeffs[k]`, `k = 2, 1, 0`, with `F192`'s product inlined (`mul_unreduced`: six
carry-less products; `reduce`: `G_SPILL`'s lookup by `vpshufb`); it stores `acc` at `value` (R15),
then loads the point's length into R15 and compares it with its capacity (the push's `grow_one`
check). Each of its six parts runs once in the symbolic executor, from a state whose vector
registers are their own lanes (`own`), so that each part's results are small:

- `q1` (directives `0` to `21`): the challenge `r`'s limbs and their sums in XMM1, XMM4, XMM2,
  XMM0, and the products of the zero accumulator (`zeroish`);
- `q2` (`22` to `46`), from zero products: `acc = coeffs[2]` in XMM5 (limbs 0, 1) and RDX (limb 2),
  `G_SPILL` in XMM3;
- `q3`, `q5` (`47` to `64`, `89` to `106`): the products of `acc` and `r`, the unreduced
  coefficients `d0`, `d1`, `d2` (`d0S`, `d1S`, `d2S`: low and high words) in XMM7, XMM6, XMM5
  (`q3`), XMM2, XMM0, XMM1 (`q5`);
- `q4`, `q6` (`65` to `88`, `107` to `135`): their reduction plus `coeffs[1]`, `coeffs[0]`; `q6`
  stores `acc` at `value` and ends with the length check.

The regions: 0 the challenge (R14), 1 the coefficients (R12), 2 `value` (R15), 3 the point's `Vec`
(RBX), 4 `G_SPILL` (`.LCPI241_0`, 16-aligned).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Bind

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.ProverBind
open ProverX64V3Clmul.Pool (slice)
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi tableLanes zS xr cl)

@[expose] public section

/-- A vector register's own lanes. -/
def own (r : RegMm) : RegMm × List Sym := (r, [.vreg r 0, .vreg r 1])

/-- The registers that hold `r`'s limbs and their sums. -/
def rRegs : List RegMm := [.mm0, .mm1, .mm2, .mm4]

/-- Two zero lanes. -/
def zero2 : List Sym := [.lit 0, .lit 0]

/-- A part's state: the five regions, `G_SPILL`'s words, the vector registers `vr`. -/
def polyS (vr : List (RegMm × List Sym)) : SState :=
  { init [24, 72, 24, 24, 16] [] [(tabLabel, 4)] [alignFact 4 16]
      [(.reg .r14, 0, 0), (.reg .r12, 1, 0), (.reg .r15, 2, 0), (.reg .rbx, 3, 0)] with
    known := [⟨4, 0, 8, .lit gSpillLo⟩, ⟨4, 8, 8, .lit gSpillHi⟩], roRegions := [0, 1, 3, 4],
    vregs := vr }

def s1 : SState := polyS []
def s2 : SState := polyS ([(.mm9, zero2), (.mm3, zero2), (.mm5, zero2)] ++ rRegs.map own)
def s3 : SState := polyS ((.mm3, tableLanes) :: own .mm5 :: rRegs.map own)
def s4 : SState := polyS ([(.mm3, tableLanes), own .mm7, own .mm6, own .mm5] ++ rRegs.map own)
def s5 : SState := polyS ((.mm3, tableLanes) :: own .mm5 :: rRegs.map own)
def s6 : SState := polyS [(.mm3, tableLanes), own .mm2, own .mm0, own .mm1]

end

set_option Elab.async false

sym_part q1 := exec (slice b5 0 22) s1
sym_part q2 := exec (slice b5 22 25) s2
sym_part q3 := exec (slice b5 47 18) s3
sym_part q4 := exec (slice b5 65 24) s4
sym_part q5 := exec (slice b5 89 18) s5
sym_part q6 := exec (slice b5 107 29) s6

@[expose] public section

/-! ## The terms -/

def vr (r : RegMm) (j : Nat) : Sym := .vreg r j

/-- A word of the challenge, region 0. -/
def rL (o : Nat) : Sym := .load 0 o 8

/-- A word of the coefficients, region 1. -/
def cL (o : Nat) : Sym := .load 1 o 8

/-- `q3`'s and `q5`'s products, `acc` in XMM5 (limbs 0, 1) and RDX (limb 2), `r` in XMM1, XMM4,
XMM2, XMM0, in `q3`'s order: `d0`'s word (`op` low or high), `d1`'s, `d2`'s. -/
def d0S (op : BinOp) : Sym :=
  xr (xr (xr (cl op (xr (.reg .rdx) (vr .mm5 1)) (vr .mm4 1)) (cl op (vr .mm5 0) (vr .mm1 0)))
    (cl op (vr .mm5 1) (vr .mm1 1))) (cl op (.reg .rdx) (vr .mm2 0))
def d1S (op : BinOp) : Sym :=
  xr (xr (cl op (xr (.reg .rdx) (vr .mm5 1)) (vr .mm4 1)) (cl op (vr .mm5 0) (vr .mm1 0)))
    (cl op (xr (vr .mm5 0) (vr .mm5 1)) (vr .mm0 1))
def d2S (op : BinOp) : Sym :=
  xr (cl op (xr (.reg .rdx) (vr .mm5 0)) (vr .mm4 0))
    (xr (cl op (vr .mm5 0) (vr .mm1 0)) (cl op (vr .mm5 1) (vr .mm1 1)))

/-- `q5`'s, in its order. -/
def e0S (op : BinOp) : Sym :=
  xr (cl op (.reg .rdx) (vr .mm2 0)) (xr (cl op (vr .mm5 1) (vr .mm1 1))
    (xr (cl op (vr .mm5 0) (vr .mm1 0)) (cl op (xr (.reg .rdx) (vr .mm5 1)) (vr .mm4 1))))
def e1S (op : BinOp) : Sym :=
  xr (cl op (xr (vr .mm5 0) (vr .mm5 1)) (vr .mm0 1))
    (xr (cl op (vr .mm5 0) (vr .mm1 0)) (cl op (xr (.reg .rdx) (vr .mm5 1)) (vr .mm4 1)))
def e2S (op : BinOp) : Sym :=
  xr (xr (cl op (vr .mm5 0) (vr .mm1 0)) (cl op (vr .mm5 1) (vr .mm1 1)))
    (cl op (xr (.reg .rdx) (vr .mm5 0)) (vr .mm4 0))

/-- The lookup of the top nibbles of `h0`, `h1` in `G_SPILL`, lane `j`. -/
def spS (h0 h1 : Sym) (j : Nat) : Sym :=
  shufLaneSym tableLanes [.bin .shr .W64 h0 (.lit 60), .bin .shr .W64 h1 (.lit 60)] j

/-- `vpshufd $238` of the top nibbles of `h`'s lane pair: `h`'s nibble in both halves. -/
def maskS (h : Sym) : Sym := .bin .or .W64 (.un .trunc .W32 (.bin .shr .W64 h (.lit 60)))
  (.bin .shl .W64 (.bin .shr .W64 (.bin .shr .W64 h (.lit 60)) (.lit 32)) (.lit 32))

/-- The lookup of `h`'s top nibble, `d2`'s reduction. -/
def tqS (h : Sym) : Sym := shufLaneSym tableLanes [maskS h, maskS h] 0

/-- `q4`'s reduced word of `d0` (`lo`, `hi`, the lookup `s`) plus the coefficient `c`. -/
def red4 (lo hi s c : Sym) : Sym :=
  xr (xr (xr (.bin .shl .W64 (zS hi) (.lit 3)) (xr lo s)) c) (zS hi)

/-- `q6`'s. -/
def red6 (lo hi s c : Sym) : Sym :=
  xr (xr (xr (xr lo s) (.bin .shl .W64 (zS hi) (.lit 3))) c) (zS hi)

/-- `d2`'s reduced word plus the coefficient `c`. -/
def red2 (lo hi c : Sym) : Sym :=
  xr (xr (tqS hi) (zS hi)) (xr (xr lo c) (.bin .mul .W64 (zS hi) (.lit 8)))

/-- A term whose every carry-less product has a zero factor: its value is zero. -/
def zeroish : Sym → Bool
  | .lit 0 => true
  | .bin .xor .W64 a b => zeroish a && zeroish b
  | .bin .clmul .W64 (.lit 0) _ => true
  | .bin .clmulhi .W64 (.lit 0) _ => true
  | _ => false

end

/-! ## The parts' results -/

public section

theorem q1_exit : q1.exit = .fall := by decide +kernel
theorem q1_out : q1.out.mem = [] ∧ q1.out.reg .rsp = some (.reg .rsp) ∧
    q1.out.vreg .mm1 = some [rL 0, rL 8] ∧ q1.out.vreg .mm4 = some [xr (rL 16) (rL 0), xr (rL 16) (rL 8)] ∧
    q1.out.vreg .mm2 = some [rL 16, xr (rL 8) (rL 0)] ∧ q1.out.vreg .mm0 = some [.lit 0, xr (rL 8) (rL 0)] ∧
    ((q1.out.vreg .mm9).getD []).all zeroish = true ∧ ((q1.out.vreg .mm3).getD []).all zeroish = true ∧
    ((q1.out.vreg .mm5).getD []).all zeroish = true ∧ (q1.out.vreg .mm9).map List.length = some 2 ∧
    (q1.out.vreg .mm3).map List.length = some 2 ∧ (q1.out.vreg .mm5).map List.length = some 2 := by
  decide +kernel

theorem q2_exit : q2.exit = .fall := by decide +kernel
theorem q2_out : q2.out.mem = [] ∧ q2.out.vreg .mm3 = some tableLanes ∧
    q2.out.vreg .mm5 = some [xr (.lit 0) (cL 48), xr (.lit 0) (cL 56)] ∧
    q2.out.reg .rdx = some (xr (.lit 0) (xr (.lit 0) (cL 64))) ∧
    (∀ r ∈ rRegs, q2.out.vreg r = some [vr r 0, vr r 1]) := by decide +kernel

theorem q3_exit : q3.exit = .fall := by decide +kernel
theorem q3_out : q3.out.mem = [] ∧ q3.out.vreg .mm3 = some tableLanes ∧
    q3.out.vreg .mm7 = some [d0S .clmul, d0S .clmulhi] ∧
    q3.out.vreg .mm6 = some [d1S .clmul, d1S .clmulhi] ∧
    q3.out.vreg .mm5 = some [d2S .clmul, d2S .clmulhi] ∧
    (∀ r ∈ rRegs, q3.out.vreg r = some [vr r 0, vr r 1]) := by decide +kernel

theorem q4_exit : q4.exit = .fall := by decide +kernel
theorem q4_out : q4.out.mem = [] ∧ q4.out.vreg .mm3 = some tableLanes ∧
    q4.out.vreg .mm5 = some [red4 (vr .mm7 0) (vr .mm7 1) (spS (vr .mm7 1) (vr .mm6 1) 0) (cL 24),
      red4 (vr .mm6 0) (vr .mm6 1) (spS (vr .mm7 1) (vr .mm6 1) 1) (cL 32)] ∧
    q4.out.reg .rdx = some (red2 (vr .mm5 0) (vr .mm5 1) (cL 40)) ∧
    (∀ r ∈ rRegs, q4.out.vreg r = some [vr r 0, vr r 1]) := by decide +kernel

theorem q5_exit : q5.exit = .fall := by decide +kernel
theorem q5_out : q5.out.mem = [] ∧ q5.out.vreg .mm3 = some tableLanes ∧
    q5.out.vreg .mm2 = some [e0S .clmul, e0S .clmulhi] ∧
    q5.out.vreg .mm0 = some [e1S .clmul, e1S .clmulhi] ∧
    q5.out.vreg .mm1 = some [e2S .clmul, e2S .clmulhi] := by decide +kernel

theorem q6_exit : q6.exit = .cond (.cmp .eq .W64 (.load 3 16 8) (.load 3 0 8)) label_4 := by
  decide +kernel
theorem q6_out : q6.out.reg .r15 = some (.load 3 16 8) ∧
    q6.out.mem = [⟨2, 16, 8, red2 (vr .mm1 0) (vr .mm1 1) (cL 16)⟩,
      ⟨2, 8, 8, red6 (vr .mm0 0) (vr .mm0 1) (spS (vr .mm2 1) (vr .mm0 1) 1) (cL 8)⟩,
      ⟨2, 0, 8, red6 (vr .mm2 0) (vr .mm2 1) (spS (vr .mm2 1) (vr .mm0 1) 0) (cL 0)⟩] := by
  decide +kernel

/-- The registers every part keeps. -/
abbrev keptRegs : List Reg64 := [.rsp, .rbx, .rbp, .r12, .r13, .r14]

theorem q1_keep : ∀ r ∈ keptRegs, q1.out.reg r = some (.reg r) := by decide +kernel
theorem q1_r15 : q1.out.reg .r15 = some (.reg .r15) ∧ q2.out.reg .r15 = some (.reg .r15) ∧
    q3.out.reg .r15 = some (.reg .r15) ∧ q4.out.reg .r15 = some (.reg .r15) ∧
    q5.out.reg .r15 = some (.reg .r15) := by decide +kernel
theorem q2_keep : ∀ r ∈ keptRegs, q2.out.reg r = some (.reg r) := by decide +kernel
theorem q3_keep : ∀ r ∈ keptRegs, q3.out.reg r = some (.reg r) := by decide +kernel
theorem q4_keep : ∀ r ∈ keptRegs, q4.out.reg r = some (.reg r) := by decide +kernel
theorem q5_keep : ∀ r ∈ keptRegs, q5.out.reg r = some (.reg r) := by decide +kernel
theorem q6_keep : ∀ r ∈ keptRegs, q6.out.reg r = some (.reg r) := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.Layer.Bind
