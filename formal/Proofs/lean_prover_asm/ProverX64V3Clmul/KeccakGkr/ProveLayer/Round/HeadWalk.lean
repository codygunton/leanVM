module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.EndWalk
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.EndWalk
import ProverAsm.Heavy

/-!
# A round's coefficients, its walks (x86-64)

From `.L570` (`6363`), for round `i` with the claim's coordinate `r`:

- `toHA`: to `6425`, `m = φ(r) · φ²(r)`, the numerator of `r`'s inverse, its low limbs in XMM6, its high one in RDI;
- `toHB`: to the call of `F64::inv` (`6449`), with the norm `r · m` in RDI;
- `toHC`: to `6478`, `r⁻¹ = m · N(r)⁻¹`;
- `toHD`: to `.L596` (`6702`), where `r` is not zero, or `6546`: the coefficients at `1312`, `1336`, `1360`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Whir.X64.FoldRows (xo)

set_option Elab.async false

@[expose] public section

/-- The coordinate's three words, in region `2`. -/
abbrev rL : List (Sym × List Nat) := [(.load 2 0 8, [0]), (.load 2 8 8, [1]), (.load 2 16 8, [2])]

/-- The address of the coordinate of round `R14`. -/
abbrev crAl : List (Sym × Nat × Int) := [(.bin .add .W64 (.reg .r15) (tri (.reg .r14)), 2, 0)]

/-- The limbs of `φ(r)` (element `1`) and of `φ²(r)` (element `2`) from `r`'s (element `0`). -/
def frobD (i : Nat) : List Nat := match i with
  | 3 => [0] | 4 => [2] | 5 => [1, 2]
  | 6 => [0] | 7 => [1, 2] | 8 => [1]
  | i => [i]

/-- At `6425`. -/
def toHA : To where
  stop := .at 6425
  regs := [(.r12, .reg .r12), (.r13, .reg .r13), (.r15, .reg .r15), (.r14, .bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 2))), (.rbx, fL 1904)]
  words := [(0, 400, .reg .r14), (0, 112, fL 1888), (0, 120, fL 1896)]
  fr := [(112, 128), (400, 408)]
  more S := laneIs S .mm6 0 (isLimbD frobD rL [.m [1] [2]] 0) && laneIs S .mm6 1 (isLimbD frobD rL [.m [1] [2]] 1) && regIs S .rdi (isLimbD frobD rL [.m [1] [2]] 2) &&
    laneIs S .mm0 0 (· = .load 2 0 8) && laneIs S .mm1 0 (· = .load 2 16 8) && laneIs S .mm2 0 (· = .load 2 0 8) &&
    laneIs S .mm2 1 (· = .load 2 8 8) && laneIs S .mm3 1 (· = xo (.load 2 16 8) (.load 2 8 8)) && laneIs S .mm11 0 (· = .lit gSpillLo) && laneIs S .mm11 1 (· = .lit gSpillHi)

/-- `r`'s limbs (element `0`) and `m`'s (element `1`). -/
def nmL : List (Sym × List Nat) := [(.vreg .mm0 0, [0]), (.vreg .mm2 1, [1]), (.vreg .mm1 0, [2]), (.vreg .mm3 1, [1, 2]), (.vreg .mm6 0, [3]), (.vreg .mm6 1, [4]), (.reg .rdi, [5])]

/-- At the call of `F64::inv`. -/
def toHB : To where
  stop := .call ProverX64V3Clmul.Field.F64Inv.entryLabel 6450
  rsp := 8
  regs := [(.r12, .reg .r12), (.r13, .reg .r13), (.r14, .reg .r14), (.r15, .reg .r15), (.rbx, .reg .rbx)]
  words := [(0, 752, .vreg .mm6 0), (0, 760, .vreg .mm6 1), (0, 496, .reg .rdi), (0, 504, .lit 0)]
  fr := [(8, 16), (496, 512), (752, 768)]
  more S := regIs S .rdi (isLimb nmL [.m [0] [1]] 0)

/-- `m` (element `0`) and the scalar `N(r)⁻¹` (element `1`). -/
def ivL : List (Sym × List Nat) := [(fL 736, [0]), (fL 744, [1]), (fL 480, [2]), (fL 488, []), (.reg .rax, [3])]

/-- The scalar has one limb. -/
def ivD (i : Nat) : List Nat := if i = 4 ∨ i = 5 then [] else [i]

/-- At `6478`. -/
def toHC : To where
  stop := .at 6478
  regs := [(.r12, .reg .r12), (.r13, .reg .r13), (.r15, .reg .r15), (.rbx, .reg .rbx), (.rcx, .bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r14) (.lit 8)))]
  more S := laneIs S .mm1 0 (isLimbD ivD ivL [.m [0] [1]] 0) && laneIs S .mm1 1 (isLimbD ivD ivL [.m [0] [1]] 1) && regIs S .rsi (isLimbD ivD ivL [.m [0] [1]] 2) &&
    laneIs S .mm8 0 (· = .lit gSpillLo) && laneIs S .mm8 1 (· = .lit gSpillHi)

/-- The inverse (element `0`), the value (`1`), the values at `0` (`2`) and infinity (`3`). -/
def cfL : List (Sym × List Nat) := [(.vreg .mm1 0, [0]), (.vreg .mm1 1, [1]), (.reg .rsi, [2])] ++ [(fL 96, [3]), (fL 104, [4]), (.reg .rbx, [5])] ++ splL 2 192 512 ++ splL 3 256 352

/-- The code's test that the coordinate is zero. -/
abbrev crC : SBool := .not (.cmp .eq .W64 (.bin .or .W64 (.bin .or .W64 (.load 2 8 8) (.load 2 0 8)) (.load 2 16 8)) (.lit 0))

/-- The next round. -/
abbrev nxR : Sym := .bin .add .W64 (.load 0 400 8) (.lit 1)

/-- At `6702` where the coordinate is not zero (`nz`), or at `6546`. -/
def toHD (nz : Bool) : To where
  stop := .at (if nz then 6702 else 6546)
  regs := [(.r12, .reg .r12), (.r13, .reg .r13), (.r15, .reg .r15), (.r14, nxR)]
  words := [(0, 112, .bin .add .W64 nxR (.bin .mul .W64 nxR (.lit 2)))]
  fr := [(112, 120), (1328, 1400)]
  conds := [(crC, nz)]
  more S := splIs S cfL [.s [2]] 1312 1328 && splIs S cfL [.m [1, 2] [0], .s [3]] 1336 1352 && splIs S cfL [.s [3]] 1360 1376

end

public section

/-- The walk ends there. -/
theorem haRun : ∃ lv, run code jumpTargets [6425] 6363 (arS [24] [] crAl [] [litR .mm11]) = some lv ∧ lv.all (fun lf ↦ [toHA].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
/-- The walk ends there. -/
theorem hbRun : ∃ lv, run code jumpTargets [] 6425 (arS [] [] [] [.mm0, .mm1, .mm2, .mm3, .mm6] [litR .mm11]) = some lv ∧ lv.all (fun lf ↦ [toHB].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
/-- The walk ends there. -/
theorem hcRun : ∃ lv, run code jumpTargets [6478] 6450 (arS [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toHC].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
/-- The walk ends there. -/
theorem hdRun : ∃ lv, run code jumpTargets [6546, 6702] 6478 (arS [24] [] [(.reg .rcx, 2, 0)] [.mm1] [litR .mm8]) = some lv ∧ lv.all (fun lf ↦ [toHD true, toHD false].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

end

#guard_axioms haRun
#guard_axioms hbRun
#guard_axioms hcRun
#guard_axioms hdRun

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
