module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FirstEvalWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ProdWalk
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FirstEvalWalk
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ProdWalk
import ProverAsm.Heavy

/-!
# From the first table's sums to round `4`: the walks (x86-64)

- `vaRunN`, `vaRunQ`: from `5878` to the free of the tasks' weights, as `paRunN` and `paRunQ` after a fold;
- `vbRun`, `vcRun`: to the free of the products' powers, and to the allocation of the list of challenges;
- `vdRun`: the scratch's second buffer is read, and the values go where the rounds have them (`6060`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ToRound
open ProverX64V3Clmul.Runtime (wroteAt)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer

set_option Elab.async false

@[expose] public section

/-- The ranges that the walk to the free writes. -/
abbrev vaF : List (Nat × Nat) := [(48, 64), (208, 224), (272, 288), (624, 640), (944, 960), (720, 724)]

/-- At the free, `g` rows in a task. -/
def toVN : List To := [{ stop := .at 6022, conds := [(noE 1248, true)], fr := vaF },
  { stop := .call "free" 6022
    rsp := 8
    regs := [(.rdi, fL 1256), (.rbx, fL 1216), (.r15, .reg .r15)]
    words := [(0, 208, .vreg .mm4 0), (0, 216, .vreg .mm4 1), (0, 272, .vreg .mm5 0), (0, 280, .vreg .mm5 1), (0, 48, fL 1216), (0, 56, fL 448)]
    fr := vaF
    more S := wroteAt 0 720 4 (flS (fL 448) 0) S.mem }]

/-- The leaves: the eight values, and the coordinate (`8`) in region `3`. -/
def vaL : List (Sym × List Nat) := ((List.range 8).flatMap fun q ↦ [(.vreg (fvV q) 0, [3 * q]), (.vreg (fvV q) 1, [3 * q + 1]), (fvH 8 q, [3 * q + 2])]) ++ (List.range 3).map fun t ↦ (.load 3 (8 * t) 8, [24 + t])

/-- At the free, where a task has four rows. -/
def toVQ : List To := [{ stop := .at 10672, conds := [(noE 1056, true)], fr := vaF ++ [(656, 672), (688, 696), (912, 928), (800, 816), (248, 256), (880, 896)] },
  { stop := .at 6022, conds := [(.not (noE 1248), false)], fr := vaF ++ [(656, 672), (688, 696), (912, 928), (800, 816), (248, 256), (880, 896)] },
  { stop := .call "free" 6022
    rsp := 8
    regs := [(.rdi, fL 1256), (.rbx, fL 1216), (.r13, fL 416), (.r12, .reg .r12), (.r15, .reg .r15)]
    words := [(0, 688, .reg .r13), (0, 248, .reg .r11), (0, 656, .vreg .mm6 0), (0, 664, .vreg .mm6 1), (0, 912, .vreg .mm7 0), (0, 920, .vreg .mm7 1), (0, 800, .vreg .mm8 0), (0, 808, .vreg .mm8 1),
      (0, 880, .vreg .mm9 0), (0, 888, .vreg .mm9 1), (0, 624, .vreg .mm4 0), (0, 632, .vreg .mm4 1), (0, 944, .vreg .mm5 0), (0, 952, .vreg .mm5 1)]
    fr := vaF ++ [(656, 672), (688, 696), (912, 928), (800, 816), (248, 256), (880, 896)]
    more S := wroteAt 0 720 4 (flS (fL 448) 1) S.mem && splIs S vaL [.s [0], .m [8] [0, 2]] 192 32 && splIs S vaL [.s [1], .m [8] [1, 3]] 256 40 }]

/-- The start of that walk. -/
def vaS (r : List Nat) (al : List (Sym × Nat × Int)) (g : Nat) : SState := sS [.got "free", .red] [] r [] al ((List.range 8).map fvV) [] [⟨0, 1136, 8, .lit g⟩] []

/-- At the next free, and at the allocation. -/
def toVB : To := { stop := .call "free" 6026, rsp := 8, regs := (.rdi, fL 432) :: keepRs [.rbx, .r12, .r13, .r15] }
def toVC : To := { stop := .call "malloc" 6030, rsp := 8, regs := (.rdi, .lit 48) :: keepRs [.rbx, .r12, .r13, .r15], words := [(0, 1800, .lit 2), (0, 1832, .lit 0)], fr := [(1800, 1808), (1832, 1840)] }

/-- After the allocation: refused, or at the first round. -/
def toVD : List To := [{ stop := .at 10617, conds := [(.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0), true)] },
  { stop := .at 6060
    regs := [(.rax, fL 816), (.rcx, fL 1040), (.r9, fL 232), (.r11, fL 800), (.rsi, .lit 4)] ++ keepRs [.rbx, .r12, .r13, .r15]
    words := [(0, 368, fL 40), (0, 528, fL 32), (0, 1424, .bin .shr .W64 (.bin .mulhi .W64 (.lit 7870610804782742023) (.load 1 40 8)) (.lit 11)), (0, 176, .load 1 40 8), (0, 80, .load 1 32 8), (0, 712, .lit 0), (0, 704, .reg .rax), (0, 696, .lit 2)]
    fr := [(984, 992), (368, 376), (528, 536), (1424, 1432), (176, 184), (80, 88), (696, 720)]
    more S := [(RegMm.mm0, 608), (.mm1, 640), (.mm2, 928), (.mm3, 896), (.mm4, 784), (.mm5, 864)].all fun p ↦ laneIs S p.1 0 (· = fL p.2) && laneIs S p.1 1 (· = fL (p.2 + 8)) }]

end

public section

theorem vaRunN : ∃ lv, run code jumpTargets [6022] 5878 (vaS [] [] 2) = some lv ∧ lv.all (fun lf ↦ toVN.any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem vaRunQ : ∃ lv, run code jumpTargets [6022, 10672] 5878 (vaS [24] [(.reg .r15, 3, -120)] 4) = some lv ∧ lv.all (fun lf ↦ toVQ.any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem vbRun : ∃ lv, run code jumpTargets [] 6022 (sS [.got "free"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toVB].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem vcRun : ∃ lv, run code jumpTargets [] 6026 (sS [.got "malloc"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toVC].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem vdRun : ∃ lv, run code jumpTargets [6060, 10617] 6030 (sS [] [] [48] [] [(fL 1824, 1, 0)] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ toVD.any (·.ok lf)) = true := ranOk_get (by heavy_decide)

end

#guard_axioms vaRunQ
#guard_axioms vdRun

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
