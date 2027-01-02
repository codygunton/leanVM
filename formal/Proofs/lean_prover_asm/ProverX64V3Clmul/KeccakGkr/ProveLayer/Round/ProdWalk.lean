module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.EvalWalk
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.EvalWalk
import ProverAsm.Heavy

/-!
# From a pass's sums to the next round's values: the walks (x86-64)

- `paRunN`, `paRunQ`: from `7776` to the free of the tasks' weights: where a task has less than four rows, the first two sums are the values; else the values come by two products by the next coordinate, and six sums are kept for the quad;
- `pbRun`: to the free of the challenges' weights;
- `pcRun`: the layout's steps, and the next round (`6060`) or the end (`8188`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ToRound
open ProverX64V3Clmul.Runtime (wroteAt)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer

set_option Elab.async false

@[expose] public section

/-- There are no weights to free. -/
abbrev noE (o : Nat) : SBool := .cmp .eq .W64 (fL o) (.lit 0)
/-- The flag of a quad, in the low byte of a register that had `s`. -/
abbrev flS (s : Sym) (v : Nat) : Sym := .un .trunc .W32 (.bin .merge .W8 s (.lit v))
abbrev fgS (v : Nat) : Sym := flS (.reg .rdx) v
/-- The ranges that the walk to the free writes. -/
abbrev paF : List (Nat × Nat) := [(112, 128), (208, 224), (272, 288), (368, 384), (720, 724)]

/-- At the free, `g` rows in a task. -/
def toPN : List To := [{ stop := .at 7937, conds := [(noE 1008, true)], fr := paF },
  { stop := .call "free" 7933
    rsp := 8
    regs := [(.rdi, fL 1016), (.r15, .label "free")]
    words := [(0, 208, .vreg .mm0 0), (0, 216, .vreg .mm0 1), (0, 272, .vreg .mm1 0), (0, 280, .vreg .mm1 1), (0, 112, fL 96), (0, 120, .reg .rcx)]
    fr := paF
    more S := wroteAt 0 720 4 (fgS 0) S.mem }]

/-- The leaves: the eight values, and the coordinate (`8`) in region `3`. -/
def paL : List (Sym × List Nat) := ((List.range 8).flatMap fun q ↦ [(.vreg (evV q) 0, [3 * q]), (.vreg (evV q) 1, [3 * q + 1]), (if q = 0 then fL 96 else .reg (evR q), [3 * q + 2])]) ++ (List.range 3).map fun t ↦ (.load 3 (8 * t) 8, [24 + t])

/-- Past the last round. -/
abbrev prC : SBool := .or (.cmp .ult .W64 (fL 152) (fL 384)) (.cmp .eq .W64 (fL 152) (fL 384))
/-- At the free, where a task has four rows. -/
def toPQ : List To := [{ stop := .at 10703, conds := [(prC, true)], fr := paF }, { stop := .at 8040, conds := [(noE 1008, true)], fr := paF ++ [(400, 416)] },
  { stop := .call "free" 7933
    rsp := 8
    regs := [(.rdi, fL 1016), (.r15, .label "free"), (.r12, .reg .r11), (.r13, .reg .r10)]
    words := [(0, 1232, fL 96), (0, 688, .reg .r9), (0, 464, .reg .rcx), (0, 248, .reg .rbx), (0, 656, .vreg .mm2 0), (0, 664, .vreg .mm2 1), (0, 912, .vreg .mm3 0), (0, 920, .vreg .mm3 1), (0, 800, .vreg .mm5 0), (0, 808, .vreg .mm5 1),
      (0, 880, .vreg .mm7 0), (0, 888, .vreg .mm7 1), (0, 624, .vreg .mm0 0), (0, 632, .vreg .mm0 1), (0, 944, .vreg .mm1 0), (0, 952, .vreg .mm1 1)]
    fr := paF ++ [(400, 416), (1232, 1240), (688, 696), (464, 472), (248, 256), (656, 672), (912, 928), (800, 816), (880, 896), (624, 640), (944, 960)]
    more S := wroteAt 0 720 4 (fgS 1) S.mem && splIs S paL [.s [0], .m [8] [0, 2]] 192 96 && splIs S paL [.s [1], .m [8] [1, 3]] 256 104 }]

/-- The start of that walk. -/
def paS (r : List Nat) (al : List (Sym × Nat × Int)) (g : Nat) : SState := sS [.got "free", .red] [] r [] al ((List.range 8).map evV) [] [⟨0, 1472, 8, .lit g⟩] []

/-- At the next free. -/
def toPB : List To := [{ stop := .at 7946, conds := [(noE 1528, true)], fr := [(528, 536), (368, 376)] },
  { stop := .call "free" 7945, rsp := 8, regs := [(.rdi, fL 1536), (.rbx, fL 152)] ++ keepRs [.r12, .r13], words := [(0, 528, fL 96), (0, 368, fL 104)], fr := [(528, 536), (368, 376)] }]

abbrev nlC : SBool := .and (.not (.cmp .ult .W64 (.reg .rbx) (fL 736))) (.not (.cmp .eq .W64 (.reg .rbx) (fL 736)))
/-- The next layout, as the code computes it: after one step with the half of `m` that the frame has, after two steps by `toL`. -/
def lyS : Nat → Sym × Sym × Sym
  | 1 => (.ite (.cmp .eq .W64 (fL 800) (.lit 2)) (fL 456) (fL 32), (toL 0).2.1, (toL 0).2.2)
  | _ => toL 1
/-- At the next round (`b`) or past the last, with `L` challenges folded. -/
def toPC (L : Nat) (b : Bool) : To where
  stop := .at (if b then 6060 else 8188)
  regs := [(.rax, fL 984), (.rcx, fL 584), (.rdx, fL 984), (.r11, (lyS L).1), (.rsi, fL 736), (.r15, fL 560), (.rbx, fL 1216), (.r9, fL 232)] ++ keepRs [.r12, .r13]
  words := [(0, 816, (lyS L).1), (0, 304, (lyS L).2.1), (0, 472, (lyS L).2.2), (0, 712, .lit 0)]
  fr := [(816, 824), (304, 312), (472, 480), (712, 720)]
  conds := [(nlC, b)]
  more S := [(RegMm.mm0, 608), (.mm1, 640), (.mm2, 928), (.mm3, 896), (.mm4, 784), (.mm5, 864)].all fun p ↦ laneIs S p.1 0 (· = fL p.2) && laneIs S p.1 1 (· = fL (p.2 + 8))

end

public section

theorem paRunN {g : Nat} (hg : g = 1 ∨ g = 2) : ∃ lv, run code jumpTargets [7937, 8040] 7776 (paS [] [] g) = some lv ∧ lv.all (fun lf ↦ toPN.any (·.ok lf)) = true := by
  rcases hg with rfl | rfl <;> exact ranOk_get (by heavy_decide)
theorem paRunQ : ∃ lv, run code jumpTargets [7937, 8040, 10703] 7776 (paS [24] [(fL 256, 3, 0)] 4) = some lv ∧ lv.all (fun lf ↦ toPQ.any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem pbRun : ∃ lv, run code jumpTargets [7946] 7933 (sS [] [] [] [(.r15, .label "free")] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ toPB.any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem pcRun {L : Nat} (hL : L = 1 ∨ L = 2) : ∃ lv, run code jumpTargets [6060, 8188] 7945 (sS [] [] [48] [] [] [] [] [⟨0, 712, 8, .lit L⟩, ⟨0, 704, 8, .ptr 1 0⟩] []) = some lv ∧
    lv.all (fun lf ↦ [toPC L true, toPC L false].any (·.ok lf)) = true := by
  rcases hL with rfl | rfl <;> exact ranOk_get (by heavy_decide)

end

#guard_axioms paRunQ
#guard_axioms pcRun

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
