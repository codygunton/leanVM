module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Kit
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Kit
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Read
import ProverAsm.Heavy

/-!
# A fold of the table, its first walks (x86-64)

From `.L603` (`6735`), where `L` challenges waited and one more is there:

- `faRun`: the numbers of the next point and of the new layout, to the call of `eq_table` on the challenges;
- `fbRun`: the size of the weights in the power basis, to the call of `malloc`;
- `fcRun`: the weights in the power basis, two or four, all lookups in one walk; to `6883`;
- `fdRun`: the weights' block is freed; to `6888`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ToRound
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer

set_option Elab.async false

@[expose] public section

/-- One step to the next layout (`Rows::next`), from `m`, `live` and `segments`. -/
def nxM (M S : Sym) : Sym := .ite (.cmp .eq .W64 M (.lit 2)) S (.bin .shr .W64 M (.lit 1))
def nxV (M V S : Sym) : Sym := .ite (.cmp .eq .W64 M (.lit 2)) S (.bin .sub .W64 V (.bin .shr .W64 V (.lit 1)))
def nxS (M S : Sym) : Sym := .ite (.cmp .eq .W64 M (.lit 2)) (.lit 1) S

/-- The layout after `L + 1` steps. -/
def toL : Nat → Sym × Sym × Sym
  | 0 => (nxM (fL 800) (fL 456), nxV (fL 800) (fL 288) (fL 456), nxS (fL 800) (fL 456))
  | L + 1 => (nxM (toL L).1 (toL L).2.2, nxV (toL L).1 (toL L).2.1 (toL L).2.2, nxS (toL L).1 (toL L).2.2)

/-- The round after the next, and that there is none. -/
abbrev i2 : Sym := .bin .add .W64 (.lit 2) (fL 384)
abbrev noC : SBool := .cmp .ult .W64 (fL 152) i2

/-- At the call of `eq_table`. -/
def toFA (L : Nat) : To where
  stop := .call Field.MultilinearEqTable.entryLabel 6817
  rsp := 8
  regs := [(.rdi, .ptr 0 49872), (.rsi, .reg .rsi), (.rdx, .lit (L + 1))]
  words := [(0, 1520, (toL L).1), (0, 1528, (toL L).2.1), (0, 1536, (toL L).2.2), (0, 1752, fL 800), (0, 1760, fL 288), (0, 1768, fL 456), (0, 752, .reg .r14), (0, 400, i2),
    (0, 112, .ite (.not noC) (.bin .sub .W64 (fL 152) i2) (.lit 0)), (0, 272, .ite noC (.lit 8) (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.bin .add .W64 i2 (.bin .mul .W64 i2 (.lit 2))) (.lit 8))))]
  fr := [(1520, 1544), (1752, 1776), (752, 760), (400, 408), (112, 120), (272, 280)]

/-- At the call of `malloc`, `N` weights. -/
def toFB (N : Nat) : To where
  stop := .call "malloc" 6826
  rsp := 8
  regs := [(.rdi, .lit (24 * N)), (.r12, .lit N), (.r13, fL 1208), (.r14, .lit (24 * N)), (.r15, fL 49864)]

/-- Byte `j` of weight `e`, as the code reads it; three times it, the index in the table. -/
def yZ (e j : Nat) : Sym := .un (.zext .W8) .W32 (.bin .shr .W64 (.load 2 (24 * e + 8 * (j / 8)) 8) (.lit (256 * (j / 32) + 8 * (j % 8))))
def yI (e j : Nat) : Sym := .bin .add .W64 (yZ e j) (.bin .mul .W64 (yZ e j) (.lit 2))
/-- Word `t` of table `j`'s entry, and the sum of the first `n`. -/
def yL (e t j : Nat) : Sym := .loadx 3 (6144 * j + 8 * t) (.bin .mul .W64 (yI e j) (.lit 8)) 8
def yS (e t : Nat) : Nat → Sym
  | 0 => .lit 0
  | j + 1 => .bin .xor .W64 (yS e t j) (yL e t j)

/-- At `6883`, or with no block. -/
def toFC (N : Nat) : List To := [{ stop := .at 10623, conds := [(.cmp .eq .W64 (.bin .and .W64 (.ptr 1 0) (.ptr 1 0)) (.lit 0), true)], fr := [(11472, 11496)] },
  { stop := .at 6883
    regs := [(.rbx, .ptr 1 0), (.r12, .lit N), (.r13, .ptr 0 1568), (.r15, .ptr 2 0)]
    words := [(0, 1544, .lit N), (0, 1552, .ptr 1 0), (0, 1560, .lit N)] ++ (List.range N).flatMap fun e ↦ (List.range 3).map fun t ↦ (1, 24 * e + 8 * t, yS e t 24)
    fr := [(1544, 1568), (11472, 11496)]
    hp := [(1, [(0, 24 * N)])] }]

/-- The start of that walk. -/
def fcS (N : Nat) : SState := sS [] [24 * N] [24 * N, 147456] [(.r12, .lit N), (.r15, .ptr 2 0), (.rax, .ptr 1 0), (.r13, .ptr 0 1568)] [] [] [] [⟨0, 1576, 8, .ptr 3 0⟩, ⟨0, 1584, 8, .lit 24⟩]
  ((List.range N).flatMap fun e ↦ (List.range 24).map fun j ↦ (yI e j, 766))

/-- At the call of `free`, or past it where nothing was allocated. -/
def toFD : List To := [{ stop := .at 6888, conds := [(.cmp .eq .W64 (fL 49856) (.lit 0), true)] }, { stop := .call "free" 6888, rsp := 8, regs := [(.rdi, .reg .r15), (.r13, .reg .r13)] }]

end

public section

theorem faRun0 : ∃ lv, run code jumpTargets [] 6735 (sS [] [] [] [(.rdx, .lit 1), (.rbx, .lit 0)] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toFA 0].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem faRun1 : ∃ lv, run code jumpTargets [] 6735 (sS [] [] [] [(.rdx, .lit 2), (.rbx, .lit 1)] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toFA 1].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem fbRun0 : ∃ lv, run code jumpTargets [] 6817 (sS [.got "malloc"] [] [] [] [] [] [] [⟨0, 49888, 8, .lit 2⟩] []) = some lv ∧ lv.all (fun lf ↦ [toFB 2].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem fbRun1 : ∃ lv, run code jumpTargets [] 6817 (sS [.got "malloc"] [] [] [] [] [] [] [⟨0, 49888, 8, .lit 4⟩] []) = some lv ∧ lv.all (fun lf ↦ [toFB 4].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem fcRun0 : ∃ lv, run code jumpTargets [6883, 10623] 6826 (fcS 2) = some lv ∧ lv.all (fun lf ↦ (toFC 2).any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem fcRun1 : ∃ lv, run code jumpTargets [6883, 10623] 6826 (fcS 4) = some lv ∧ lv.all (fun lf ↦ (toFC 4).any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem fdRun : ∃ lv, run code jumpTargets [6888] 6883 (sS [.got "free"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ toFD.any (·.ok lf)) = true := ranOk_get (by heavy_decide)

end

#guard_axioms fcRun1

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
