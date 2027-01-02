module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FoldNum
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ZeroWalk
import ProverAsm.Heavy

/-!
# The slots of the fold's dispatch: the walks (x86-64)

`map_reduce_with_state` gives each of the `T` threads that `TOPOLOGY` counts a slot of 640 bytes, whose first word is `-1` while the slot is empty.

- `saRun`, `sbRun`, `scRun`: the allocation (`7004` to `7035`) and its refusal;
- `sdRun` to `sgRun`: the loops that write `-1`, four slots a turn (`7059`) and then the last ones one by one (`7078`);
- `shRun`: the slots' `Vec`, the job's view of it, and the test of `IN_TASK` (`7083` to `7096`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime (topologyLabel)
open ToRound
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer

set_option Elab.async false

@[expose] public section

/-- The threads that `TOPOLOGY` counts, and the slots' bytes. -/
abbrev thW : Sym := .bin .add .W64 (.load 2 0 8) (.load 2 8 8)
abbrev byW : Sym := .bin .add .W64 (.bin .shl .W64 thW (.lit 7)) (.bin .mul .W64 (.bin .shl .W64 thW (.lit 7)) (.lit 4))
/-- `TOPOLOGY` is not initialized; there are too many threads; there are no slots. -/
abbrev tpC : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.load 2 16 4) (.load 2 16 4)) (.lit 0))
abbrev mnC : SBool := .and (.not (.cmp .ult .W64 thW (.lit 14411518807585587))) (.not (.cmp .eq .W64 thW (.lit 14411518807585587)))
abbrev nsC : SBool := .cmp .eq .W64 (.bin .and .W64 byW byW) (.lit 0)

/-- At the call of `posix_memalign`, and the three ways that no state takes. -/
def toSA : List To := [{ stop := .at 8059, conds := [(tpC, true)] }, { stop := .at 8139, conds := [(mnC, true)] }, { stop := .at 7028, conds := [(nsC, true)] },
  { stop := .call "posix_memalign" 7024, rsp := 8, fr := [(11472, 11480)]
    regs := [(.rdi, .ptr 0 11472), (.rsi, .lit 128), (.rdx, byW), (.r12, byW), (.rbx, .lit 128), (.r13, .reg .r13), (.r14, .load 2 0 8), (.r15, .load 2 8 8)] }]

/-- `posix_memalign` gave a code that is not `0`. -/
abbrev raC : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0))
def keepRs (rs : List Reg64) : List (Reg64 × Sym) := rs.map fun r ↦ (r, .reg r)
def toSB (b : Bool) : To := { stop := .at (if b then 7032 else 7035), conds := [(raC, b)], regs := (if b then [] else [(.r8, fL 11456)]) ++ keepRs [.rbx, .r12, .r13, .r14, .r15] }
def toSC : To := { stop := .call hErrL 8145, rsp := 8, regs := [(.rdi, .reg .rbx)] }

/-- The threads again, from the two counts in registers; what the loops keep. -/
abbrev thR : Sym := .bin .add .W64 (.reg .r14) (.reg .r15)
abbrev smT : SBool := .cmp .ult .W64 (.bin .sub .W64 (.bin .add .W64 (.reg .r15) (.reg .r14)) (.lit 1)) (.lit 3)
def sdR : List (Reg64 × Sym) := [(.rbx, .reg .r13), (.rdi, .ptr 0 5328), (.r9, thR), (.r10, thR)] ++ keepRs [.r8, .r12]
abbrev lpR : List Reg64 := [.rbx, .rdi, .r8, .r9, .r10, .r12]
abbrev t4 : Sym := .bin .and .W32 (.un .trunc .W32 thR) (.lit 3)
def toSD : List To := [{ stop := .at 8141, conds := [(.cmp .eq .W64 (.bin .and .W64 (.reg .r8) (.reg .r8)) (.lit 0), true)] }, { stop := .at 7083, conds := [(.cmp .eq .W64 (.bin .and .W64 thR thR) (.lit 0), true)] },
  { stop := .at 7059, conds := [(.not smT, true)], regs := [(.rax, t4), (.rcx, .lit 0), (.rdx, .bin .and .W64 thR (.lit 18014398509481980)), (.rsi, .reg .r8)] ++ sdR },
  { stop := .at 7070, conds := [(.not smT, false)], regs := [(.rax, t4), (.rcx, .lit 0)] ++ sdR }]

/-- Four slots are empty, another turn or the end of the loop. -/
abbrev e4C : SBool := .not (.cmp .eq .W64 (.reg .rdx) (.bin .add .W64 (.lit 4) (.reg .rcx)))
abbrev emW : Sym := .lit 18446744073709551615
def toSE (i : Nat) (cs : List (SBool × Bool)) : To :=
  { stop := .at i, conds := cs, regs := [(.rcx, .bin .add .W64 (.lit 4) (.reg .rcx)), (.rsi, .ptr 1 2560)] ++ keepRs ([.rax, .rdx] ++ lpR)
    words := [(1, 0, emW), (1, 640, emW), (1, 1280, emW), (1, 1920, emW)], hp := [(1, [(0, 2560)])] }
abbrev r4C : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)

/-- At the last slots' loop. -/
abbrev r7 : Sym := .bin .shl .W32 (.reg .rax) (.lit 7)
def toSF : To := { stop := .at 7078, regs := [(.rax, .bin .add .W64 r7 (.bin .mul .W64 r7 (.lit 4))), (.rdx, .lit 0),
  (.rcx, .bin .add .W64 (.reg .r8) (.bin .shl .W64 (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rcx) (.lit 4))) (.lit 7)))] ++ keepRs lpR }

/-- One more slot is empty. -/
abbrev e1C : SBool := .not (.cmp .eq .W64 (.reg .rax) (.bin .add .W64 (.lit 640) (.reg .rdx)))
def toSG (i : Nat) (b : Bool) : To := { stop := .at i, conds := [(e1C, b)], regs := (.rdx, .bin .add .W64 (.lit 640) (.reg .rdx)) :: keepRs ([.rax, .rcx] ++ lpR), words := [(1, 0, emW)], hp := [(1, [(0, 8)])] }

/-- Before the store to `IN_TASK`, and where `IN_TASK` is set. -/
def toSH : List To := [{ stop := .at 10268, conds := [(.not (.cmp .eq .W8 (.load 1 0 1) (.lit 0)), true)], fr := [(1136, 1152), (11472, 11496), (49872, 49896)] },
  { stop := .at 7096, regs := (.r15, fL 24) :: keepRs [.rbx, .r8, .r9, .r10, .r12], fr := [(1136, 1152), (11472, 11496), (49872, 49896)]
    words := [(0, 49872, .reg .r9), (0, 49880, .reg .r8), (0, 49888, .reg .r10), (0, 11472, .reg .r8), (0, 11480, .lit 1), (0, 11488, .reg .r10), (0, 1136, .ptr 0 11472), (0, 1144, .reg .rdi)] }]

end

public section

theorem saRun : ∃ lv, run code jumpTargets [8059, 8139, 7028] 7004 (sS [.got "posix_memalign"] [] [20] [(.rbx, .lit 14411518807585587)] [(.label topologyLabel, 2, 0)] [] [] [] []) = some lv ∧
    lv.all (fun lf ↦ toSA.any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem sbRun : ∃ lv, run code jumpTargets [7032, 7035] 7024 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toSB true, toSB false].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem scRun : ∃ lv, run code jumpTargets [] 7032 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toSC].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem sdRun : ∃ lv, run code jumpTargets [8141, 7059, 7070, 7083] 7035 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ toSD.any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem seRun : ∃ lv, run code jumpTargets [7059, 7070, 7083] 7059 (sS [] [2560] [] [(.rsi, .ptr 1 0)] [] [] [] [] []) = some lv ∧
    lv.all (fun lf ↦ [toSE 7059 [(e4C, true)], toSE 7083 [(e4C, false), (r4C, true)], toSE 7070 [(e4C, false), (r4C, false)]].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem sfRun : ∃ lv, run code jumpTargets [7078] 7070 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toSF].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem sgRun : ∃ lv, run code jumpTargets [7078, 7083] 7078 (sS [] [8] [] [] [(.bin .add .W64 (.reg .rcx) (.reg .rdx), 1, 0)] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toSG 7078 true, toSG 7083 false].any (·.ok lf)) = true :=
  ranOk_get (by heavy_decide)
theorem shRun : ∃ lv, run code jumpTargets [7096, 10268] 7083 (sS [] [] [1] [] [(fL 24, 1, 0)] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ toSH.any (·.ok lf)) = true := ranOk_get (by heavy_decide)

end

#guard_axioms saRun

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
