module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NewDef
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FoldNum
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SlotWalk

/-!
# The first table's point, tasks and slots in `prove_layer`, what the walks come to (x86-64)

`4951` to `5188`: the call of `eq_table` on the point of the tasks' weights, two divisions, the closures' environment, and a slot of 640 bytes for each thread. The places differ from those of the fold's dispatch (`Round.SlotWalk`); the code is the same.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime (topologyLabel)
open Round hiding toSA toSB toSC toSD toSE toSF toSG toSH

@[expose] public section

/-- The shape has fewer than `2 ^ 10` positions. -/
abbrev smP : SBool := .cmp .ult .W32 (.load 0 1408 4) (.lit 10)
abbrev grpS : Sym := .ite (.cmp .ult .W64 (fL 800) (.lit 4)) (fL 800) (.lit 4)

/-- At the call of `eq_table`. -/
def toP1 (b : Bool) : To where
  stop := .call ProverX64V3Clmul.Field.MultilinearEqTable.entryLabel 4983
  rsp := 8
  conds := [(smP, b)]
  regs := [(.rsi, if b then fL 1872 else .bin .add .W64 (fL 560) (.lit 144)), (.rdx, if b then fL 1056 else .bin .add .W64 (fL 152) (.lit 18446744073709551610)), (.rdi, .ptr 0 1264), (.r15, .ptr 0 1264), (.rbx, fL 800)]
  words := [(0, 1800, fL 800), (0, 1808, fL 288), (0, 1816, fL 480), (0, 1544, .ptr 0 1048), (0, 1552, .ptr 0 1104), (0, 1872, .ptr 0 1480), (0, 1136, grpS)]
  fr := [(1800, 1824), (1544, 1560), (1872, 1880), (1136, 1144)]
def toP1' : To := { stop := .at 10244, conds := [(.cmp .eq .W64 (fL 1056) (.lit 0), true)], fr := [(1800, 1824), (1544, 1560), (1872, 1880), (1136, 1144)] }

/-- At the first division, of 64 bits or of 32 (`b`). -/
def toLA (b : Bool) : To where
  stop := .at (if b then 4998 else 4993)
  regs := [(.rax, if b then .un .trunc .W32 (fL 1792) else fL 1792), (.rdx, .lit 0), (.rcx, fL 1792), (.rsi, fL 1120)] ++ [Reg64.rbx, .r15].map fun r ↦ (r, .reg r)
  conds := [(smC (fL 1792) (fL 1120), b)]

/-- At the second one. -/
def toLB (b : Bool) : To where
  stop := .at (if b then 5015 else 5010)
  regs := [(.rax, if b then .un .trunc .W32 (.reg .rbx) else .reg .rbx), (.rdx, .lit 0),
    (.rdi, .bin .add .W64 (.reg .rax) (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0))) (.lit 1) (.lit 0))))] ++ [Reg64.rcx, .rsi, .rbx, .r15].map fun r ↦ (r, .reg r)
  conds := [(smC (.reg .rbx) (.reg .rsi), b)]

/-- The words of the table. -/
abbrev tabW : Sym := .bin .mul .W64 (.bin .mul .W64 (.reg .rcx) (fL 1800)) (.lit 4800)
abbrev tabC : SBool := .and (.not (.cmp .ult .W64 tabW (fL 816))) (.not (.cmp .eq .W64 tabW (fL 816)))
abbrev fewC : SBool := .or (.cmp .ult .W64 thW (.lit 14411518807585587)) (.cmp .eq .W64 thW (.lit 14411518807585587))

def qcF : List (Nat × Nat) := [(112, 120), (176, 184), (696, 704), (1752, 1760), (1520, 1528), (1328, 1408), (1728, 1744), (3024, 3048), (11472, 11480)]

/-- At the call of `posix_memalign`, the environment written; and the ways that no state takes. -/
def toLC : List To := [
  { stop := .call "posix_memalign" 5088, rsp := 8, fr := qcF
    regs := [(.rdi, .ptr 0 11472), (.rsi, .lit 128), (.rdx, byW), (.r12, byW), (.rbx, .lit 128), (.r13, fL 1800), (.r14, .load 2 0 8), (.r15, .load 2 8 8)]
    words := [(0, 112, .reg .rdi), (0, 696, .reg .rdi), (0, 176, .reg .rax), (0, 1752, .reg .rax), (0, 1520, fL 1040), (0, 1328, .ptr 0 696), (0, 1336, .ptr 0 1808), (0, 1344, .ptr 0 1136), (0, 1352, .ptr 0 1544), (0, 1360, fL 464),
      (0, 1368, fL 416), (0, 1376, .ptr 0 1152), (0, 1384, .reg .r15), (0, 1392, .ptr 0 1752), (0, 1400, .ptr 0 1520), (0, 1728, .ptr 0 1872), (0, 1736, .ptr 0 1136), (0, 3024, .ptr 0 1728), (0, 3040, .ptr 0 1328)] },
  { stop := .at 9988, conds := [(tabC, true)], fr := qcF }, { stop := .at 10130, conds := [(tpC, true)], fr := qcF }, { stop := .at 5070, conds := [(fewC, false)], fr := qcF }, { stop := .at 5121, conds := [(nsC, true)], fr := qcF }]

/-- After `posix_memalign`: it gave a code that is not `0`, or the loops begin. -/
def toLD1 : To := { stop := .call hErrL 5077, rsp := 8, conds := [(Round.raC, true)], regs := [(.rdi, .reg .rbx)] }
def toLD2 : To := { stop := .call hErrL 5077, rsp := 8, conds := [(tzC 11456, true)], regs := [(.rdi, .reg .rbx)] }
def sdR' : List (Reg64 × Sym) := [(.rdi, fL 11456), (.r8, .reg .r12), (.r9, thR), (.r12, thR), (.r13, .reg .r13)]
def toLD : List To := [toLD1, toLD2, { stop := .at 5176, conds := [(.cmp .eq .W64 (.bin .and .W64 thR thR) (.lit 0), true)] },
  { stop := .at 5152, conds := [(Round.raC, false), (.not smT, true)], regs := [(.rax, t4), (.rcx, .lit 0), (.rdx, .bin .and .W64 thR (.lit 18014398509481980)), (.rsi, fL 11456)] ++ sdR' },
  { stop := .at 5163, conds := [(Round.raC, false), (.not smT, false)], regs := [(.rax, t4), (.rcx, .lit 0)] ++ sdR' }]

/-- What the loops keep. -/
abbrev lqR : List Reg64 := [.rdi, .r8, .r9, .r12, .r13]
def toLE (i : Nat) (cs : List (SBool × Bool)) : To :=
  { stop := .at i, conds := cs, regs := [(.rcx, .bin .add .W64 (.lit 4) (.reg .rcx)), (.rsi, .ptr 1 2560)] ++ keepRs ([.rax, .rdx] ++ lqR)
    words := [(1, 0, emW), (1, 640, emW), (1, 1280, emW), (1, 1920, emW)], hp := [(1, [(0, 2560)])] }
def toLF : To := { stop := .at 5171, regs := [(.rax, .bin .add .W64 r7 (.bin .mul .W64 r7 (.lit 4))), (.rdx, .lit 0),
  (.rcx, .bin .add .W64 (.reg .rdi) (.bin .shl .W64 (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rcx) (.lit 4))) (.lit 7)))] ++ keepRs lqR }
def toLG (i : Nat) (b : Bool) : To := { stop := .at i, conds := [(Round.e1C, b)], regs := (.rdx, .bin .add .W64 (.lit 640) (.reg .rdx)) :: keepRs ([.rax, .rcx] ++ lqR), words := [(1, 0, emW)], hp := [(1, [(0, 8)])] }

/-- Before the test of `IN_TASK`. -/
def toLH : To := { stop := .at 5188, regs := (.r15, fL 24) :: keepRs lqR, fr := [(1024, 1040), (5328, 5352), (11472, 11496)]
                   words := [(0, 11472, .reg .rdi), (0, 11480, .lit 1), (0, 11488, .reg .r12), (0, 1024, .ptr 0 11472), (0, 1032, .ptr 0 3024)] }

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound
