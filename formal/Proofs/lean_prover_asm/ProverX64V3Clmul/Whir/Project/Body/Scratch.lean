module
public import ProverX64V3Clmul.Whir.Project.Body.FinWalks
public meta import ProverX64V3Clmul.Whir.Project.Body.FinWalks
public meta import Lean.Elab.Command
open Lean NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Whir.Project.Body ProverX64V3Clmul.Whir.Project.Body.Fin ProverX64V3Clmul.Whir.Project.Walk
meta def rn : List Reg64 := [.rax,.rbx,.rcx,.rdx,.rsi,.rdi,.rsp,.rbp,.r8,.r9,.r10,.r11,.r12,.r13,.r14,.r15]
meta def sh (S : SState) : String := "REGS " ++ String.join (rn.map fun r ↦ match S.reg r with
  | some (.reg _) => "" | some v => (repr r).pretty ++ "=" ++ ((repr v).pretty 100000) ++ "; " | none => "") ++ " |MEM " ++
  String.join (S.mem.map fun w ↦ s!"[{w.r},{w.off},{w.n}]={(repr w.v).pretty 100000}; ") ++ " |VREGS " ++ String.join (S.vregs.map fun p ↦ (repr p.1).pretty ++ "=" ++ (repr p.2).pretty 100000 ++ "; ")
run_cmd do
  let e ← getConstInfo ``E4193
  let f ← Elab.Command.liftTermElabM <| Meta.ppExpr e.type
  logInfo m!"@@E4193 {f}"
#eval "@@E4193.S0 " ++ sh E4193.S0
#eval "@@E4193.S1 " ++ sh E4193.S1
#eval "@@E4193.S2 " ++ sh E4193.S2
#eval "@@E4193.S3 " ++ sh E4193.S3
#eval "@@E4193.S4 " ++ sh E4193.S4
#eval "@@E4193.S5 " ++ sh E4193.S5
#eval "@@E4193.S6 " ++ sh E4193.S6
#eval "@@E4193.S7 " ++ sh E4193.S7
