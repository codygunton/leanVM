module
public import ProverAsm.Whir.Open.Blocks.Walks
import all ProverAsm.Whir.Open.Blocks.Walks
public meta import ProverAsm.Whir.Open.Blocks.Walks
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Open.Blocks
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
set_option maxRecDepth 100000
meta def sh (A : Cut2) : IO Unit := do
  match run code jt cuts A.i A.S with
  | none => IO.println "none"
  | some lv => for l in lv do
      IO.println s!"== {repr l.stop}\n conds {repr l.conds}\n regs {repr l.S.regs}\n mem {repr l.S.mem}"
#eval sh atA
#eval sh atB
#eval sh atC
#eval sh atS
#eval sh atL
#eval sh atM
#eval sh atE
