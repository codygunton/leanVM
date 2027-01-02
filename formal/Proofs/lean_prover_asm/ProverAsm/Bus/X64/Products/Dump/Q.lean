module
public meta import ProverAsm.Bus.X64.Products.Dump.P
import all ProverAsm.Bus.X64.Products.Dump.P
public meta import ProverAsm.Bus.X64.Products.Two.LoopCuts
public import ProverAsm.Bus.X64.Products.Two.LoopCuts
import all ProverAsm.Bus.X64.Products.Two.LoopCuts
open ProverAsm.Bus.X64.Products.Two
#eval do
  sh "par" [3457, 4891, 8753] LoopW.par
  sh "given" [3491, 3503, 3512] LoopW.given
  sh "zero4" [3491, 3503, 3512] LoopW.zero4
  sh "zeroR" [3508] LoopW.zeroR
  sh "zero1" [3508, 3512] LoopW.zero1
  sh "job" [3524] LoopW.job
  sh "enter" [3535, 4898] LoopW.enter
  sh "ran" [3679, 3734] LoopW.ran
  sh "sum" [3679, 3747] LoopW.sum
  sh "gather" [3192] LoopW.gather
