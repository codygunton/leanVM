import ProverGlibc.Memmove.Common
open NativeRustcX64 NativeRustcX64.Sym ProverGlibc ProverGlibc.Memmove ProverGlibc.Text.Memmove
set_option linter.all false
def d (S : SState) := allRegs.filterMap fun r => match S.reg r with | some v => if v = .reg r then none else some (r, v) | none => none
def sh (l : Option (List Leaf)) := l.map (·.map fun lf => (lf.conds, d lf.S, lf.stop, quiet lf.S, lf.S.mem))
#eval sh <| run code jt [103] 101 (gprInit)
#eval sh <| run code jt [111] 105 (gprInit)
#eval sh <| run code jt [116] 115 (gprInit)
#eval sh <| run code jt [111,123] 120 (gprInit)
#eval sh <| run code jt [139] 138 (gprInit)
#eval sh <| run code jt [146] 141 (gprInit)
#eval sh <| run code jt [151] 150 (gprInit)
#eval sh <| run code jt [146,158] 155 (gprInit)
#eval sh <| run code jt [176] 168 (gprInit)
#eval sh <| run code jt [202] 196 (gprInit)
