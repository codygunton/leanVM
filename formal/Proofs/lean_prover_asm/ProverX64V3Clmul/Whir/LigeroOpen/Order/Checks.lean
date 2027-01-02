module

public import ProverX64V3Clmul.Whir.LigeroOpen.Order.Cuts
public meta import ProverX64V3Clmul.Whir.LigeroOpen.Order.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.LigeroWitnessOpen
public meta import Bridge.ProverX64V3Clmul.Code.Whir.LigeroWitnessOpen
import ProverAsm.Heavy

/-!
# The queries are sorted and made unique: the walks (x86-64)

`wI`: the code from the cut at directive `I` to the next cuts, each path with its conditions and its state.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen.Order

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)

set_option Elab.async false

@[expose] public section

/-- The targets of the jumps of this code. -/
def jt : List (Nat × Nat) := [(1078, 1094), (1082, 1106), (1087, 1102), (1091, 1084), (1093, 1104), (1096, 1108), (1101, 1298), (1110, 1173), (1117, 1123), (1120, 1113), (1122, 1147), (1126, 1147), (1133, 1144), (1137, 1140), (1146, 1155), (1150, 384), (1154, 1147), (1158, 1163), (1161, 1151), (1162, 1169), (1168, 1151), (1172, 1151), (1177, 1187), (1186, 1111), (1191, 1207), (1197, 1203), (1201, 1193), (1202, 1205), (1211, 1182), (1217, 1178), (1221, 1213), (1222, 1180)]

sym_walk w1077 := run code jt cuts c1077.i c1077.S

sym_walk w1112 := run code jt cuts c1112.i c1112.S

sym_walk w1188 := run code jt cuts c1188.i c1188.S

sym_walk w1194 := run code jt cuts c1194.i c1194.S

sym_walk w1198 := run code jt cuts c1198.i c1198.S

sym_walk w1206 := run code jt cuts c1206.i c1206.S

sym_walk w1214 := run code jt cuts c1214.i c1214.S

sym_walk w1218 := run code jt cuts c1218.i c1218.S

sym_walk w1181 := run code jt cuts c1181.i c1181.S

sym_walk w1114 := run code jt cuts c1114.i c1114.S

sym_walk w1134 := run code jt cuts c1134.i c1134.S

sym_walk w1156 := run code jt cuts c1156.i c1156.S

sym_walk w1164 := run code jt cuts c1164.i c1164.S

sym_walk w1166 := run code jt cuts c1166.i c1166.S

sym_walk w1170 := run code jt cuts c1170.i c1170.S

end

end ProverX64V3Clmul.Whir.LigeroOpen.Order
