module

public import ProverAsm.Whir.X64.Ring.Cuts
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.Ring.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked

set_option Elab.async false

@[expose] public section

/-- The samples' jumps (`jumpTable code` restricted). -/
def jtS : List (Nat × Nat) :=
  [(1050, 1059), (1058, 1079), (1070, 1079), (1078, 1099), (1090, 1099), (1098, 1119), (1110, 1119), (1118, 1139),
    (1130, 1139), (1138, 1159), (1150, 1159), (1158, 1179), (1170, 1179), (1178, 1199), (1190, 1199), (1198, 1219),
    (1210, 1219), (1218, 1239), (1230, 1239), (1238, 1259), (1250, 1259), (1258, 1279), (1270, 1279), (1278, 1299),
    (1290, 1299), (1298, 1319), (1310, 1319), (1318, 1339), (1330, 1339), (1338, 1356), (1350, 1356), (1355, 1360)]

sym_walk wE := run code jtS cutsS cE.i cE.S
sym_walk wD0 := run code jtS cutsS (dC 0).i (dC 0).S
sym_walk wR0 := run code jtS cutsS (rC 0).i (rC 0).S
sym_walk wR14 := run code jtS cutsS (rC 14).i (rC 14).S
sym_walk wD15 := run code jtS cutsS (dC 15).i (dC 15).S
sym_walk wR15 := run code jtS cutsS (rC 15).i (rC 15).S

end

end ProverAsm.Whir.X64.Ring
