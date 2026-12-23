module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `MUL`'s `get(k)` and `get(c)` (x86-64): the walks

One `sym_walk` per cut (`Get.Cuts`), and each edge's check (`heavy_decide`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wKE := run code jt [KO.i, KA.i, panicI] KE.i KE.S
sym_walk wKO := run code jt [KC.i] KO.i KO.S
sym_walk wKC := run code jt [KZ.i, CE.i, zeroI] KC.i KC.S
sym_walk wKA := run code jt [KS.i, panicI] KA.i KA.S
sym_walk wKS := run code jt [KV.i] KS.i KS.S
sym_walk wKR := run code jt [KV.i] KR.i KR.S
sym_walk wKV := run code jt [KZ.i, KG0.i, CE.i, zeroI] KV.i KV.S
sym_walk wKG0 := run code jt [KGS.i] KG0.i KG0.S
sym_walk wKGS := run code jt [KZ.i] KGS.i KGS.S
sym_walk wKZ := run code jt [CE.i, zeroI] KZ.i KZ.S
sym_walk wCE := run code jt [CO.i, CT.i, panicI] CE.i CE.S
sym_walk wCO := run code jt [CC.i] CO.i CO.S
sym_walk wCC := run code jt [XI.i] CC.i CC.S
sym_walk wCT := run code jt [CS.i, panicI] CT.i CT.S
sym_walk wCS := run code jt [CV.i] CS.i CS.S
sym_walk wCR := run code jt [CV.i] CR.i CR.S
sym_walk wCV := run code jt [XI.i, CG0.i] CV.i CV.S
sym_walk wCG0 := run code jt [CGS.i] CG0.i CG0.S
sym_walk wCGS := run code jt [XI.i] CGS.i CGS.S

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get
