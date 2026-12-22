module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public import ProverX64V3Clmul.Execute.WalkMem.Leaf

/-!
# `walk::<Mem>`'s `BitDecompose` handler (x86-64): the walks (`BitDecompose.States`)
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

set_option Elab.async false

sym_walk wEnt := run code jt [491, 503] 484 sEnt
sym_walk wErr := run code jt [] 491 sNone
sym_walk wErrRet := run code jt [7658, 503] 498 sNone
sym_walk w503 := run code jt [507, 1720] 503 sEnt
sym_walk w507 := run code jt [2100, 7096] 507 s507
sym_walk w1720 := run code jt [2100, 7096] 1720 s1720
sym_walk wHeap := run code jt [2100, 7096, 7551] 1743 sHint
sym_walk wOom := run code jt [] 7096 sNone
sym_walk wHeapErr := run code jt [] 7551 sNone
sym_walk wOomRet := run code jt [7658] 7571 sNone
sym_walk w2100 := run code jt [2109, 242] 2100 sNone
sym_walk w2109 := run code jt [2130] 2109 s2109
sym_walk wGrow := run code jt [2130] 2190 sNone
sym_walk w2130 := run code jt [2109, 242] 2130 s2130
sym_walk wConf := run code jt [7658, 2158] 2173 sNone
sym_walk wSpread := run code jt [7658, 2109, 242] 2198 sNone

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose
