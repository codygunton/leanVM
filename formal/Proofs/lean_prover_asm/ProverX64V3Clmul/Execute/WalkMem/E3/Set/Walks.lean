module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Set.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Set` handler (x86-64): the walks (`Set.States`)
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Set

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

set_option Elab.async false

sym_walk wEnt := run code jt [3653, 6716, 3673] 3490 sNone
sym_walk wErr := run code jt [] 3653 sNone
sym_walk wErrRet := run code jt [7658, 3665] 3661 sNone
sym_walk wGrow := run code jt [] 6716 sNone
sym_walk wGrowRet := run code jt [3673] 6721 sNone
sym_walk wLook := run code jt [8083, 6689, 3703] 3673 s3673
sym_walk wConf := run code jt [] 6689 sNone
sym_walk wConfRet := run code jt [3703, 7658] 6696 sNone
sym_walk wPost := run code jt [6722, 6734, 3709] 3703 sNone
sym_walk wSpread := run code jt [] 6722 sNone
sym_walk wSpreadRet := run code jt [7658, 3709, 6734] 6728 sNone
sym_walk wGrow2 := run code jt [] 6734 sNone
sym_walk wGrow2Ret := run code jt [3709] 6739 sNone
sym_walk wBump := run code jt [8083, 3955, 3976] 3709 s3709
sym_walk wMalloc := run code jt [] 3955 s3955
sym_walk wMallocRet := run code jt [8304, 3966, 3968] 3960 sNone
sym_walk wOuter := run code jt [] 3966 sNone
sym_walk wHdr := run code jt [3976] 3968 s3968
sym_walk wLast := run code jt [3981] 3976 sNone
sym_walk wRow := run code jt [3984, 5720] 3981 s3981

end ProverX64V3Clmul.Execute.WalkMem.E3.Set
