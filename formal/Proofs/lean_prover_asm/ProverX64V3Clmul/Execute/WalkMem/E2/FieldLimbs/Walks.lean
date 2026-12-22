module

public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `FieldLimbs` handler (x86-64): the walks (`FieldLimbs.States`)
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

set_option Elab.async false

sym_walk wEnt := run code jt [902, 914] 893 sEnt
sym_walk wErr := run code jt [] 902 sNone
sym_walk wErrRet := run code jt [7658, 914] 909 sNone
sym_walk w914 := run code jt [918, 1752] 914 sEnt
sym_walk w918 := run code jt [1768, 1781] 918 s918
sym_walk w1752 := run code jt [1768, 1781] 1752 s1752
sym_walk wErr2 := run code jt [] 1768 sNone
sym_walk wErr2Ret := run code jt [7658, 1781] 1775 s1775
sym_walk w1781 := run code jt [242, 1793] 1781 sNone
sym_walk wGrow0 := run code jt [1793] 3160 sNone
sym_walk w1793 := run code jt [242, 1827] 1793 s1793
sym_walk wConf0 := run code jt [7658, 1822] 3143 sNone
sym_walk wSpread0 := run code jt [7658, 242, 1827] 3168 sNone
sym_walk w1827 := run code jt [1836] 1827 sLimb
sym_walk wGrow1 := run code jt [1836] 3199 sNone
sym_walk w1836 := run code jt [242, 1870] 1836 s1836
sym_walk wConf1 := run code jt [7658, 1865] 3182 sNone
sym_walk wSpread1 := run code jt [7658, 242, 1870] 3207 sNone
sym_walk w1870 := run code jt [1879] 1870 sLimb
sym_walk wGrow2 := run code jt [1879] 3238 sNone
sym_walk w1879 := run code jt [1911] 1879 s1879
sym_walk wConf2 := run code jt [7658, 1908] 3221 sNone
sym_walk wSpread2 := run code jt [7658, 1911] 3246 sNone
sym_walk w1911 := run code jt [242, 8381] 1911 sNone

public section

/-- **`wEnt`'s cells' leaf** (914 and 902): nothing written; RAX the cell `fp + value`, RBX, RBP,
R14 and RSP kept. -/
theorem ent_leaf : wEnt.S1.mem = [] ∧
    wEnt.S1.reg .rax = some (.bin .add .W64 (.load 0 56 8) (.load 5 4 4)) ∧
    wEnt.S1.reg .rbx = some (.reg .rbx) ∧ wEnt.S1.reg .rbp = some (.ptr 2 0) ∧
    wEnt.S1.reg .r14 = some (.ptr 5 0) ∧ wEnt.S1.reg .rsp = some (.ptr 0 8) := by decide +kernel

end

end ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs
