module

public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public import ProverX64V3Clmul.Execute.WalkMem.Leaf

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
sym_walk wErr2Ret := run code jt [7658, 1780] 1775 sNone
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

/-- **`wErr`'s leaf**: the call of `ExecError::new` into slot `144` (region `0`'s `152`) with the
fault at slot `464` (its tag `6`), the program from slot `72` and the pc from slot `80`; the
return address pushed. -/
theorem err_leaf : wErr.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
    wErr.S0.reg .rdi = some (.ptr 0 152) ∧ wErr.S0.reg .rcx = some (.ptr 0 472) ∧
    wErr.S0.reg .rsi = some (.load 0 80 8) ∧ wErr.S0.reg .rdx = some (.load 0 88 4) ∧
    wErr.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wErr.S0 [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 472, 476)] = true := by decide +kernel

/-- **`wErrRet`'s error leaf** (7658): the result's 104 bytes copied from slot `144` (region `0`'s
`152`); RSP back. -/
theorem errRet_leaf : copiesFrom wErrRet.S0.mem 1 104 152 = true ∧
    writesWithin wErrRet.S0 [(1, 0, 104)] = true ∧ wErrRet.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **`wErr2`'s leaf**: as `wErr`'s, the program from slot `40`. -/
theorem err2_leaf : wErr2.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
    wErr2.S0.reg .rdi = some (.ptr 0 152) ∧ wErr2.S0.reg .rcx = some (.ptr 0 472) ∧
    wErr2.S0.reg .rsi = some (.load 0 48 8) ∧ wErr2.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wErr2.S0 [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 472, 476)] = true := by decide +kernel

/-- **`wErr2Ret`'s error leaf** (7658), as `wErrRet`'s. -/
theorem errRet2_leaf : copiesFrom wErr2Ret.S0.mem 1 104 152 = true ∧
    writesWithin wErr2Ret.S0 [(1, 0, 104)] = true ∧ wErr2Ret.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs
