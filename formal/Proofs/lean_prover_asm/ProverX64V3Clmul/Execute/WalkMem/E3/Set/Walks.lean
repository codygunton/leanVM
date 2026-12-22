module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.E3.Common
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
/-- `a = fp + o`, as the entry computes it: R9 plus `fp` (`48(%rsp)`). -/
@[expose] public def aSym : Sym := .bin .add .W64 (.reg .r9) (.load 0 56 8)

/-- The entry's leaves: none stores on the error's path; on the others `k`'s lanes spilled at
`1024(%rsp)`, R15 `a` in 32 bits. -/
public theorem ent_leaves : wEnt.S0.mem = [] ∧ wEnt.S0.reg .rsp = some (.ptr 0 8) ∧
    wEnt.S1.mem = [⟨0, 1048, 8, .reg .r14⟩, ⟨0, 1040, 8, .reg .rbp⟩, ⟨0, 1032, 8, .reg .rbx⟩] ∧
    wEnt.S1.reg .r15 = some (.un .trunc .W32 aSym) ∧ wEnt.S1.reg .rsp = some (.ptr 0 8) ∧
    wEnt.S1.reg .rax = some (.ptr 2 0) := by
  decide +kernel

/-- The entry's spills: `k`'s lanes (RBX, RBP, R14, kept) to the frame's `1024`, `1032`, `1040`
(region `0`'s `[1032, 1056)`), off the locals and what `Held` reads (`frameFree`). -/
public theorem ent_spills : writesWithin wEnt.S1 [(0, 1032, 1056)] = true ∧
    frameFree false [] [(0, 1032, 1056)] = true ∧
    (∀ i < 8, findWrite 0 (1032 + i) wEnt.S1.mem = some (.reg .rbx, i)) ∧
    (∀ i < 8, findWrite 0 (1040 + i) wEnt.S1.mem = some (.reg .rbp, i)) ∧
    (∀ i < 8, findWrite 0 (1048 + i) wEnt.S1.mem = some (.reg .r14, i)) ∧
    wEnt.S1.reg .rbx = some (.reg .rbx) ∧ wEnt.S1.reg .rbp = some (.reg .rbp) ∧
    wEnt.S1.reg .r14 = some (.reg .r14) ∧ wEnt.S1.reg .rdx = some aSym := by
  decide +kernel

sym_walk wErr := run code jt [] 3653 sNone
sym_walk wErrRet := run code jt [7658, 3665] 3661 sNone

/-- `ExecError::new(144(%rsp), program, pc, &OutOfMemory)`: the return address at `R - 8`, the
fault's tag `6` (`OutOfMemory`) at `464(%rsp)`; RDI `144(%rsp)`, RSI the program (`72(%rsp)`), EDX
the pc (`80(%rsp)`), RCX `464(%rsp)`. -/
public theorem err_leaf : writesWithin wErr.S0 [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree false [] [(0, 0, 8), (0, 472, 476)] = true ∧
    (∀ i < 4, findWrite 0 (472 + i) wErr.S0.mem = some (.lit 6, i)) ∧
    wErr.S0.reg .rsp = some (.ptr 0 0) ∧ wErr.S0.reg .rdi = some (.ptr 0 152) ∧
    wErr.S0.reg .rcx = some (.ptr 0 472) ∧ wErr.S0.reg .rsi = some (.load 0 80 8) ∧
    wErr.S0.reg .rdx = some (.load 0 88 4) := by
  decide +kernel

/-- The error's copy to the result (`.LBB484_1048`): its 104 bytes from `144(%rsp)`. -/
public theorem errRet_leaf : writesWithin wErrRet.S0 [(1, 0, 104)] = true ∧
    copyOk wErrRet.S0 1 0 152 104 = true ∧ wErrRet.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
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
