module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.E3.Common
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the walks (`Xor.States`)
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

set_option Elab.async false

/-! ## The three cells' checks -/

sym_walk wEnt := run code jt [3297, 3316, 3333, 3342] 3290 sNone

/-- `ab = fp + b`: `fp` (`48(%rsp)`) plus EBX, the op's `b`. -/
@[expose] public def bSym : Sym := .bin .add .W64 (.load 0 56 8) (.un .trunc .W32 (.reg .rbx))

/-- `ac = fp + c`: `fp` plus R8, the op's `c`. -/
@[expose] public def cSym : Sym := .bin .add .W64 (.load 0 56 8) (.reg .r8)

/-- The entry's leaves (`S0` at 3342 and 3333, `S1` at 3316, `S2` at 3297): no store, RSP and R15
kept, RSI the program (`72(%rsp)`), R14 `fp + a`. -/
public theorem ent_leaves : ∀ S ∈ [wEnt.S0, wEnt.S1, wEnt.S2], S.mem = [] ∧
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rsi = some (.load 0 80 8) ∧
    S.reg .r15 = some (.reg .r15) ∧ S.reg .r14 = some Set.aSym := by
  decide +kernel

/-- The leaves with no store load the pc (`80(%rsp)`) to EDX. -/
public theorem ent_dx : ∀ S ∈ [wEnt.S0, wEnt.S1, wEnt.S2], dxOk S = true := by
  decide +kernel

/-- Past the three checks (`S0`): R14, R13, R8 the cells. -/
public theorem ent_go : wEnt.S0.reg .r14 = some Set.aSym ∧ wEnt.S0.reg .r13 = some bSym ∧
    wEnt.S0.reg .r8 = some cSym := by
  decide +kernel

/-! ## A cell out of range: `ExecError::new`, then the error exit -/

sym_walk wErrA := run code jt [] 3297 sNone
sym_walk wErrARet := run code jt [7658, 3307] 3303 sNone
sym_walk wErrB := run code jt [] 3316 sNone
sym_walk wErrBRet := run code jt [7658, 3326] 3322 sNone
sym_walk wErrC := run code jt [] 3333 sNone
sym_walk wErrCRet := run code jt [7658, 3342] 3338 sNone

/-- `ExecError::new(144(%rsp), program, pc, &OutOfMemory)` (3297, 3316, 3333): the return address
at `R - 8`, the fault's tag `6` at `464(%rsp)`; RDI `144(%rsp)`, RCX `464(%rsp)`, RSI as at the
leaf's start (the entry loaded the program). -/
public theorem err_leaves : ∀ S ∈ [wErrA.S0, wErrB.S0, wErrC.S0],
    S.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧ S.reg .rdi = some (.ptr 0 152) ∧
    S.reg .rcx = some (.ptr 0 472) ∧ S.reg .rsi = some (.reg .rsi) ∧
    S.reg .rsp = some (.ptr 0 0) ∧ writesWithin S [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 472, 476)] = true ∧
    S.reg .rdx = some (.reg .rdx) := by
  decide +kernel

/-- The errors' copies to the result (`.LBB484_1068`, `_1041`/`_1066`, `_1070`): its 104 bytes from
`144(%rsp)`, then the error exit. -/
public theorem errRet_leaves : ∀ S ∈ [wErrARet.S0, wErrBRet.S0, wErrCRet.S0],
    copiesAt S.mem 1 0 104 152 = true ∧ writesWithin S [(1, 0, 104)] = true ∧
    S.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
