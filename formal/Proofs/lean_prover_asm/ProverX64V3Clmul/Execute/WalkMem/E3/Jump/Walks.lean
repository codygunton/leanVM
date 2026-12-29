module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.E3.Common
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Jump` handler (x86-64): the walks (`Jump.States`)
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

set_option Elab.async false

/-! ## The three cells' checks -/

sym_walk wEnt := run code jt [3597, 3615, 3795, 3806] 3590 sNone

/-! ## A cell out of range: `ExecError::new`, then the error exit -/

sym_walk wErrC := run code jt [] 3597 sNone
sym_walk wErrCRet := run code jt [7658, 3607] 3603 sNone
sym_walk wErrD := run code jt [] 3615 sNone
sym_walk wErrDRet := run code jt [7658, 3625] 3621 sNone
sym_walk wErrF := run code jt [] 3795 sNone
sym_walk wErrFRet := run code jt [7658, 3805] 3801 sNone

/-- The entry's leaves with no store (`S0` at 3795, `S2` at 3615, `S3` at 3597): RSP and R15 kept,
RSI the program (`72(%rsp)`), R14 `fp + oc`. -/
public theorem ent_leaves : ∀ S ∈ [wEnt.S0, wEnt.S2, wEnt.S3], S.mem = [] ∧
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rsi = some (.load 0 80 8) ∧
    S.reg .r15 = some (.reg .r15) ∧ S.reg .r14 = some Set.aSym := by
  decide +kernel

/-- The leaves with no store load the pc (`80(%rsp)`) to EDX. -/
public theorem ent_dx : ∀ S ∈ [wEnt.S0, wEnt.S2, wEnt.S3], dxOk S = true := by
  decide +kernel

/-- Past the three checks (`S1`, at 3806): `af` spilled to `112(%rsp)`; R14, RBX, R8 the cells. -/
public theorem ent_go : writesWithin wEnt.S1 [(0, 120, 128)] = true ∧
    frameFree false [] [(0, 120, 128)] = true ∧
    (∀ i < 8, findWrite 0 (120 + i) wEnt.S1.mem = some (Xor.cSym, i)) ∧
    wEnt.S1.reg .rsp = some (.ptr 0 8) ∧ wEnt.S1.reg .r14 = some Set.aSym ∧
    wEnt.S1.reg .rbx = some Xor.bSym ∧ wEnt.S1.reg .r8 = some Xor.cSym := by
  decide +kernel

/-- `ExecError::new(144(%rsp), program, pc, &OutOfMemory)` (3597, 3615, 3795), as `Xor.err_leaves`. -/
public theorem err_leaves : ∀ S ∈ [wErrC.S0, wErrD.S0, wErrF.S0],
    S.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧ S.reg .rdi = some (.ptr 0 152) ∧
    S.reg .rcx = some (.ptr 0 472) ∧ S.reg .rsi = some (.reg .rsi) ∧
    S.reg .rsp = some (.ptr 0 0) ∧ writesWithin S [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 472, 476)] = true ∧
    S.reg .rdx = some (.reg .rdx) := by
  decide +kernel

/-- The errors' copies to the result (`.LBB484_1038`, `_1153`, `_1048`), then the error exit. -/
public theorem errRet_leaves : ∀ S ∈ [wErrCRet.S0, wErrDRet.S0, wErrFRet.S0],
    copiesAt S.mem 1 0 104 152 = true ∧ writesWithin S [(1, 0, 104)] = true ∧
    S.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
