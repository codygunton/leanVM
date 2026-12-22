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

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
