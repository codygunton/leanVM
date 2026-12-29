module

public import ProverX64V3Clmul.Execute.WalkMem.E1.FrameAddress.States
public import ProverX64V3Clmul.Execute.WalkMem.E1.Note
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E1.FrameAddress.States
public meta import ProverX64V3Clmul.Execute.WalkMem.E1.Note
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `FrameAddress` handler (x86-64): the walks (`FrameAddress.States`)

Each walk's leaves are checked here (`decide +kernel` in the walk's own module).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E1.FrameAddress

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

set_option Elab.async false

-- The entry to the check's outcomes: the error (`379`), `GPow::extend`'s block (`3095`), the
-- product (`399`).
sym_walk wEnt := run code jt [379, 3095, 399] 374 hintS

-- The error: the call of `ExecError::new`.
sym_walk wErr := run code jt [] 379 sNone

-- After `ExecError::new`: the error copied to the result, at the error exit.
sym_walk wErrRet := run code jt [7658, 391] 386 sNone

-- The call of `GPow::extend`.
sym_walk wExt := run code jt [] 3095 sNone

-- After `GPow::extend`: the bounds check, to the product.
sym_walk wExtRet := run code jt [399] 3101 sNone

-- The product and the home slot, to the tag test.
sym_walk wProd := run code jt [427] 399 sProd

-- The tag test.
sym_walk wTag := run code jt [1197, 435] 427 sTagF

-- The probe loop.
sym_walk wLoop := run code jt [1197, 435, 242] 435 sLoopF

-- The call of `Index::insert`.
sym_walk wIns := run code jt [] 1197 sNone

-- After `Index::insert`: the next hint.
sym_walk wInsRet := run code jt [242] 1202 sNone

public section

/-! ## The leaves -/

/-- `K = fp + offset` (`48(%rsp)` plus the hint's `4`). -/
@[expose] def kS : Sym := .bin .add .W64 (.load 0 56 8) (.load 5 4 4)

/-- `K` below `MAX_CELLS`. -/
@[expose] def kC : SBool := .cmp .ult .W64 kS (.lit 268435456)

/-- `K`'s stride not covered: `K >> 6` (32 bits) at or past the strides' count. -/
@[expose] def strideC : SBool :=
  .not (.cmp .ult .W64 (.bin .shr .W32 kS (.lit 6)) (.load 2 64 8))

/-- **`wEnt`'s leaves**: `K` not covered (`S0`, 3095; also `399`, covered); the panic (`S1`); `K`
past `MAX_CELLS` (`S2`, 379). Nothing written; EDX `K`, R15 `K >> 6`, RBP the `Mem`. -/
theorem ent_leaf :
    E2.quietLeaf [] wEnt.S0 = true ∧ wEnt.S0.reg .rdx = some (.un .trunc .W32 kS) ∧
    wEnt.S0.reg .r15 = some (.bin .shr .W32 kS (.lit 6)) ∧ wEnt.S0.reg .rbp = some (.ptr 2 0) ∧
    E2.quietLeaf [] wEnt.S2 = true := by
  decide +kernel

/-- **`wErr`'s leaf**: `ExecError::new` with `OutOfMemory`, the program from slot `72`. -/
theorem err_leaf : wErr.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
    wErr.S0.reg .rdi = some (.ptr 0 152) ∧ wErr.S0.reg .rcx = some (.ptr 0 472) ∧
    wErr.S0.reg .rsi = some (.load 0 80 8) ∧ wErr.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wErr.S0 [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 472, 476)] = true ∧
    dxOk wErr.S0 = true := by decide +kernel

/-- **`wErrRet`'s error leaf** (7658): the result's 104 bytes copied from slot `144`. -/
theorem errRet_leaf : copiesAt wErrRet.S0.mem 1 0 104 152 = true ∧
    writesWithin wErrRet.S0 [(1, 0, 104)] = true ∧ wErrRet.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **`GPow::extend`'s call** (`3095`): RDI `ma + 48`, RSI EDX's `K`; R15 kept. -/
theorem ext_leaf : E2.CallWalk 3095 ProverX64V3Clmul.Hints.gpowExtendLabel 3101 [.r15] wExt.S0 ∧
    wExt.S0.reg .rdi = some (.ptr 2 48) ∧ wExt.S0.reg .rsi = some (.reg .rdx) ∧
    wExt.S0.reg .rbx = some (.reg .rdx) :=
  ⟨⟨wExt, by decide +kernel⟩, by decide +kernel⟩

/-- **`wExtRet`'s leaf** (399): nothing written; EDX the saved `K` (RBX), RBP the `Mem`, R15
kept. -/
theorem extRet_leaf : E2.quietLeaf [.r15] wExtRet.S0 = true ∧
    wExtRet.S0.reg .rdx = some (.reg .rbx) ∧ wExtRet.S0.reg .rbp = some (.ptr 2 0) := by
  decide +kernel

/-- The registers the probe keeps: `K` (EDX) and the callee-saved ones but RBP, R15. -/
@[expose] def kp : List Reg64 := [.rdx, .rbx, .r12, .r13, .r14]

/-- **The product's leaf** (427): nothing written; `g^K` in RAX, the home slot in R15, the tag
bit's shift in R8, the mask in RCX, `n` in RDI, the tags in RSI, RBP the `Mem`, `kp` kept. -/
theorem prod_leaf : E2.quietLeaf kp wProd.S1 = true ∧
    wProd.S1.reg .rax = some (E4.Deref.Modes.powS kLo) ∧
    wProd.S1.reg .r8 = some (E4.Deref.Modes.tagShS kLo) ∧
    wProd.S1.reg .r15 = some (E4.Deref.Modes.homeS kLo) ∧
    wProd.S1.reg .rcx = some E4.Deref.Modes.maskS ∧ wProd.S1.reg .rsi = some (.load 2 104 8) ∧
    wProd.S1.reg .rdi = some (.load 2 88 8) ∧ wProd.S1.reg .rbp = some (.ptr 2 0) := by
  decide +kernel

/-- **`GPow::note`'s inlined probe**: the tag test `427` (RSI the tags, R15 the home slot, RDI
`n`, R8 the shift, RBP the `Mem`), the loop `435` (RSI the slots), `Index::insert`'s block
`1197` (back at `1202`), the end `242`; `K` in EDX. -/
@[expose] def noteF : E1.NoteCode where
  iT := 427
  iL := 435
  iI := 1197
  jI := 1202
  iB := 242
  jP := 8290
  tR := .rsi
  iR := .r15
  nR := .rdi
  shR := .r8
  pR := .rsi
  mR := .rbp
  kS := .reg .rdx
  kp := kp
  ks := [.rbx, .r12, .r13, .r14]

/-- **The probe's walks meet `note_step`'s checks.** -/
theorem noteF_walks : E1.NoteWalks noteF where
  tag := ⟨_, _, wTag, by decide +kernel⟩
  loop := ⟨_, _, wLoop, by decide +kernel⟩
  ins := ⟨_, ⟨wIns, by decide +kernel⟩, by decide +kernel⟩
  ret := .inr ⟨_, wInsRet, by decide +kernel⟩
  ks := by decide +kernel

end

end ProverX64V3Clmul.Execute.WalkMem.E1.FrameAddress
