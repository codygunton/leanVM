module

public import ProverX64V3Clmul.Execute.WalkMem.E1.FrameAddress.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E1.FrameAddress.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `FrameAddress` handler (x86-64): the walks (`FrameAddress.States`)

Each walk reaches at most one call's return (the panics' `8290` where there is no other call).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E1.FrameAddress

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

set_option Elab.async false

-- The entry to the check's outcomes: the error (`379`), the extend (`3095`), the product (`399`).
sym_walk wEnt := run code jt [379, 3095, 399] 374 sEnt

-- The error: the call of `ExecError::new`.
sym_walk wErr := run code jt [] 379 sNone

-- After `ExecError::new`: the error copied to the result, at the error exit.
sym_walk wErrRet := run code jt [7658, 391] 386 sNone

-- The call of `GPow::extend`.
sym_walk wExt := run code jt [] 3095 sNone

-- After `GPow::extend`: the bounds check, to the product.
sym_walk wExtRet := run code jt [399] 3101 sNone

-- The product and the home slot, to the tag test.
sym_walk wProd := run code jt [427] 399 s399

-- The tag test.
sym_walk wTag := run code jt [1197, 435] 427 s427

-- The probe loop.
sym_walk wLoop := run code jt [1197, 435, 242] 435 s435

-- The call of `Index::insert`.
sym_walk wIns := run code jt [] 1197 sNone

-- After `Index::insert`: the next hint.
sym_walk wInsRet := run code jt [242] 1202 sNone

public section

/-! ## The leaves -/

/-- The product's leaf at the tag test: `g^k` in RAX, the home slot in R15, the mix past the slot's
bits in R8, the tags, `n` and `n - 1` in RSI, RDI, RCX; nothing written. -/
theorem prod_leaf : wProd.S1.reg .rax = some prodS ∧ wProd.S1.reg .r8 = some tagShS ∧
    wProd.S1.reg .r15 = some homeS ∧ wProd.S1.reg .rsi = some (.load 2 104 8) ∧
    wProd.S1.reg .rdi = some nS ∧
    wProd.S1.reg .rcx = some (.bin .add .W64 nS (.lit 18446744073709551615)) ∧
    wProd.S1.reg .rdx = some (.reg .rdx) ∧ wProd.S1.reg .rbp = some (.ptr 2 0) ∧
    wProd.S1.reg .rsp = some (.ptr 0 8) ∧ wProd.S1.mem = [] := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.WalkMem.E1.FrameAddress
