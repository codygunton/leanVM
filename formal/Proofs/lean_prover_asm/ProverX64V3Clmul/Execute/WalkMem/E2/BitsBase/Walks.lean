module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.Bridge
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public import ProverX64V3Clmul.Execute.WalkMem.Leaf

/-!
# `walk::<Mem>`'s `bits_base` failures (x86-64): the walks

The hints that call `bits_base` (`BitDecompose`, `BitDecomposeExp`, `DigitDecomposeExp`,
`WindowsExp`, `Log2Ceil`) share their failures' code:

| directive | what |
|---|---|
| `7096` (`.LBB484_1043`) | the run past `MAX_CELLS`: the fault `OutOfMemory` (tag `6`), `.LBB484_1090` |
| `7551` (`.LBB484_1089`) | `heap_base`'s error, its fault from `144(%rsp)` (`752(%rsp)`, tag EAX), `.LBB484_1090` |
| `7557` (`.LBB484_1090`) | the fault at `464(%rsp)`: `ExecError::new(144(%rsp), …)`, back at `7571` |
| `7571` | `.LBB484_1028`: the error copied to the result, then the error exit `7658` |
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

set_option Elab.async false

/-- The fixed regions alone. -/
@[expose] public def sNone : SState := handlerS [] [] [] []

sym_walk wOom := run code jt [] 7096 sNone
sym_walk wHeapErr := run code jt [] 7551 sNone
sym_walk wRet := run code jt [7658] 7571 sNone

public section

/-- The fault's ranges the walks write: the return address, the fault's 72 bytes (slot `464`). -/
def oomLim : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 472, 544)]

/-- `heap_base`'s error's ranges: also its copy at `752(%rsp)` and the fault's payload at
`1408(%rsp)`. -/
def heapLim : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 472, 544), (0, 760, 824), (0, 1416, 1424)]

/-- **`wOom`'s leaf**: `ExecError::new` into slot `144` with the fault at slot `464`, its tag `6`,
the program from slot `40`. -/
theorem oom_leaf : wOom.S0.reg .rdi = some (.ptr 0 152) ∧ wOom.S0.reg .rcx = some (.ptr 0 472) ∧
    wOom.S0.reg .rsi = some (.load 0 48 8) ∧ wOom.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wOom.S0 oomLim = true ∧ frameFree true [] oomLim = true ∧
    (List.range 4).all (fun t ↦ findWrite 0 (472 + t) wOom.S0.mem == some (.lit 6, t)) = true ∧
    dxOk wOom.S0 = true := by
  decide +kernel

/-- **`wHeapErr`'s leaf**: as `wOom`'s, the fault's tag `heap_base`'s (EAX at `7551`). -/
theorem heapErr_leaf : wHeapErr.S0.reg .rdi = some (.ptr 0 152) ∧
    wHeapErr.S0.reg .rcx = some (.ptr 0 472) ∧ wHeapErr.S0.reg .rsi = some (.load 0 48 8) ∧
    wHeapErr.S0.reg .rsp = some (.ptr 0 0) ∧ writesWithin wHeapErr.S0 heapLim = true ∧
    frameFree true [] heapLim = true ∧
    (List.range 4).all (fun t ↦
      findWrite 0 (472 + t) wHeapErr.S0.mem == some (.un .trunc .W32 (.reg .rax), t)) = true ∧
    dxOk wHeapErr.S0 = true := by
  decide +kernel

/-- **`wRet`'s leaf** (7658): the result's 104 bytes copied from slot `144`; RSP back. -/
theorem ret_leaf : copiesAt wRet.S0.mem 1 0 104 152 = true ∧
    writesWithin wRet.S0 [(1, 0, 104)] = true ∧ wRet.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase
