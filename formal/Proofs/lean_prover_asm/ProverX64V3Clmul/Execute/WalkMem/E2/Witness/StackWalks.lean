module

public import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.States
public import ProverX64V3Clmul.Execute.WalkMem.E2.PopCall
public import ProverX64V3Clmul.Execute.WalkMem.HintEntry
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.States
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public meta import ProverX64V3Clmul.Execute.WalkMem.HintEntry
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `WitnessStack` handler (x86-64): the walks

`RHint::WitnessStack { base, len }` (`execute.rs:1104`), from `.LBB484_154` (`928`):

| directive | what |
|---|---|
| `928` | `b = fp + base` (R15), `b + len` past `MAX_CELLS`: `935` |
| `935` | `ExecError::new` with `OutOfMemory` (back at `942`), then the error exit (`7658`) |
| `946` (`.LBB484_157`) | the stream (RBX) against the taken streams' count (`712`): `panic_bounds_check`; else `Stream::pop(2416(%rsp), stream, len)` (back at `956`) |
| `956` | the pop's error: `7189`; no values: the hint loop (`242`); else `967` with the values' pointer in RBX, `24 len` in R14, R13 `0`, RBP the `Mem` |
| `967` (`.LBB484_162`) | value `k` (at RBX + R13) to `1680(%rsp)` and `1024(%rsp)`; the cell `b + k` (R15) below `used`: the lookup `979`, else `Mem::grow` (`1038`) |
| `979`… | the inlined put (`putW`, `Mem::spread`'s word at `1680`) |
| `1013` (`.LBB484_170`) | `k + 1`; back to `967`, or the hint loop (`242`) |
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Witness

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (putS0 lookSG)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (sNone)

@[expose] public section

/-- At the loop's head (`967`): region `5` the value's 24 bytes (RBX + R13, read-only), RBP the
`Mem`; the slots `1680` and `1024` 16-aligned. -/
def sHead : SState :=
  handlerS [24] [5] [(.rbp, .ptr 2 0)] [] [(.bin .add .W64 (.reg .rbx) (.reg .r13), 5, 0)] []
    [alignFactAt 0 1688 16, alignFactAt 0 1032 16]

end

set_option Elab.async false

sym_walk wEnt := run code jt [946, 935] 928 hintS
sym_walk wErr := run code jt [] 935 sNone
sym_walk wErrRet := run code jt [7658, 946] 942 sNone
sym_walk w946 := run code jt [] 946 hintS
sym_walk w956 := run code jt [7189, 242, 967] 956 sNone
sym_walk wHead := run code jt [979, 1038] 967 sHead
sym_walk wNext := run code jt [967, 242] 1013 sNone
-- The inlined put (`putW`).
sym_walk pG := run code jt [] 1038 putS0
sym_walk pGR := run code jt [979] 1043 putS0
sym_walk pL := run code jt [1010, 1019] 979 (lookSG [(.rbp, .ptr 2 0)] (.reg .r15) [1032])
sym_walk pC := run code jt [] 1019 putS0
sym_walk pCR := run code jt [1010, 7935] 1026 putS0
sym_walk pSt := run code jt [7991] 7935 putS0
sym_walk pE := run code jt [7658] 7991 putS0
sym_walk pA := run code jt [1013] 1010 putS0
sym_walk pSR := run code jt [7991, 1013] 1051 putS0

@[expose] public section

/-- **The inlined put's code** in `WitnessStack`: grow `1038` (`.LBB484_173`)/`1043`, lookup `979`
(`.LBB484_163`, the `Mem` in RBP; the word's slot `1024` 16-aligned), the store's cut `1010`
(`.LBB484_169`, AL the `linked` flag), conflict `.LBB484_171` (`1019`, back at `1026`, its `Ok`
`1010`), the error's staging `.LBB484_1157` (`7935`) and exit (`7991`), spread's return `1051`
with its word at `1680(%rsp)`; both continuations `.LBB484_170` (`1013`); the cell in R15. -/
def putW : PutCode where
  iG := 1038
  jP := 8090
  jG := 1043
  iL := 979
  iA := 1010
  iC := 1019
  jC := 1026
  iCok := 1010
  iSt := 7935
  iE := 7991
  jS := 1051
  iN := 1013
  iN2 := 1013
  q := 1024
  qS := 1680
  r := .reg .r15
  mr := .rbp
  rr := .reg .r15
  lk := .rax
  ra := .rcx
  rb := .rax
  e0 := .load 0 1032 8
  e8 := .load 0 1040 8
  e16 := .load 0 1048 8
  rs := [.rbx, .r13, .r14, .r15, .rbp]
  rl := []
  rm := []
  al := [1032]

/-- **The put's walks meet `put_cell`'s checks.** -/
theorem putW_walks : PutWalks putW true where
  wf := by decide +kernel
  grow := ⟨_, pG, by decide +kernel⟩
  growRet := ⟨_, pGR, by decide +kernel⟩
  look := ⟨_, pL, by decide +kernel⟩
  conf := ⟨_, pC, by decide +kernel⟩
  confRet := ⟨_, pCR, by decide +kernel⟩
  stage := ⟨_, pSt, by decide +kernel⟩
  exit := ⟨_, pE, by decide +kernel⟩
  after := ⟨_, pA, by decide +kernel⟩
  spreadRet := ⟨_, pSR, by decide +kernel⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Witness
