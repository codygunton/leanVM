module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.States
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.States
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.States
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
| `946` (`.LBB484_157`) | the stream (RBX) against the taken streams' count (`712`): `panic_bounds_check`; else `Stream::pop(2416(%rsp), stream, len)` (`955`, back at `956`) |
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

set_option Elab.async false

sym_walk wEnt := run code jt [946, 935] 928 hintS
sym_walk wErr := run code jt [] 935 sNone
sym_walk wErrRet := run code jt [7658, 946] 942 sNone
sym_walk w946 := run code jt [8310, 955] 946 hintS
sym_walk w955 := run code jt [] 955 sNone
sym_walk w8310 := run code jt [] 8310 sNone
sym_walk w7189 := run code jt [] 7189 sNone
sym_walk w7195 := run code jt [7658] 7195 sNone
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


public section

/-! ## The leaves -/

/-- **The loop's walks** (`LoopWalks`): the head `967`, the next value `1013`, the put `putW`. -/
theorem loopW : LoopWalks 967 1013 putW :=
  ⟨putW_walks, ⟨_, _, wHead, by unfold HeadLeaf SlotW headLim; decide +kernel⟩,
    ⟨_, _, wNext, by unfold NextLeaf; decide +kernel⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **The pop's return's walk** (`956`, the result at `2416`). -/
theorem poppedW : PoppedWalk 956 7189 967 2416 :=
  ⟨_, _, _, _, w956, by unfold PoppedLeaf; decide +kernel⟩

/-- **`wEnt`'s leaves** (`946`, `935`): nothing written; R15 `fp + base`, RBX, RBP, R14 kept. -/
theorem ent_leaf : wEnt.S0.mem = [] ∧ wEnt.S0.reg .rsp = some (.ptr 0 8) ∧
    wEnt.S0.reg .r15 = some (.bin .add .W64 (.load 0 56 8) (.load 5 4 4)) ∧
    wEnt.S0.reg .rbx = some (.reg .rbx) ∧ wEnt.S0.reg .rbp = some (.ptr 2 0) ∧
    wEnt.S0.reg .r14 = some (.ptr 5 0) := by decide +kernel

/-- **`wErr`'s leaf**: `ExecError::new` with `OutOfMemory`, the program from slot `40`. -/
theorem err_leaf : wErr.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
    wErr.S0.reg .rdi = some (.ptr 0 152) ∧ wErr.S0.reg .rcx = some (.ptr 0 472) ∧
    wErr.S0.reg .rsi = some (.load 0 48 8) ∧ wErr.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wErr.S0 [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 472, 476)] = true ∧
    dxOk wErr.S0 = true := by decide +kernel

/-- **`wErrRet`'s error leaf** (7658). -/
theorem errRet_leaf : copiesAt wErrRet.S0.mem 1 0 104 152 = true ∧
    writesWithin wErrRet.S0 [(1, 0, 104)] = true ∧ wErrRet.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **The pop's walk** (`946`, the result at `2416`, `len` the hint's `u32` at `8`). -/
theorem popW : PopWalk 946 955 956 2416 8 :=
  ⟨⟨8310, _, _, _, w946, by unfold PopLeaf; decide +kernel⟩, _, w955, by unfold PopCallLeaf; decide +kernel⟩

/-- **The pop's error's walks** (`7189`, the fault at `2416`). -/
theorem faultW : FaultWalk 7189 2416 :=
  ⟨_, _, w7189, by decide +kernel, _, w7195, by decide +kernel⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Witness
