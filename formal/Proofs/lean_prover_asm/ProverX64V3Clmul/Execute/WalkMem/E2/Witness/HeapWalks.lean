module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.StackWalks
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.ExitAt
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.StackWalks
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.States
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public meta import ProverX64V3Clmul.Execute.WalkMem.HintEntry
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `WitnessHeap` handler (x86-64): the walks

`RHint::WitnessHeap { ptr, lo, len }` (`execute.rs:1112`), from `.LBB484_100` (`628`):

| directive | what |
|---|---|
| `628` | the pointer's cell `fp + ptr` (EDX) past `MAX_CELLS`: `633`; else `heap_base::<Mem>(2560(%rsp), m, cell, ..)` (back at `652`) |
| `633` | `ExecError::new` with `OutOfMemory` (back at `640`), then the error exit (`7658`) |
| `652` | `heap_base`'s error: `7182`; `b = k + lo` (R15), `b + len` past `MAX_CELLS`: `661`; else `671` |
| `661` | `ExecError::new` with `OutOfMemory` (back at `667`), then the error exit (`7658`) |
| `671` (`.LBB484_109`) | the stream (RBX) against the taken streams' count (`712`): `panic_bounds_check`; else `Stream::pop(2488(%rsp), stream, len)` (`679`, back at `680`) |
| `680` | the pop's error: `7253`; no values: the hint loop (`242`); else `691` with the values' pointer in RBX, `24 len` in R14, R13 `0`, RBP the `Mem` |
| `691` (`.LBB484_114`) | value `k` (at RBX + R13) to `1680(%rsp)` and `1024(%rsp)`; the cell `b + k` (R15) below `used`: the lookup `703`, else `Mem::grow` (`762`) |
| `703`… | the inlined put (`putH`) |
| `737` (`.LBB484_122`) | `k + 1`; back to `691`, or the hint loop (`242`) |
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Witness

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (putS0 lookSG)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (sNone)

set_option Elab.async false

sym_walk hEnt := run code jt [633] 628 hintS
sym_walk hErr := run code jt [] 633 sNone
sym_walk hErrRet := run code jt [7658, 645] 640 sNone
sym_walk h652 := run code jt [7182, 661, 671] 652 hintS
sym_walk hErr2 := run code jt [] 661 sNone
sym_walk hErr2Ret := run code jt [7658, 671] 667 sNone
sym_walk h671 := run code jt [8314, 679] 671 hintS
sym_walk h679 := run code jt [] 679 sNone
sym_walk h8314 := run code jt [] 8314 sNone
sym_walk h7253 := run code jt [] 7253 sNone
sym_walk h7259 := run code jt [7658] 7259 sNone
sym_walk h680 := run code jt [7253, 242, 691] 680 sNone
sym_walk hHead := run code jt [703, 762] 691 sHead
sym_walk hNext := run code jt [691, 242] 737 sNone
-- The inlined put (`putH`).
sym_walk qG := run code jt [] 762 putS0
sym_walk qGR := run code jt [703] 767 putS0
sym_walk qL := run code jt [734, 743] 703 (lookSG [(.rbp, .ptr 2 0)] (.reg .r15) [1032])
sym_walk qC := run code jt [] 743 putS0
sym_walk qCR := run code jt [734, 7935] 750 putS0
sym_walk qA := run code jt [737] 734 putS0
sym_walk qSt := run code jt [7991] 7935 putS0
sym_walk qE := run code jt [7658] 7991 putS0
sym_walk qSR := run code jt [7991, 737] 775 putS0
-- `heap_base`'s error: `ExecError::new` on its fault (`2560(%rsp)`), then the error exit.
sym_walk hFault := run code jt [] 7182 sNone
sym_walk hFaultRet := run code jt [7658] 7188 sNone

@[expose] public section

/-- **The inlined put's code** in `WitnessHeap`: as `putW`, from the lookup `703`: grow `762`/`767`,
the store's cut `734`, conflict `743` (back at `750`), spread's return `775`, both continuations
`737`; the error's staging and exit as `WitnessStack`'s (`7935`, `7991`). -/
def putH : PutCode where
  iG := 762
  jP := 8090
  jG := 767
  iL := 703
  iA := 734
  iC := 743
  jC := 750
  iCok := 734
  iSt := 7935
  iE := 7991
  jS := 775
  iN := 737
  iN2 := 737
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
theorem putH_walks : PutWalks putH true where
  wf := by decide +kernel
  grow := ⟨_, qG, by decide +kernel⟩
  growRet := ⟨_, qGR, by decide +kernel⟩
  look := ⟨_, qL, by decide +kernel⟩
  conf := ⟨_, qC, by decide +kernel⟩
  confRet := ⟨_, qCR, by decide +kernel⟩
  stage := ⟨_, qSt, by decide +kernel⟩
  exit := ⟨_, qE, by decide +kernel⟩
  after := ⟨_, qA, by decide +kernel⟩
  spreadRet := ⟨_, qSR, by decide +kernel⟩

/-! ## The leaves -/

/-- **The loop's walks** (`LoopWalks`): the head `691`, the next value `737`, the put `putH`. -/
theorem loopH : LoopWalks 691 737 putH :=
  ⟨putH_walks, ⟨_, _, hHead, by unfold HeadLeaf SlotW headLim; decide +kernel⟩,
    ⟨_, _, hNext, by unfold NextLeaf; decide +kernel⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **The pop's return's walk** (`680`, the result at `2488`). -/
theorem poppedH : PoppedWalk 680 7253 691 2488 :=
  ⟨_, _, _, _, h680, by unfold PoppedLeaf; decide +kernel⟩

/-- **The pop's walk** (`671`, the result at `2488`, `len` the hint's `u32` at `12`). -/
theorem popH : PopWalk 671 679 680 2488 12 :=
  ⟨⟨8314, _, _, _, h671, by unfold PopLeaf; decide +kernel⟩, _, h679, by unfold PopCallLeaf; decide +kernel⟩

/-- **The pop's error's walks** (`7253`, the fault at `2488`). -/
theorem faultH : FaultWalk 7253 2488 :=
  ⟨_, _, h7253, by decide +kernel, _, h7259, by decide +kernel⟩

/-- **`hEnt`'s leaves**: `heap_base::<Mem>(2560(%rsp), m, fp + ptr, ..)`, the return address
pushed (back at `652`); or `633`, nothing written; RBX, RBP, R14 kept. -/
theorem hEnt_leaf : hEnt.S0.reg .rsp = some (.ptr 0 0) ∧ hEnt.S0.reg .rdi = some (.ptr 0 2568) ∧
    hEnt.S0.reg .rsi = some (.ptr 2 0) ∧
    hEnt.S0.reg .rdx = some (.bin .add .W64 (.load 0 56 8) (.load 5 4 4)) ∧
    hEnt.S0.reg .rbx = some (.reg .rbx) ∧ hEnt.S0.reg .rbp = some (.ptr 2 0) ∧
    hEnt.S0.reg .r14 = some (.ptr 5 0) ∧
    writesWithin hEnt.S0 [(0, 0, 8)] = true ∧ frameFree true [5] [(0, 0, 8)] = true ∧
    hEnt.S1.mem = [] ∧ hEnt.S1.reg .rsp = some (.ptr 0 8) := by heavy_decide

/-- **`hErr`'s leaf**: `ExecError::new` with `OutOfMemory`, the program from slot `72`. -/
theorem hErr_leaf : hErr.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
    hErr.S0.reg .rdi = some (.ptr 0 152) ∧ hErr.S0.reg .rcx = some (.ptr 0 472) ∧
    hErr.S0.reg .rsi = some (.load 0 80 8) ∧ hErr.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin hErr.S0 [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 472, 476)] = true ∧
    dxOk hErr.S0 = true := by heavy_decide

/-- **`hErrRet`'s error leaf** (7658). -/
theorem hErrRet_leaf : copiesAt hErrRet.S0.mem 1 0 104 152 = true ∧
    writesWithin hErrRet.S0 [(1, 0, 104)] = true ∧ hErrRet.S0.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

/-- **`h652`'s leaves**: nothing written; at `671` and `661` R15 `k + lo`, RBX, RBP, R14 kept. -/
theorem h652_leaf : h652.S0.mem = [] ∧ h652.S0.reg .rsp = some (.ptr 0 8) ∧
    h652.S1.mem = [] ∧ h652.S1.reg .rsp = some (.ptr 0 8) ∧
    h652.S1.reg .r15 = some (.bin .add .W64 (.load 0 2572 4) (.load 5 8 4)) ∧
    h652.S1.reg .rbx = some (.reg .rbx) ∧ h652.S1.reg .rbp = some (.ptr 2 0) ∧
    h652.S1.reg .r14 = some (.ptr 5 0) := by heavy_decide

/-- **`hErr2`'s leaf**: `ExecError::new` with `OutOfMemory`, the program from slot `40`. -/
theorem hErr2_leaf : hErr2.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
    hErr2.S0.reg .rdi = some (.ptr 0 152) ∧ hErr2.S0.reg .rcx = some (.ptr 0 472) ∧
    hErr2.S0.reg .rsi = some (.load 0 48 8) ∧ hErr2.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin hErr2.S0 [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 472, 476)] = true ∧
    dxOk hErr2.S0 = true := by heavy_decide

/-- **`hErr2Ret`'s error leaf** (7658). -/
theorem hErr2Ret_leaf : copiesAt hErr2Ret.S0.mem 1 0 104 152 = true ∧
    writesWithin hErr2Ret.S0 [(1, 0, 104)] = true ∧ hErr2Ret.S0.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

/-- **`hFault`'s leaf**: `ExecError::new` into slot `144` on the fault at slot `2560`, the program
from slot `40`; only the return address written. -/
theorem hFault_leaf : hFault.S0.reg .rdi = some (.ptr 0 152) ∧
    hFault.S0.reg .rcx = some (.ptr 0 2568) ∧ hFault.S0.reg .rsi = some (.load 0 48 8) ∧
    hFault.S0.reg .rsp = some (.ptr 0 0) ∧ writesWithin hFault.S0 [(0, 0, 8)] = true ∧
    frameFree true [] [(0, 0, 8)] = true ∧ dxOk hFault.S0 = true := by heavy_decide

/-- **`hFaultRet`'s leaf**: the error exit, the error copied from slot `144`. -/
theorem hFaultRet_leaf : ∃ lv, run ExecuteMem.code jt [7658] 7188 sNone = some lv ∧
    lv.all (exitLeafOk 144 []) = true :=
  ⟨_, hFaultRet, by decide +kernel⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Witness
