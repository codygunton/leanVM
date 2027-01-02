module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.States
public import ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow.Loop
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.States
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.HintEntry
public meta import ProverX64V3Clmul.Execute.WalkMem.HintEntry
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.WalkMem.E2.GetWord
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.GetWord
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell
public import ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp.Dlog
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public meta import ProverX64V3Clmul.Execute.GPowLoop
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `DigitDecomposeExp` handler (x86-64): the walks

`RHint::DigitDecomposeExp { value, dst, nbits, ndigits, digit_bits, start, start_cell }`
(`execute.rs:1201`). Directives of `ExecuteMem.code`:

| directive | what |
|---|---|
| `343` (`.LBB484_43`) | the entry: the value's cell `fp + value` (past `MAX_CELLS`: `348`, back at `355`) |
| `360` (`.LBB484_47`), `364`, `1448` | `Mem::get`, to the `cmove` at `1454` |
| `1454` | `in_k` (`NotInK`: `7122`, back at `7136`), `bounded_dlog(x, nbits)` (back at `1465`) |
| `1465` | `None`: `NotAGPower` (`7228`, back at `7239`); `n` to slots `112`, `720`; `start_cell`: none, `2628` (EBX `start`); else its cell (past `MAX_CELLS`: `1477`, back at `1483`) |
| `1487` (`.LBB484_228`), `1492`, `2609` | `Mem::get` of the start's cell, to `2615` |
| `2615` | `in_k` (`7572`, back at `7585`), `bounded_dlog(y, 7)` (back at `2625`) |
| `2625` | `None`: `NotAGPower` (`7629`, back at `7640`); else EBX its low word, `2628` |
| `2628` (`.LBB484_438`) | `bits_base(dst, ndigits)`: a frame run (`7105` past `MAX_CELLS`) or a heap run (`heap_base`, back at `2642`; its error `7846`); `2656` with R13 the base, R15 `ndigits` |
| `2656` (`.LBB484_445`) | the mask to slot `1000`; `ndigits = 0`: `242`; else `start` to `424`, `ndigits` to `1008`, R15 `0` |
| `2672` (`.LBB484_447`) | the head: `from = start + digit_bits · j`; past `127` or the digit `0`: `2731` (RBP `1`); else `g_pow` (`2716`, `2692`) |
| `2731` (`.LBB484_453`) | the put (`putD`) of `g^d` at `bb + j`; continuations `2772`, `2811`: `j + 1`, `2672` or `242` |
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (sNone sHint)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp (sWord sAlign)
open ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow (powS)
open ProverX64V3Clmul.Execute.GPowLoop (PowCode PowWalks keeps)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp (FaultCall FaultRet notKC NLeaf)

set_option Elab.async false

sym_walk wEnt := run code jt [348, 360] 343 hintS
sym_walk wErr := run code jt [] 348 sNone
sym_walk wErrRet := run code jt [7658, 360] 355 sNone
sym_walk w360 := run code jt [364, 1448] 360 hintS
sym_walk w364 := run code jt [1454] 364 sHit
sym_walk w1448 := run code jt [1454] 1448 hintS
sym_walk w1454 := run code jt [7122] 1454 sWord
sym_walk w7122 := run code jt [] 7122 sNone
sym_walk w7136 := run code jt [7658] 7136 sAlign
sym_walk w1465 := run code jt [7228, 2628, 1477, 1487] 1465 sHint
sym_walk w7228 := run code jt [] 7228 sNone
sym_walk w7239 := run code jt [7658] 7239 sNone
sym_walk wErr2 := run code jt [] 1477 sNone
sym_walk wErr2Ret := run code jt [7658, 1487] 1483 sNone
sym_walk w1487 := run code jt [1492, 2609] 1487 hintS
sym_walk w1492 := run code jt [2615] 1492 (sHitX [.rdx])
sym_walk w2609 := run code jt [2615] 2609 hintS
sym_walk w2615 := run code jt [7572] 2615 sWord
sym_walk w7572 := run code jt [] 7572 sNone
sym_walk w7585 := run code jt [7658] 7585 sAlign
sym_walk w2625 := run code jt [7629, 2628] 2625 sHint
sym_walk w7629 := run code jt [] 7629 sNone
sym_walk w7640 := run code jt [7658] 7640 sNone
sym_walk w2628 := run code jt [7105, 2656] 2628 sHint
sym_walk w2642 := run code jt [7846, 7105, 2656] 2642 sHint
sym_walk w7105 := run code jt [] 7105 sNone
sym_walk w7846 := run code jt [] 7846 sNone
sym_walk w7866 := run code jt [7658] 7866 sNone
sym_walk w2656 := run code jt [2672, 242] 2656 sHint
sym_walk w2672 := run code jt [2716, 2731] 2672 sHint
sym_walk wPowM := run code jt [2692] 2716 powS
sym_walk wPowS := run code jt [2716, 2731] 2692 powS
sym_walk w2731 := run code jt [2740, 2795] 2731 sNone
sym_walk w2772 := run code jt [2672, 242] 2772 sNone
sym_walk w2811 := run code jt [2672, 242] 2811 sNone
sym_walk pG := run code jt [] 2795 putS0
sym_walk pGR := run code jt [2740] 2800 putS0
sym_walk pL := run code jt [2768, 2776] 2740 (lookS .r14 .rbx)
sym_walk pC := run code jt [] 2776 putS0
sym_walk pCR := run code jt [2768, 7935] 2783 putS0
sym_walk pSt := run code jt [7991] 7935 putS0
sym_walk pE := run code jt [7658] 7991 putS0
sym_walk pA := run code jt [2772] 2768 putS0
sym_walk pSR := run code jt [7991, 2811] 2808 putS0


public section

/-! ## The entry and the value -/

/-- **The entry's walk** checks the value's cell (`E2.cell_entry`). -/
theorem wEnt_cell : CellWalk 343 360 348 := ⟨_, wEnt, by decide +kernel⟩

/-- **`Mem::get`'s walks** (`E2.get_word`), to the `cmove`'s cut at 1454. -/
theorem get_walks : GetWalks 360 364 1448 1454 :=
  ⟨⟨_, w360, by decide +kernel⟩, ⟨_, _, _, _, w364, by decide +kernel⟩,
    ⟨_, w1448, by decide +kernel⟩⟩

/-- **`wErr`'s leaf**: `ExecError::new` with `OutOfMemory`, the program from slot `72`. -/
theorem err_leaf : wErr.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
    wErr.S0.reg .rdi = some (.ptr 0 152) ∧ wErr.S0.reg .rcx = some (.ptr 0 472) ∧
    wErr.S0.reg .rsi = some (.load 0 80 8) ∧ wErr.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wErr.S0 [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 472, 476)] = true ∧
    dxOk wErr.S0 = true := by heavy_decide

/-- **`wErrRet`'s error leaf** (7658): the result's 104 bytes copied from slot `144`. -/
theorem errRet_leaf : copiesAt wErrRet.S0.mem 1 0 104 152 = true ∧
    writesWithin wErrRet.S0 [(1, 0, 104)] = true ∧ wErrRet.S0.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

/-- **The value's `in_k` and `bounded_dlog(x, nbits)`** (1454, the hint's `nbits` at `8`). -/
theorem dlog1_walk : DlogWalk 1454 7122 7136 1465 (.load 6 8 4) :=
  ⟨⟨_, _, w1454, by decide +kernel⟩, ⟨_, w7122, by unfold FaultCall; decide +kernel⟩,
    ⟨_, w7136, by unfold FaultRet; decide +kernel⟩⟩

/-! ## `bounded_dlog`'s results and the start -/

/-- `bounded_dlog`'s result is `None`: the tag's low bit (slot `752`) clear. -/
@[expose] def noneC : SBool := .cmp .eq .W8 (.bin .and .W8 (.load 0 760 1) (.lit 1)) (.lit 0)

/-- `start_cell` is `None` (its tag byte, the hint's `32`). -/
@[expose] def noCellC : SBool := .cmp .eq .W8 (.load 5 32 1) (.lit 0)

/-- The start's cell `fp + c` (the hint's `36`). -/
@[expose] def startCellS : Sym := .bin .add .W64 (.load 0 56 8) (.load 5 36 4)

/-- `n`'s writes: its low word to slot `112`, its high word to slot `720`. -/
@[expose] def nLim : List (Nat × Nat × Nat) := [(0, 120, 128), (0, 728, 736)]

/-- **`w1465`'s leaves**: `None` (`S0`, 7228), nothing written; else `n`'s low word (slot `768`)
to slot `112` and its high word (slot `776`) to slot `720`, and `start_cell` `None` (`S1`, 2628,
EBX `start`) or its cell (`S2`, RAX `fp + c`: 1487 below `MAX_CELLS`, 1477 past); R14 the hint. -/
theorem w1465_leaf :
    w1465.S0.mem = [] ∧ w1465.S0.reg .rsp = some (.ptr 0 8) ∧
    (∀ S ∈ [w1465.S1, w1465.S2], writesWithin S nLim = true ∧
      (∀ i < 8, findWrite 0 (120 + i) S.mem = some (.load 0 776 8, i)) ∧
      (∀ i < 8, findWrite 0 (728 + i) S.mem = some (.load 0 784 8, i)) ∧
      S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r14 = some (.ptr 5 0) ∧ S.reg .rbp = some (.reg .rbp)) ∧
    frameFree true [5] nLim = true ∧
    w1465.S1.reg .rbx = some (.load 5 20 4) ∧ w1465.S2.reg .rax = some startCellS := by
  heavy_decide

/-- **`NotAGPower`'s call** (7228): tag `3`. -/
theorem notPow_leaf : FaultCall w7228.S0 (.lit 3) := by unfold FaultCall; decide +kernel

/-- **`NotAGPower`'s return** (from 7239). -/
theorem notPowRet_leaf : FaultRet w7239.S0 [(0, 472, 552)] := by unfold FaultRet; decide +kernel

/-- **`wErr2`'s leaf**: the start's cell past `MAX_CELLS`, `ExecError::new` with `OutOfMemory`. -/
theorem err2_leaf : wErr2.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
    wErr2.S0.reg .rdi = some (.ptr 0 152) ∧ wErr2.S0.reg .rcx = some (.ptr 0 472) ∧
    wErr2.S0.reg .rsi = some (.load 0 80 8) ∧ wErr2.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wErr2.S0 [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 472, 476)] = true ∧
    dxOk wErr2.S0 = true := by heavy_decide

/-- **`wErr2Ret`'s error leaf** (7658). -/
theorem err2Ret_leaf : copiesAt wErr2Ret.S0.mem 1 0 104 152 = true ∧
    writesWithin wErr2Ret.S0 [(1, 0, 104)] = true ∧ wErr2Ret.S0.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

/-- **`Mem::get`'s walks** of the start's cell, to the `cmove`'s cut at 2615 (RDX the `Mem`). -/
theorem get2_walks : GetWalks 1487 1492 2609 2615 [.rdx] :=
  ⟨⟨_, w1487, by decide +kernel⟩, ⟨_, _, _, _, w1492, by decide +kernel⟩,
    ⟨_, w2609, by decide +kernel⟩⟩

/-- **The start's `in_k` and `bounded_dlog(y, 7)`** (2615). -/
theorem dlog2_walk : DlogWalk 2615 7572 7585 2625 (.lit 7) :=
  ⟨⟨_, _, w2615, by decide +kernel⟩, ⟨_, w7572, by unfold FaultCall; decide +kernel⟩,
    ⟨_, w7585, by unfold FaultRet; decide +kernel⟩⟩

/-- **`w2625`'s leaves**, nothing written: `None` (`S0`, 7629); else (`S1`, 2628) EBX the start,
the result's low `u32` (slot `768`); R14 the hint. -/
theorem w2625_leaf :
    w2625.S0.mem = [] ∧ w2625.S0.reg .rsp = some (.ptr 0 8) ∧
    w2625.S1.mem = [] ∧ w2625.S1.reg .rsp = some (.ptr 0 8) ∧
    w2625.S1.reg .rbx = some (.load 0 776 4) ∧ w2625.S1.reg .r14 = some (.ptr 5 0) ∧
    w2625.S1.reg .rbp = some (.reg .rbp) := by
  heavy_decide

/-- **The start's `NotAGPower`'s call** (7629): tag `3`. -/
theorem notPow2_leaf : FaultCall w7629.S0 (.lit 3) := by unfold FaultCall; decide +kernel

/-- **The start's `NotAGPower`'s return** (from 7640). -/
theorem notPow2Ret_leaf : FaultRet w7640.S0 [(0, 472, 552)] := by unfold FaultRet; decide +kernel

/-! ## `bits_base` -/

/-- `fp + off` (or `fp + ptr`), the hint's `28`. -/
@[expose] def fpOffS : Sym := .bin .add .W64 (.load 0 56 8) (.load 5 28 4)

/-- A frame run's end `ndigits + fp + off`. -/
@[expose] def frameEndS : Sym := .bin .add .W64 (.load 5 12 4) fpOffS

/-- `bits_base`'s tag test: `dst` is not `Heap` (its tag at the hint's `24`). -/
@[expose] def stackD : SBool := (SBool.cmp .eq .W32 (.load 5 24 4) (.lit 1)).not

/-- **`w2628`'s leaves**, nothing written but the call's return address: a frame run (`S0`: 7105
past `MAX_CELLS`, 2656 within) with R13 `fp + off`; a heap run's cell past `MAX_CELLS` (`S1`,
7105); `heap_base::<Mem>(144(%rsp), m, fp + ptr, what)` (`S2`). R15 `ndigits`, R14 the hint, RBX
kept throughout. -/
theorem w2628_leaf :
    (∀ S ∈ [w2628.S0, w2628.S1], S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8)) ∧
    w2628.S0.reg .r13 = some fpOffS ∧ w2628.S0.reg .r15 = some (.load 5 12 4) ∧
    (∀ S ∈ [w2628.S0, w2628.S2], S.reg .r14 = some (.ptr 5 0) ∧ keeps [.rbx, .rbp] S = true) ∧
    writesWithin w2628.S2 [(0, 0, 8)] = true ∧ frameFree true [5] [(0, 0, 8)] = true ∧
    w2628.S2.reg .rsp = some (.ptr 0 0) ∧ w2628.S2.reg .rdi = some (.ptr 0 152) ∧
    w2628.S2.reg .rsi = some (.ptr 2 0) ∧ w2628.S2.reg .rdx = some (.un .trunc .W32 fpOffS) ∧
    w2628.S2.reg .r15 = some (.load 5 12 4) := by
  heavy_decide

/-- **`w2642`'s leaves**, nothing written: `heap_base`'s error (`S0`, 7846, EAX its tag); the
run past `MAX_CELLS` (`S1`, 7105); else (`S2`, 2656) R13 `heap_base`'s cell, R15 `ndigits`, R14
the hint; RBX kept. -/
theorem w2642_leaf :
    (∀ S ∈ [w2642.S0, w2642.S1, w2642.S2], S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8)) ∧
    w2642.S0.reg .rax = some (.load 0 152 4) ∧
    w2642.S2.reg .r13 = some (.load 0 156 4) ∧ w2642.S2.reg .r15 = some (.load 5 12 4) ∧
    w2642.S2.reg .r14 = some (.ptr 5 0) ∧ keeps [.rbx, .rbp] w2642.S2 = true := by
  heavy_decide

/-- **The `OutOfMemory`'s call** (7105): tag `6`. -/
theorem oom_leaf : FaultCall w7105.S0 (.lit 6) := by unfold FaultCall; decide +kernel

/-- `heap_base`'s error's ranges (`.LBB484_1149`): the return address, the fault (slot `464`),
its copy at `752(%rsp)` and its payload at `1256(%rsp)`. -/
@[expose] def heapLimD : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 472, 544), (0, 760, 824), (0, 1264, 1268)]

/-- **`heap_base`'s error's call** (7846): the fault's tag `heap_base`'s (EAX). -/
theorem heapErr_leaf : w7846.S0.reg .rdi = some (.ptr 0 152) ∧
    w7846.S0.reg .rcx = some (.ptr 0 472) ∧ w7846.S0.reg .rsi = some (.load 0 48 8) ∧
    w7846.S0.reg .rsp = some (.ptr 0 0) ∧ writesWithin w7846.S0 heapLimD = true ∧
    frameFree true [] heapLimD = true ∧
    (List.range 4).all (fun t ↦
      findWrite 0 (472 + t) w7846.S0.mem == some (.un .trunc .W32 (.reg .rax), t)) = true ∧
    dxOk w7846.S0 = true := by
  heavy_decide

/-- **The fault's return** (`.LBB484_1028`, from 7866). -/
theorem faultRet_leaf : FaultRet w7866.S0 [] := by unfold FaultRet; decide +kernel

/-! ## The digits' loop -/

/-- The mask `-1 << digit_bits` (`0` past bit `63`), `digit_bits`'s low byte (the hint's `16`). -/
@[expose] def maskS : Sym :=
  .ite (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 5 16 1)) (.lit 64)) (.lit 0))
    (.bin .shl .W64 (.lit 18446744073709551615) (.un (.zext .W8) .W32 (.load 5 16 1))) (.lit 0)

/-- At 242: the base's `u32` (R13) to slot `1256`. -/
@[expose] def endLimD : List (Nat × Nat × Nat) := [(0, 1264, 1268)]

/-- `w2656`'s writes at 2672: the mask to slot `1000`, `ndigits` to `1008`, the start to `424`. -/
@[expose] def loopLim : List (Nat × Nat × Nat) := [(0, 1008, 1024), (0, 432, 440)]

/-- **`w2656`'s leaves**: `ndigits = 0` (`S0`, 242), the base to slot `1256`, the mask to `1000`;
else (`S1`, 2672) the mask to slot `1000`, `ndigits` (R15) to `1008`, the start (EBX) to `424`, R15
`0`, R14 the hint; R13 kept. -/
theorem w2656_leaf :
    writesWithin w2656.S0 ((0, 1008, 1016) :: endLimD) = true ∧
    frameFree true [5] ((0, 1008, 1016) :: endLimD) = true ∧ w2656.S0.reg .rsp = some (.ptr 0 8) ∧
    writesWithin w2656.S1 loopLim = true ∧ frameFree true [5] loopLim = true ∧
    (∀ i < 8, findWrite 0 (1008 + i) w2656.S1.mem = some (maskS, i)) ∧
    (∀ i < 8, findWrite 0 (1016 + i) w2656.S1.mem = some (.un .trunc .W32 (.reg .r15), i)) ∧
    (∀ i < 8, findWrite 0 (432 + i) w2656.S1.mem = some (.un .trunc .W32 (.reg .rbx), i)) ∧
    w2656.S1.reg .rsp = some (.ptr 0 8) ∧ w2656.S1.reg .r15 = some (.lit 0) ∧
    w2656.S1.reg .r14 = some (.ptr 5 0) ∧ keeps [.r13] w2656.S1 = true := by
  heavy_decide

/-- `from = start + digit_bits · j` (slot `424`, the hint's `16`, R15 `j`). -/
@[expose] def frS : Sym := .bin .add .W64 (.load 0 432 8) (.bin .mul .W64 (.load 5 16 4) (.reg .r15))

/-- `n >>> from`'s low word, `from < 128` (slots `112`, `720`). -/
@[expose] def shrS : Sym :=
  .ite (SBool.cmp .eq .W8 (.bin .and .W8 frS (.lit 64)) (.lit 0))
    (.tern .shrd .W64 (.load 0 120 8) (.load 0 728 8) frS) (.bin .shr .W64 (.load 0 728 8) frS)

/-- The digit: `n >>> from` masked (slot `1000`'s complement). -/
@[expose] def digS : Sym := .bin .and .W64 (.un .not .W64 (.load 0 1008 8)) shrS

/-- `from` past `127`. -/
@[expose] def bigC : SBool :=
  (SBool.cmp .ult .W64 frS (.lit 127)).not.and (SBool.cmp .eq .W64 frS (.lit 127)).not

/-- The digit is `0`. -/
@[expose] def zeroDC : SBool := .cmp .eq .W64 digS (.lit 0)

/-- **`w2672`'s leaves**, nothing written, RBP `1`: `from` past `127` (`S0`) or the digit `0`
(`S1`), at 2731; else (`S2`, `g_pow`'s loop at 2716) RAX the digit, RCX `0`, RDX `2`; R14 the hint;
RBX, R13, R15 kept. -/
theorem w2672_leaf :
    (∀ S ∈ [w2672.S0, w2672.S1, w2672.S2], S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧
      S.reg .rbp = some (.lit 1) ∧ S.reg .r14 = some (.ptr 5 0) ∧
      keeps [.rbx, .r13, .r15] S = true) ∧
    w2672.S2.reg .rax = some digS ∧ w2672.S2.reg .rcx = some (.lit 0) ∧
    w2672.S2.reg .rdx = some (.lit 2) := by
  heavy_decide

/-- **`g_pow`'s loop** in `DigitDecomposeExp`: the bit's test 2716, the square 2692, the end
2731; the base RDX, the result RBP; RBX, R13, R14, R15 kept. -/
@[expose] def powD : PowCode := ⟨2716, 2692, 2731, .rdx, .rbp, [.rbx, .r13, .r14, .r15]⟩

/-- **`g_pow`'s walks meet `pow_run`'s checks.** -/
theorem powD_walks : PowWalks code jt powS powD :=
  ⟨⟨_, _, wPowM, by decide +kernel⟩, ⟨_, wPowS, by decide +kernel⟩⟩

/-- The cell `bb + j` (R13, R15), `u32`. -/
@[expose] def cellD : Sym := .un .trunc .W32 (.bin .add .W64 (.reg .r15) (.reg .r13))

/-- `used ≤ bb + j`. -/
@[expose] def growD : SBool :=
  .or (.cmp .ult .W64 (.load 2 736 8) cellD) (.cmp .eq .W64 (.load 2 736 8) cellD)

/-- `w2731`'s writes: the put's word at `1024`. -/
@[expose] def w2731Lim : List (Nat × Nat × Nat) := [(0, 1032, 1056)]

/-- **`w2731`'s leaf** (2795 if `growD`, else 2740): `g^d` (RBP) at slot `1024`, `0` at `1032`
and `1040`, RBX the cell, R14 the `Mem`; RBP, R13, R15 kept. -/
theorem w2731_leaf :
    writesWithin w2731.S0 w2731Lim = true ∧ frameFree true [] w2731Lim = true ∧
    (∀ i < 8, findWrite 0 (1032 + i) w2731.S0.mem = some (.reg .rbp, i)) ∧
    (∀ i < 8, findWrite 0 (1040 + i) w2731.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (1048 + i) w2731.S0.mem = some (.lit 0, i)) ∧
    w2731.S0.reg .rsp = some (.ptr 0 8) ∧ w2731.S0.reg .rbx = some cellD ∧
    w2731.S0.reg .r14 = some (.ptr 2 0) ∧ keeps [.rbp, .r13, .r15] w2731.S0 = true := by
  heavy_decide

/-- `j + 1` is not `ndigits` (slot `1008`). -/
@[expose] def nextD : SBool :=
  (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r15) (.lit 1)) (.load 0 1016 8)).not

/-- **The continuations' walks** (2772, and 2811 reloading R14 from slot `96`): `j + 1` in R15;
back at 2672, nothing written, R13 kept; or at 242, the base to slot `1256`. -/
theorem next_leaf :
    (∀ S ∈ [w2772.S0, w2811.S0], S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧
      S.reg .r15 = some (.bin .add .W64 (.reg .r15) (.lit 1)) ∧ keeps [.r13] S = true) ∧
    (∀ S ∈ [w2772.S1, w2811.S1], writesWithin S endLimD = true ∧ S.reg .rsp = some (.ptr 0 8)) ∧
    frameFree true [] endLimD = true ∧ keeps [.r14] w2772.S0 = true ∧
    w2811.S0.reg .r14 = some (.load 0 104 8) := by
  heavy_decide

/-- **The inlined put's code** in the digits' loop: grow `2795`/`2800`, lookup `2740`
(`.LBB484_454`), the store's cut `2768` (AL the `linked` flag), conflict `.LBB484_462` (`2776`,
back at `2783`), the error's staging (`7935`) and exit (`7991`), spread's return `2808`, the
continuations `2772` (R14 the hint from slot `96`) and `2811`; the word at `1024(%rsp)`, `g^d`
(RBP) and two zeros; the cell in RBX, the `Mem` in R14. -/
@[expose] def putD : PutCode where
  iG := 2795
  jP := 8090
  jG := 2800
  iL := 2740
  iA := 2768
  iC := 2776
  jC := 2783
  iCok := 2768
  iSt := 7935
  iE := 7991
  jS := 2808
  iN := 2772
  iN2 := 2811
  q := 1024
  r := .reg .rbx
  mr := .r14
  rr := .reg .rbx
  lk := .rax
  ra := .rcx
  rb := .rax
  e0 := .reg .rbp
  e8 := .lit 0
  e16 := .lit 0
  rs := [.rbx, .rbp, .r13, .r15]
  rl := [.r14]
  rm := []
  ld := [(.r14, 96)]

/-- **The put's walks meet `put_cell`'s checks.** -/
theorem putD_walks : PutWalks putD true where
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

end ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp
