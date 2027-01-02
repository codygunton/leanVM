module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil.Word
public import ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow.Loop
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil.States
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.HintEntry
public meta import ProverX64V3Clmul.Execute.WalkMem.HintEntry
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.Walks
public meta import ProverX64V3Clmul.Execute.GPowLoop
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Log2Ceil` handler (x86-64): the walks (`Log2Ceil.States`)

Each walk's leaves are checked here (`decide +kernel` in the walk's own module).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (sNone sHint)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp (FaultCall FaultRet)
open ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow (powS)
open ProverX64V3Clmul.Execute.GPowLoop (PowCode PowWalks keeps)

set_option Elab.async false

sym_walk wEnt := run code jt [7094, 1116, 1241] 1086 hintS
sym_walk w1100 := run code jt [7094, 7510, 1116, 1241] 1100 sHint
sym_walk wOom := run code jt [] 7094 sNone
sym_walk wHeapErr := run code jt [] 7510 sNone
sym_walk wFaultRet := run code jt [7658] 7529 sNone
sym_walk w1241 := run code jt [1259] 1241 sMem
sym_walk w1259 := run code jt [1263, 1275] 1259 sNone
sym_walk w1263 := run code jt [1282] 1263 sHitL
sym_walk w1275 := run code jt [1282] 1275 sNone
sym_walk w1282 := run code jt [1259, 1116] 1282 sCell
sym_walk w1116 := run code jt [1138, 1150] 1116 sHint
sym_walk wErr := run code jt [] 1138 sNone
sym_walk wErrRet := run code jt [7658, 1150] 1145 sNone
sym_walk w1150 := run code jt [1183, 2359] 1150 sNone
sym_walk wPowM := run code jt [1159] 1183 powS
sym_walk wPowS := run code jt [1183, 2359] 1159 powS
sym_walk w2359 := run code jt [2367, 3129] 2359 sMem
-- The inlined put (`putL`).
sym_walk pG := run code jt [] 3129 putS0
sym_walk pGR := run code jt [2367] 3134 putS0
sym_walk pL := run code jt [2396, 3074] 2367 (lookSG [] (.reg .rbx) [])
sym_walk pC := run code jt [] 3074 putS0
sym_walk pCR := run code jt [3091, 7935] 3080 putS0
sym_walk pSt := run code jt [7991] 7935 putS0
sym_walk pE := run code jt [7658] 7991 putS0
sym_walk pA := run code jt [242] 2396 putS0
sym_walk pSR := run code jt [7991, 242] 2404 putS0

public section

/-! ## `bits_base` -/

/-- A frame run's end `fp + off + nbits` (the hint's `20`, `8`). -/
@[expose] def frameEndS : Sym := .bin .add .W64 (.bin .add .W64 (.load 0 56 8) (.load 5 20 4)) (.load 5 8 4)

/-- `fp + off` (or `fp + ptr`), the hint's `20`. -/
@[expose] def fpOffS : Sym := .bin .add .W64 (.load 0 56 8) (.load 5 20 4)

/-- `bits_base`'s tag test: `bits` is not `Heap` (its tag at the hint's `16`). -/
@[expose] def stackL : SBool := (SBool.cmp .eq .W32 (.load 5 16 4) (.lit 1)).not

/-- `nbits = 0` (the hint's `8`). -/
@[expose] def zeroNC : SBool := .cmp .eq .W32 (.bin .and .W32 (.load 5 8 4) (.load 5 8 4)) (.lit 0)

/-- The base's slot `1352` (region `0`'s `1360`). -/
@[expose] def baseLim : List (Nat × Nat × Nat) := [(0, 1360, 1364)]

/-- **`wEnt`'s leaves**: a frame run past `MAX_CELLS` (`S0`, 7094) and a heap run's cell past it
(`S3`, 7094), nothing written; a frame run within, its base `fp + off` (`u32`) to slot `1352`,
`nbits = 0` (`S1`, 1116: RAX, RDX `0`) or not (`S2`, 1241: RAX the base, RBX `nbits`); the call of
`heap_base::<Mem>(144(%rsp), m, fp + ptr, what)` (`S4`). RBP the `Mem` and R14 the hint
throughout. -/
theorem ent_leaf :
    wEnt.S0.mem = [] ∧ wEnt.S0.reg .rsp = some (.ptr 0 8) ∧
    wEnt.S3.mem = [] ∧ wEnt.S3.reg .rsp = some (.ptr 0 8) ∧
    (∀ S ∈ [wEnt.S1, wEnt.S2], writesWithin S baseLim = true ∧
      (∀ i < 4, findWrite 0 (1360 + i) S.mem = some (.un .trunc .W32 fpOffS, i)) ∧
      S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rbp = some (.ptr 2 0) ∧ S.reg .r14 = some (.ptr 5 0)) ∧
    frameFree true [5] baseLim = true ∧
    wEnt.S1.reg .rax = some (.lit 0) ∧ wEnt.S1.reg .rdx = some (.lit 0) ∧
    wEnt.S2.reg .rax = some (.un .trunc .W32 fpOffS) ∧ wEnt.S2.reg .rbx = some (.load 5 8 4) ∧
    writesWithin wEnt.S4 [(0, 0, 8)] = true ∧ frameFree true [5] [(0, 0, 8)] = true ∧
    wEnt.S4.reg .rsp = some (.ptr 0 0) ∧ wEnt.S4.reg .rdi = some (.ptr 0 152) ∧
    wEnt.S4.reg .rsi = some (.ptr 2 0) ∧ wEnt.S4.reg .rdx = some fpOffS ∧
    wEnt.S4.reg .rbx = some (.load 5 8 4) ∧ wEnt.S4.reg .r14 = some (.ptr 5 0) := by
  heavy_decide

/-- **`w1100`'s leaves**, back from `heap_base`: its error (`S0`, 7510, EAX its tag), the run past
`MAX_CELLS` (`S1`, 7094), nothing written; else the base `k` (slot `148`) to slot `1352`, `nbits`
not `0` (`S2`, 1241: RAX `k`, RBX `nbits`) or `0` (`S3`, 1116: RAX, RDX `0`), RBP the `Mem`, R14
the hint. -/
theorem w1100_leaf :
    w1100.S0.mem = [] ∧ w1100.S0.reg .rsp = some (.ptr 0 8) ∧
    w1100.S0.reg .rax = some (.load 0 152 4) ∧
    w1100.S1.mem = [] ∧ w1100.S1.reg .rsp = some (.ptr 0 8) ∧
    (∀ S ∈ [w1100.S2, w1100.S3], writesWithin S baseLim = true ∧
      (∀ i < 4, findWrite 0 (1360 + i) S.mem = some (.load 0 156 4, i)) ∧
      S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rbp = some (.ptr 2 0) ∧ S.reg .r14 = some (.ptr 5 0)) ∧
    w1100.S2.reg .rax = some (.load 0 156 4) ∧ w1100.S2.reg .rbx = some (.load 5 8 4) ∧
    w1100.S3.reg .rax = some (.lit 0) ∧ w1100.S3.reg .rdx = some (.lit 0) := by
  heavy_decide

/-- **The `OutOfMemory`'s call** (7094, `.LBB484_1042`): tag `6`. -/
theorem oom_leaf : FaultCall wOom.S0 (.lit 6) := by unfold FaultCall; decide +kernel

/-- `heap_base`'s error's ranges (`.LBB484_1085`): the return address, the fault (slot `464`), its
copy at `752(%rsp)` and its payload at `1352(%rsp)`. -/
@[expose] def heapLimL : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 472, 544), (0, 760, 824), (0, 1360, 1364)]

/-- **`heap_base`'s error's call** (7510): `ExecError::new` into slot `144`, the fault at slot
`464` of `heap_base`'s tag (EAX), the program from slot `40`. -/
theorem heapErr_leaf : wHeapErr.S0.reg .rdi = some (.ptr 0 152) ∧
    wHeapErr.S0.reg .rcx = some (.ptr 0 472) ∧ wHeapErr.S0.reg .rsi = some (.load 0 48 8) ∧
    wHeapErr.S0.reg .rsp = some (.ptr 0 0) ∧ writesWithin wHeapErr.S0 heapLimL = true ∧
    frameFree true [] heapLimL = true ∧
    (List.range 4).all (fun t ↦
      findWrite 0 (472 + t) wHeapErr.S0.mem == some (.un .trunc .W32 (.reg .rax), t)) = true ∧
    dxOk wHeapErr.S0 = true := by
  heavy_decide

/-- **The fault's return** (`.LBB484_1028`, from 7529). -/
theorem faultRet_leaf : FaultRet wFaultRet.S0 [] := by unfold FaultRet; decide +kernel

/-! ## The word's loop -/

/-- **`w1241`'s leaf** (1259), nothing written: RAX, RCX, RDX `0`; RDI `used`, R8 the pages'
pointer, RSI their count (the `Mem`'s `736`, `8`, `16`); R9 `nbits` (RBX), R10 the base (RAX);
RBP the `Mem`. -/
theorem w1241_leaf : w1241.S0.mem = [] ∧ w1241.S0.reg .rsp = some (.ptr 0 8) ∧
    w1241.S0.reg .rax = some (.lit 0) ∧ w1241.S0.reg .rcx = some (.lit 0) ∧
    w1241.S0.reg .rdx = some (.lit 0) ∧ w1241.S0.reg .rdi = some (.load 2 736 8) ∧
    w1241.S0.reg .r8 = some (.load 2 8 8) ∧ w1241.S0.reg .rsi = some (.load 2 16 8) ∧
    w1241.S0.reg .r9 = some (.un .trunc .W32 (.reg .rbx)) ∧
    w1241.S0.reg .r10 = some (.un .trunc .W32 (.reg .rax)) ∧
    w1241.S0.reg .rbp = some (.ptr 2 0) := by
  heavy_decide

/-- The registers the word's loop keeps: the bits' words, `j`, `used`, the pages, `nbits`, the
base, the `Mem`. -/
@[expose] def loopRegs : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .rbp]

/-- The cell `b + j` (R10, RCX), `u32`. -/
@[expose] def cellJ : Sym := .un .trunc .W32 (.bin .add .W64 (.reg .r10) (.reg .rcx))

/-- `used ≤ b + j`. -/
@[expose] def missC : SBool := .or (.cmp .ult .W64 (.reg .rdi) cellJ) (.cmp .eq .W64 (.reg .rdi) cellJ)

/-- **`w1259`'s leaf** (1263 or 1275), nothing written: R11 the cell `b + j`. -/
theorem w1259_leaf : w1259.S0.mem = [] ∧ w1259.S0.reg .rsp = some (.ptr 0 8) ∧
    w1259.S0.reg .r11 = some cellJ ∧ keeps loopRegs w1259.S0 = true := by
  heavy_decide

/-- The cell's page is past the pages' count (RSI): `panic_bounds_check`. -/
@[expose] def pageC : SBool := (SBool.cmp .ult .W64 (.bin .shr .W32 cellR (.lit 16)) (.reg .rsi)).not

/-- The cell's address is not null. -/
@[expose] def nonNullC : SBool := (SBool.cmp .eq .W64 (.bin .and .W64 cellL cellL) (.lit 0)).not

/-- **`w1263`'s leaves**: the page bound's panic (`S0`); the cell's address not null (`S1`, R11
it) or null (`S2`), nothing written, the loop's registers kept. -/
theorem w1263_leaf : w1263.S1.mem = [] ∧ w1263.S1.reg .rsp = some (.ptr 0 8) ∧
    w1263.S1.reg .r11 = some cellL ∧ keeps loopRegs w1263.S1 = true := by
  heavy_decide

/-- **`w1275`'s leaf**: R11 `Cell::UNWRITTEN`'s word, nothing written. -/
theorem w1275_leaf : w1275.S0.mem = [] ∧ w1275.S0.reg .rsp = some (.ptr 0 8) ∧
    w1275.S0.reg .r11 = some (.label zeroWordLabel) ∧ keeps loopRegs w1275.S0 = true := by
  heavy_decide

/-- The last bit: `j + 1 = nbits` (R9). -/
@[expose] def lastC : SBool := .cmp .eq .W64 (.reg .r9) (.bin .add .W64 (.reg .rcx) (.lit 1))

/-- The cell's word is `0` (its lanes, region `5`). -/
@[expose] def zeroWC : SBool :=
  .cmp .eq .W64 (.bin .or .W64 (.bin .or .W64 (.load 5 8 8) (.load 5 0 8)) (.load 5 16 8)) (.lit 0)

/-- The registers the bit's step keeps. -/
@[expose] def bitRegs : List Reg64 := [.rsi, .rdi, .r8, .r9, .r10, .rbp]

/-- **`w1282`'s leaves**, nothing written, RCX `j + 1`, R14 the hint (slot `96`): the word `0`
(`S0`), the bits unchanged; or not (`S1`), `1 << j` or'ed into RDX and RAX. -/
theorem w1282_leaf :
    (∀ S ∈ [w1282.S0, w1282.S1], S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧
      S.reg .rcx = some (.bin .add .W64 (.reg .rcx) (.lit 1)) ∧
      S.reg .r14 = some (.load 0 104 8) ∧ keeps bitRegs S = true) ∧
    keeps [.rax, .rdx] w1282.S0 = true ∧
    w1282.S1.reg .rdx = some (.bin .or .W64 (.reg .rdx) bitLo) ∧
    w1282.S1.reg .rax = some (.bin .or .W64 (.reg .rax) bitHi) := by
  heavy_decide

/-! ## `cl`, the destination, `g_pow` -/

/-- The destination's cell `fp + dst` (the hint's `4`). -/
@[expose] def dstS : Sym := .bin .add .W64 (.load 0 56 8) (.load 5 4 4)

/-- **`w1116`'s leaf** (1150 below `MAX_CELLS`, 1138 past), nothing written: EBX `max(cl, floor)`,
R13 the destination's cell, R14 the hint; RBP kept. -/
theorem w1116_leaf : w1116.S0.mem = [] ∧ w1116.S0.reg .rsp = some (.ptr 0 8) ∧
    w1116.S0.reg .rbx = some muS ∧ w1116.S0.reg .r13 = some dstS ∧
    w1116.S0.reg .r14 = some (.ptr 5 0) ∧ keeps [.rbp] w1116.S0 = true := by
  heavy_decide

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

/-- **`w1150`'s leaves**, nothing written, R14 `1`: `max(cl, floor) = 0` (`S0`, 2359), else
`g_pow`'s loop (`S1`, 1183), RAX the exponent, RCX `0`, RDX `2`; RBP, R13 kept. -/
theorem w1150_leaf :
    (∀ S ∈ [w1150.S0, w1150.S1], S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧
      S.reg .r14 = some (.lit 1) ∧ keeps [.rbp, .r13] S = true) ∧
    w1150.S1.reg .rax = some (.un .trunc .W32 (.reg .rbx)) ∧
    w1150.S1.reg .rcx = some (.lit 0) ∧ w1150.S1.reg .rdx = some (.lit 2) := by
  heavy_decide

/-- **`g_pow`'s loop** in `Log2Ceil`: the bit's test 1183, the square 1159, the end 2359; the
base RDX, the result R14; RBP, R13 kept. -/
@[expose] def powL : PowCode := ⟨1183, 1159, 2359, .rdx, .r14, [.rbp, .r13]⟩

/-- **`g_pow`'s walks meet `pow_run`'s checks.** -/
theorem powL_walks : PowWalks code jt powS powL :=
  ⟨⟨_, _, wPowM, by decide +kernel⟩, ⟨_, wPowS, by decide +kernel⟩⟩

/-! ## The put -/

/-- `used ≤ fp + dst` (the cell, R13's `u32`). -/
@[expose] def growL : SBool :=
  .or (.cmp .ult .W64 (.load 2 736 8) (.un .trunc .W32 (.reg .r13)))
    (.cmp .eq .W64 (.load 2 736 8) (.un .trunc .W32 (.reg .r13)))

/-- `w2359`'s writes: the put's word at `1024`. -/
@[expose] def w2359Lim : List (Nat × Nat × Nat) := [(0, 1032, 1056)]

/-- **`w2359`'s leaf** (3129 if `growL`, else 2367): `g^μ` (R14) at slot `1024`, `0` at `1032`
and `1040`, RBX the cell (`u32`); R13, R14 kept. -/
theorem w2359_leaf :
    writesWithin w2359.S0 w2359Lim = true ∧ frameFree true [] w2359Lim = true ∧
    (∀ i < 8, findWrite 0 (1032 + i) w2359.S0.mem = some (.reg .r14, i)) ∧
    (∀ i < 8, findWrite 0 (1040 + i) w2359.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (1048 + i) w2359.S0.mem = some (.lit 0, i)) ∧
    w2359.S0.reg .rsp = some (.ptr 0 8) ∧ w2359.S0.reg .rbx = some (.un .trunc .W32 (.reg .r13)) ∧
    keeps [.r13, .r14] w2359.S0 = true := by
  heavy_decide

/-- **The inlined put's code** in `Log2Ceil`: grow `3129` (`.LBB484_526`)/`3134`, lookup `2367`
(`.LBB484_391`, the `Mem` loaded into RSI), the store's cut `2396` (AL the `linked` flag),
conflict `.LBB484_517` (`3074`, back at `3080`, its `Ok` `3091`), the error's staging
`.LBB484_1157` (`7935`) and exit (`7991`), spread's return `2404`; both continuations the hint
loop (`242`); the word at `1024(%rsp)`, `g^μ` (R14) and two zeros; the cell in RBX and R13. -/
@[expose] def putL : PutCode where
  iG := 3129
  jP := 8090
  jG := 3134
  iL := 2367
  iA := 2396
  iC := 3074
  jC := 3080
  iCok := 3091
  iSt := 7935
  iE := 7991
  jS := 2404
  iN := 242
  iN2 := 242
  q := 1024
  r := .reg .rbx
  mr := .rsi
  rr := .reg .r13
  lk := .rax
  ra := .rcx
  rb := .rax
  e0 := .reg .r14
  e8 := .lit 0
  e16 := .lit 0
  rs := [.rbx, .r13, .r14]
  rl := []
  rm := []
  mrPre := false

/-- **The put's walks meet `put_cell`'s checks.** -/
theorem putL_walks : PutWalks putL true where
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

end ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil
