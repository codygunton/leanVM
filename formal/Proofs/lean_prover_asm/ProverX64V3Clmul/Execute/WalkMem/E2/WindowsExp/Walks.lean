module

public import ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp.States
public import ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow.Loop
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp.States
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.HintEntry
public meta import ProverX64V3Clmul.Execute.WalkMem.HintEntry
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.E2.GetWord
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.GetWord
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.Walks
public meta import ProverX64V3Clmul.Execute.GPowLoop
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `WindowsExp` handler (x86-64): the walks (`WindowsExp.States`)

Each walk's leaves are checked here (`decide +kernel` in the walk's own module).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (sNone sHint)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp (FaultCall FaultRet)
open ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow (powS)
open ProverX64V3Clmul.Execute.GPowLoop (PowCode PowWalks keeps)

set_option Elab.async false

sym_walk wEnt := run code jt [458, 470] 446 hintS
sym_walk wErr := run code jt [] 458 sNone
sym_walk wErrRet := run code jt [7658, 470] 465 sNone
sym_walk w470 := run code jt [474, 1683] 470 hintS
sym_walk w474 := run code jt [1689] 474 sHit
sym_walk w1683 := run code jt [1689] 1683 hintS
sym_walk w1689 := run code jt [1701, 7099, 1921] 1689 sWord
sym_walk w1701 := run code jt [7099] 1701 sHint
sym_walk w1710 := run code jt [7099, 7530, 1921] 1710 sHint
sym_walk wOom := run code jt [] 7099 sNone
sym_walk wHeapErr := run code jt [] 7530 sNone
sym_walk wOomRet := run code jt [7658] 7550 sNone
sym_walk w1921 := run code jt [1927, 242] 1921 sNone
sym_walk w1927 := run code jt [1938, 2007] 1927 sLoop
sym_walk w1938 := run code jt [1938, 2007, 1988] 1938 sBit
sym_walk wPowM := run code jt [1964] 1988 powS
sym_walk wPowS := run code jt [1988, 2007] 1964 powS
sym_walk w2007 := run code jt [2017, 2073] 2007 sNone
sym_walk w2050 := run code jt [1927, 242] 2050 sNone
sym_walk w2088 := run code jt [1927, 242] 2088 sNone
-- The inlined put (`putW`).
sym_walk pG := run code jt [] 2073 putS0
sym_walk pGR := run code jt [2017] 2078 putS0
sym_walk pL := run code jt [2045, 2054] 2017 (lookS .r13 .r15)
sym_walk pC := run code jt [] 2054 putS0
sym_walk pCR := run code jt [2045, 7935] 2061 putS0
sym_walk pSt := run code jt [7991] 7935 putS0
sym_walk pE := run code jt [7658] 7991 putS0
sym_walk pA := run code jt [2050] 2045 putS0
sym_walk pSR := run code jt [7991, 2088] 2085 putS0

public section

/-! ## The entry and `Mem::get` -/

/-- The assert's failure: `start + width · count` (the hint's `12`, `16`, `20`) above `192`. -/
@[expose] def assertC : SBool :=
  (SBool.cmp .ult .W64 (.bin .add .W64 (.load 5 12 4) (.bin .mul .W64 (.load 5 20 4) (.load 5 16 4)))
    (.lit 193)).not

/-- **`wEnt`'s cells' leaf** (470 and 458): nothing written; RAX the cell `fp + value`, RBX, RBP,
R14 and RSP kept. -/
theorem ent_leaf : wEnt.S1.mem = [] ∧ wEnt.S1.reg .rax = some E2.cellS ∧
    wEnt.S1.reg .rbx = some (.reg .rbx) ∧ wEnt.S1.reg .rbp = some (.ptr 2 0) ∧
    wEnt.S1.reg .r14 = some (.ptr 5 0) ∧ wEnt.S1.reg .rsp = some (.ptr 0 8) := by heavy_decide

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

/-- **`Mem::get`'s walks** (`E2.get_word`), to the `cmove`'s cut at 1689. -/
theorem get_walks : GetWalks 470 474 1683 1689 :=
  ⟨⟨_, w470, by decide +kernel⟩, ⟨_, _, _, _, w474, by decide +kernel⟩,
    ⟨_, w1683, by decide +kernel⟩⟩

/-! ## `bits_base` -/

/-- `at.saturating_add(count)` (the hint's `8` and `20`, region `6`). -/
@[expose] def satS : Sym :=
  .ite (SBool.cmp .addC .W32 (.load 6 20 4) (.load 6 8 4)) (.lit 4294967295)
    (.bin .add .W32 (.load 6 20 4) (.load 6 8 4))

/-- A frame run's end `fp + off + sat`. -/
@[expose] def frameEndS : Sym :=
  .bin .add .W64 (.bin .add .W64 (.load 0 56 8) (.load 6 28 4)) (.un .trunc .W32 satS)

/-- `bits_base`'s tag test: `dest` is not `Heap` (its tag at the hint's `24`). -/
@[expose] def stackW : SBool := (SBool.cmp .eq .W32 (.load 6 24 4) (.lit 1)).not

/-- `w1689`'s writes: the word's lanes `0`, `1` to slots `112`, `120`. -/
@[expose] def w1689Lim : List (Nat × Nat × Nat) := [(0, 120, 136)]

/-- **`w1689`'s leaves**: the word's lanes `0`, `1` at slots `112`, `120`, lane `2` in RBX, RCX
`count`, RBP the saturated `at + count`; RDX the frame run's start `fp + off` (`S0`: 7099 past
`MAX_CELLS`, 1921 within) or the heap run's cell `ptr` (`S1`: 1701). -/
theorem w1689_leaf :
    (∀ S ∈ [w1689.S0, w1689.S1], writesWithin S w1689Lim = true ∧
      (∀ i < 8, findWrite 0 (120 + i) S.mem = some (.load 5 0 8, i)) ∧
      (∀ i < 8, findWrite 0 (128 + i) S.mem = some (.load 5 8 8, i)) ∧
      S.reg .rbx = some (.load 5 16 8) ∧ S.reg .rcx = some (.load 6 20 4) ∧
      S.reg .rbp = some satS ∧ S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r14 = some (.ptr 6 0)) ∧
    frameFree true [5, 6] w1689Lim = true ∧
    w1689.S0.reg .rdx = some (.bin .add .W64 (.load 0 56 8) (.load 6 28 4)) ∧
    w1689.S1.reg .rdx = some (.load 6 28 4) := by
  heavy_decide

/-- **`w1701`'s leaves**: the cell past `MAX_CELLS` (7099), nothing written; else
`heap_base::<Mem>(144(%rsp), m, fp + ptr, what)`, the return address the only write; RBX, RBP, RCX
kept, R14 the hint. -/
theorem w1701_leaf : w1701.S0.mem = [] ∧ w1701.S0.reg .rsp = some (.ptr 0 8) ∧
    writesWithin w1701.S1 [(0, 0, 8)] = true ∧ frameFree true [5] [(0, 0, 8)] = true ∧
    w1701.S1.reg .rsp = some (.ptr 0 0) ∧ w1701.S1.reg .rdi = some (.ptr 0 152) ∧
    w1701.S1.reg .rsi = some (.ptr 2 0) ∧
    w1701.S1.reg .rdx = some (.bin .add .W64 (.load 0 56 8) (.reg .rdx)) ∧
    w1701.S1.reg .rbx = some (.reg .rbx) ∧ w1701.S1.reg .rbp = some (.reg .rbp) ∧
    w1701.S1.reg .r14 = some (.ptr 5 0) := by
  heavy_decide

/-- **`w1710`'s leaves**, nothing written: `heap_base`'s error (7530, EAX its tag, EDX its
payload); past `MAX_CELLS` (7099); the run's start (1921), RDX `heap_base`'s cell, RCX `count`,
RBX kept. -/
theorem w1710_leaf : w1710.S0.mem = [] ∧ w1710.S0.reg .rsp = some (.ptr 0 8) ∧
    w1710.S0.reg .rax = some (.load 0 152 4) ∧
    w1710.S1.mem = [] ∧ w1710.S1.reg .rsp = some (.ptr 0 8) ∧
    w1710.S2.mem = [] ∧ w1710.S2.reg .rsp = some (.ptr 0 8) ∧
    w1710.S2.reg .rbx = some (.reg .rbx) ∧ w1710.S2.reg .rdx = some (.load 0 156 4) ∧
    w1710.S2.reg .rcx = some (.load 5 20 4) := by
  heavy_decide

/-- **The `OutOfMemory`'s call** (7099, `.LBB484_1044`): tag `6`. -/
theorem oom_leaf : FaultCall wOom.S0 (.lit 6) := by unfold FaultCall; decide +kernel

/-- **The `OutOfMemory`'s return** (`.LBB484_1028`, from 7550). -/
theorem oomRet_leaf : FaultRet wOomRet.S0 [] := by unfold FaultRet; decide +kernel

/-- `heap_base`'s error's ranges (`.LBB484_1087`): the return address, the fault (slot `464`), its
copy at `752(%rsp)` and its payload at `1260(%rsp)`. -/
@[expose] def heapLimW : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 472, 544), (0, 760, 824), (0, 1268, 1272)]

/-- **`heap_base`'s error's call** (7530): `ExecError::new` into slot `144`, the fault at slot
`464` of `heap_base`'s tag (EAX), the program from slot `40`. -/
theorem heapErr_leaf : wHeapErr.S0.reg .rdi = some (.ptr 0 152) ∧
    wHeapErr.S0.reg .rcx = some (.ptr 0 472) ∧ wHeapErr.S0.reg .rsi = some (.load 0 48 8) ∧
    wHeapErr.S0.reg .rsp = some (.ptr 0 0) ∧ writesWithin wHeapErr.S0 heapLimW = true ∧
    frameFree true [] heapLimW = true ∧
    (List.range 4).all (fun t ↦
      findWrite 0 (472 + t) wHeapErr.S0.mem == some (.un .trunc .W32 (.reg .rax), t)) = true ∧
    dxOk wHeapErr.S0 = true := by
  heavy_decide

/-! ## The windows' loop -/

/-- `w1921`'s writes at 1927: `bb` (RDX) to slot `720`, `count` (ECX) to slot `424`. -/
@[expose] def w1921Lim : List (Nat × Nat × Nat) := [(0, 728, 736), (0, 432, 436)]

/-- At 242: EDX to slot `1260`. -/
@[expose] def endLim : List (Nat × Nat × Nat) := [(0, 1268, 1272)]

/-- **`w1921`'s leaves**: `count = 0` (242), EDX to slot `1260`; else (1927) `bb` to slot `720`,
`count` to slot `424`, R14 `0`; RBX, RDX kept. -/
theorem w1921_leaf : writesWithin w1921.S0 endLim = true ∧ frameFree true [] endLim = true ∧
    w1921.S0.reg .rsp = some (.ptr 0 8) ∧
    writesWithin w1921.S1 w1921Lim = true ∧ frameFree true [] w1921Lim = true ∧
    (∀ i < 8, findWrite 0 (728 + i) w1921.S1.mem = some (.reg .rdx, i)) ∧
    (∀ i < 4, findWrite 0 (432 + i) w1921.S1.mem = some (.un .trunc .W32 (.reg .rcx), i)) ∧
    w1921.S1.reg .rsp = some (.ptr 0 8) ∧ w1921.S1.reg .r14 = some (.lit 0) ∧
    keeps [.rbx, .rdx] w1921.S1 = true := by
  heavy_decide

/-- `start + width · i` (the hint's `12`, `16`, R14 `i`), `u32`. -/
@[expose] def r9S : Sym := .bin .add .W32 (.load 5 12 4) (.bin .mul .W32 (.load 5 16 4) (.reg .r14))

/-- `width = 0`. -/
@[expose] def widthZC : SBool := .cmp .eq .W32 (.bin .and .W32 (.load 5 16 4) (.load 5 16 4)) (.lit 0)

/-- **`w1927`'s leaves**, nothing written: `width = 0` (2007), RBP `1`, R15 `at`; else the bits'
loop (1938), RAX `0`, RSI `0`, RCX `width`, R9 `start + width · i`; RBX, RDX, R14 kept. -/
theorem w1927_leaf : w1927.S0.mem = [] ∧ w1927.S0.reg .rsp = some (.ptr 0 8) ∧
    w1927.S0.reg .rbp = some (.lit 1) ∧ w1927.S0.reg .r15 = some (.load 5 8 4) ∧
    keeps [.rbx, .rdx, .r14] w1927.S0 = true ∧
    w1927.S1.mem = [] ∧ w1927.S1.reg .rsp = some (.ptr 0 8) ∧
    w1927.S1.reg .rax = some (.lit 0) ∧ w1927.S1.reg .rsi = some (.lit 0) ∧
    w1927.S1.reg .rcx = some (.load 5 16 4) ∧ w1927.S1.reg .r9 = some r9S ∧
    keeps [.rbx, .rdx, .r14] w1927.S1 = true := by
  heavy_decide

/-- The bit's lane: slot `112`'s, `120`'s word or RBX, by `idx >> 6`. -/
@[expose] def laneSelW : Sym :=
  .ite (.cmp .eq .W64 laneW (.lit 0)) (.load 0 120 8)
    (.ite (.cmp .eq .W64 laneW (.lit 1)) (.load 0 128 8) (.reg .rbx))

/-- The bit, `shrx` then `and $1`. -/
@[expose] def bitW : Sym := .bin .and .W32 (.bin .shr .W64 laneSelW idxS) (.lit 1)

/-- The window so far with bit `j` (ESI) added. -/
@[expose] def accS : Sym := .bin .or .W64 (.reg .rax) (.bin .shl .W64 bitW (.un .trunc .W32 (.reg .rsi)))

/-- The index at or past `192`: `panic_bounds_check`. -/
@[expose] def boundC : SBool := (SBool.cmp .ult .W32 idxS (.lit 192)).not

/-- Bits left: `j + 1` is not `width` (ECX). -/
@[expose] def moreC : SBool := (SBool.cmp .eq .W32 (.reg .rcx) (.bin .add .W32 (.reg .rsi) (.lit 1))).not

/-- The window is `0`. -/
@[expose] def zeroC : SBool := .cmp .eq .W64 (.bin .and .W64 accS accS) (.lit 0)

/-- `w1938`'s writes: the word's copy at slot `144`. -/
@[expose] def w1938Lim : List (Nat × Nat × Nat) := [(0, 152, 176)]

/-- **`w1938`'s leaves** past the bound's panic (`S0`): the word's copy at slot `144`; bits left
(`S1`, 1938) RAX `accS`, RSI `j + 1`; else the window `0` (`S2`, 2007), RBP `1`, R15 `at`; or not
(`S3`, `g_pow`'s loop at 1988), RAX the window, RCX `0`, RBP `1`, R9 `2`, R15 `at`. -/
theorem w1938_leaf :
    (∀ S ∈ [w1938.S1, w1938.S2, w1938.S3], writesWithin S w1938Lim = true ∧
      S.reg .rsp = some (.ptr 0 8) ∧ keeps [.rbx, .rdx, .r14] S = true) ∧
    frameFree true [5] w1938Lim = true ∧
    w1938.S1.reg .rax = some accS ∧
    w1938.S1.reg .rsi = some (.bin .add .W32 (.reg .rsi) (.lit 1)) ∧
    keeps [.rcx, .r9] w1938.S1 = true ∧
    w1938.S2.reg .rbp = some (.lit 1) ∧ w1938.S2.reg .r15 = some (.load 5 8 4) ∧
    w1938.S3.reg .rax = some accS ∧ w1938.S3.reg .rcx = some (.lit 0) ∧
    w1938.S3.reg .rbp = some (.lit 1) ∧ w1938.S3.reg .r9 = some (.lit 2) ∧
    w1938.S3.reg .r15 = some (.load 5 8 4) := by
  heavy_decide

/-- **`g_pow`'s loop** in `WindowsExp`: the bit's test 1988, the square 1964, the end 2007; the
base R9, the result RBP; RBX, RDX, R14, R15 kept. -/
@[expose] def powW : PowCode := ⟨1988, 1964, 2007, .r9, .rbp, [.rbx, .rdx, .r14, .r15]⟩

/-- **`g_pow`'s walks meet `pow_run`'s checks.** -/
theorem powW_walks : PowWalks code jt powS powW :=
  ⟨⟨_, _, wPowM, by decide +kernel⟩, ⟨_, wPowS, by decide +kernel⟩⟩

/-- The cell `bb + at + i` (EDX, R14, R15), `u32`. -/
@[expose] def cellW : Sym := .bin .add .W32 (.reg .rdx) (.bin .add .W32 (.reg .r14) (.reg .r15))

/-- `used ≤ bb + at + i`. -/
@[expose] def growW : SBool :=
  .or (.cmp .ult .W64 (.load 2 736 8) cellW) (.cmp .eq .W64 (.load 2 736 8) cellW)

/-- `w2007`'s writes: the put's word at `1024`. -/
@[expose] def w2007Lim : List (Nat × Nat × Nat) := [(0, 1032, 1056)]

/-- **`w2007`'s leaf** (at 2073 if `growW`, else 2017): `g^n` (RBP) at slot `1024`, `0` at `1032`
and `1040`, R15 the cell, R13 the `Mem`; RBX, RDX, RBP, R14 kept. -/
theorem w2007_leaf :
    writesWithin w2007.S0 w2007Lim = true ∧ frameFree true [] w2007Lim = true ∧
    (∀ i < 8, findWrite 0 (1032 + i) w2007.S0.mem = some (.reg .rbp, i)) ∧
    (∀ i < 8, findWrite 0 (1040 + i) w2007.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (1048 + i) w2007.S0.mem = some (.lit 0, i)) ∧
    w2007.S0.reg .rsp = some (.ptr 0 8) ∧ w2007.S0.reg .r15 = some cellW ∧
    w2007.S0.reg .r13 = some (.ptr 2 0) ∧ keeps [.rbx, .rdx, .rbp, .r14] w2007.S0 = true := by
  heavy_decide

/-- `i + 1` is not `count` (slot `424`). -/
@[expose] def nextW : SBool :=
  (SBool.cmp .eq .W32 (.bin .add .W32 (.reg .r14) (.lit 1)) (.load 0 432 4)).not

/-- **`w2050`'s leaves**: `i + 1` in R14; back at 1927, nothing written, RBX and RDX kept; or at
242, EDX to slot `1260`. -/
theorem w2050_leaf : w2050.S0.mem = [] ∧ w2050.S0.reg .rsp = some (.ptr 0 8) ∧
    w2050.S0.reg .r14 = some (.bin .add .W32 (.reg .r14) (.lit 1)) ∧
    keeps [.rbx, .rdx] w2050.S0 = true ∧
    writesWithin w2050.S1 endLim = true ∧ w2050.S1.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

/-- **`w2088`'s leaves**: RDX `bb` from slot `720`, `i + 1` in R14; back at 1927, nothing written,
RBX kept; or at 242, EDX to slot `1260`. -/
theorem w2088_leaf : w2088.S0.mem = [] ∧ w2088.S0.reg .rsp = some (.ptr 0 8) ∧
    w2088.S0.reg .r14 = some (.bin .add .W32 (.reg .r14) (.lit 1)) ∧
    w2088.S0.reg .rdx = some (.load 0 728 8) ∧ keeps [.rbx] w2088.S0 = true ∧
    writesWithin w2088.S1 endLim = true ∧ w2088.S1.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

/-- **The inlined put's code** in the windows' loop: grow `2073`/`2078`, lookup `2017`
(`.LBB484_329`), the store's cut `.LBB484_335` (`2045`, AL the `linked` flag), conflict
`.LBB484_337` (`2054`, back at `2061`), the error's staging `.LBB484_1157` (`7935`) and exit
`.LBB484_1163` (`7991`), spread's return `2085`, the continuations `2050` (RDX `bb` from slot
`720`) and `2088`; the word at `1024(%rsp)`, `g^n` (RBP) and two zeros. -/
@[expose] def putW : PutCode where
  iG := 2073
  jP := 8090
  jG := 2078
  iL := 2017
  iA := 2045
  iC := 2054
  jC := 2061
  iCok := 2045
  iSt := 7935
  iE := 7991
  jS := 2085
  iN := 2050
  iN2 := 2088
  q := 1024
  r := .reg .r15
  mr := .r13
  rr := .reg .r15
  lk := .rax
  ra := .rcx
  rb := .rax
  e0 := .reg .rbp
  e8 := .lit 0
  e16 := .lit 0
  rs := [.rbx, .rbp, .r14, .r15]
  rl := [.r13]
  rm := []
  ld := [(.rdx, 720)]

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

end ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp
