module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates

/-!
# `walk::<Mem>`'s `BitDecomposeExp` handler (x86-64): the heap run's and the loop's walks

| directive | what |
|---|---|
| `1666` | a heap run: `cell_at(fp, ptr)` past `MAX_CELLS` (`7103`), else `heap_base::<Mem>` (back at `1674`) |
| `1674` | `heap_base`'s error (`.LBB484_1095`, `7608`), `run_at`'s check (`7103`), or the run (`2211`) |
| `7608` | `heap_base`'s error staged at `464(%rsp)`: `ExecError::new`, back at `7628` |
| `2211` | the bits' base (EDX) to `1400(%rsp)`; `nbits = 0`: `242`; else `nbits` to `720(%rsp)`, R14 `0` |
| `2219` (`.LBB484_366`) | the loop's head, `j` in R14: the bit of `n` (`96`/`112(%rsp)`) in R13 and at `1024(%rsp)` |
| `2235`, `2290` | the put (`putBDE`): lookup, `Mem::grow` |
| `2266` (`.LBB484_374`) | `j + 1`; below `720(%rsp)`: `2219`, else `242` |
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (sNone sHint)

set_option Elab.async false

sym_walk w1666 := run code jt [7103] 1666 sHint
sym_walk w1674 := run code jt [7103, 7608, 2211] 1674 sHint
sym_walk w7608 := run code jt [] 7608 sNone
sym_walk w2211 := run code jt [2219, 242] 2211 sNone
sym_walk w2219 := run code jt [2235, 2290] 2219 sNone
sym_walk w2266 := run code jt [2219, 242] 2266 sNone
-- The inlined put (`putBDE`).
sym_walk pG := run code jt [] 2290 putS0
sym_walk pGR := run code jt [2235] 2295 putS0
sym_walk pL := run code jt [2263, 2271] 2235 (lookS .rbp .r15)
sym_walk pC := run code jt [] 2271 putS0
sym_walk pCR := run code jt [2263, 7935] 2278 putS0
sym_walk pSt := run code jt [7991] 7935 putS0
sym_walk pE := run code jt [7658] 7991 putS0
sym_walk pA := run code jt [2266] 2263 putS0
sym_walk pSR := run code jt [7991, 2266] 2303 putS0

public section

/-- **`w1666`'s leaves**: the cell past `MAX_CELLS` (7103), nothing written; else
`heap_base::<Mem>(144(%rsp), m, fp + ptr, what)`, the return address the only write, RBX and R14
kept. -/
theorem w1666_leaf : w1666.S0.mem = [] ∧ w1666.S0.reg .rsp = some (.ptr 0 8) ∧
    writesWithin w1666.S1 [(0, 0, 8)] = true ∧ frameFree true [5] [(0, 0, 8)] = true ∧
    w1666.S1.reg .rsp = some (.ptr 0 0) ∧ w1666.S1.reg .rdi = some (.ptr 0 152) ∧
    w1666.S1.reg .rsi = some (.ptr 2 0) ∧
    w1666.S1.reg .rdx = some (.bin .add .W64 (.load 0 56 8) (.reg .rdx)) ∧
    w1666.S1.reg .rbx = some (.reg .rbx) ∧ w1666.S1.reg .r14 = some (.ptr 5 0) := by
  decide +kernel

/-- **`w1674`'s leaves**, nothing written: `heap_base`'s error (7608, EAX its tag); past
`MAX_CELLS` (7103); the run's start (2211), RBX `nbits`, RDX `heap_base`'s cell (slot `148`). -/
theorem w1674_leaf : w1674.S0.mem = [] ∧ w1674.S0.reg .rsp = some (.ptr 0 8) ∧
    w1674.S0.reg .rax = some (.load 0 152 4) ∧
    w1674.S1.mem = [] ∧ w1674.S1.reg .rsp = some (.ptr 0 8) ∧
    w1674.S2.mem = [] ∧ w1674.S2.reg .rsp = some (.ptr 0 8) ∧
    w1674.S2.reg .rbx = some (.load 5 8 4) ∧ w1674.S2.reg .rdx = some (.load 0 156 4) := by
  decide +kernel

/-- `heap_base`'s error's ranges (`.LBB484_1095`): the return address, the fault (slot `464`), its
copy at `752(%rsp)` and its payload at `1400(%rsp)`. -/
@[expose] def heapLim : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 472, 544), (0, 760, 824), (0, 1408, 1416)]

/-- **`heap_base`'s error's call** (7608): `ExecError::new` into slot `144`, the fault at slot
`464` of `heap_base`'s tag (EAX), the program from slot `40`. -/
theorem heapErr_leaf : w7608.S0.reg .rdi = some (.ptr 0 152) ∧
    w7608.S0.reg .rcx = some (.ptr 0 472) ∧ w7608.S0.reg .rsi = some (.load 0 48 8) ∧
    w7608.S0.reg .rsp = some (.ptr 0 0) ∧ writesWithin w7608.S0 heapLim = true ∧
    frameFree true [] heapLim = true ∧
    (List.range 4).all (fun t ↦
      findWrite 0 (472 + t) w7608.S0.mem == some (.un .trunc .W32 (.reg .rax), t)) = true ∧
    dxOk w7608.S0 = true := by
  decide +kernel

/-- `w2211`'s writes: `bb` (EDX) to slot `1400`, and at 2219 `nbits` (EBX) to slot `720`. -/
@[expose] def w2211Lim : List (Nat × Nat × Nat) := [(0, 1408, 1416), (0, 728, 736)]

/-- **`w2211`'s leaves**: at 242 (`nbits = 0`), slot `1400` `bb`; at 2219, slot `720` `nbits`
too, R14 `0`; RSP and RBX kept. -/
theorem w2211_leaf :
    (∀ S ∈ [w2211.S0, w2211.S1], writesWithin S w2211Lim = true ∧
      (∀ i < 8, findWrite 0 (1408 + i) S.mem = some (.un .trunc .W32 (.reg .rdx), i)) ∧
      S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rbx = some (.reg .rbx)) ∧
    frameFree true [] w2211Lim = true ∧
    (∀ i < 8, findWrite 0 (728 + i) w2211.S1.mem = some (.un .trunc .W32 (.reg .rbx), i)) ∧
    w2211.S1.reg .r14 = some (.lit 0) := by
  decide +kernel

/-- Bit `j` (R14) of `n`: slot `96`'s word (`n`'s high half) when `j` has bit `6`, else slot
`112`'s, shifted by `j` mod `64`. -/
@[expose] def bitE : Sym :=
  .bin .and .W32 (.ite (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .r14) (.lit 64)) (.lit 0)).not
    (.bin .shr .W64 (.load 0 104 8) (.reg .r14)) (.bin .shr .W64 (.load 0 120 8) (.reg .r14)))
    (.lit 1)

/-- The cell `bb + j`. -/
@[expose] def cellE : Sym := .bin .add .W64 (.load 0 1408 8) (.reg .r14)

/-- `used ≤ bb + j` (the cell truncated to `u32`). -/
@[expose] def growE : SBool :=
  .or (.cmp .ult .W64 (.load 2 736 8) (.un .trunc .W32 cellE))
    (.cmp .eq .W64 (.load 2 736 8) (.un .trunc .W32 cellE))

/-- `w2219`'s writes: the put's word at `1024`. -/
@[expose] def w2219Lim : List (Nat × Nat × Nat) := [(0, 1032, 1056)]

/-- **`w2219`'s leaf** (at 2290 if `growE`, else 2235): the bit at slot `1024` and in R13, `0` at
`1032` and `1040`, RBX the cell, R15 its `u32`, RBP the `Mem`; R14 and RSP kept. -/
theorem w2219_leaf :
    writesWithin w2219.S0 w2219Lim = true ∧ frameFree true [] w2219Lim = true ∧
    (∀ i < 8, findWrite 0 (1032 + i) w2219.S0.mem = some (bitE, i)) ∧
    (∀ i < 8, findWrite 0 (1040 + i) w2219.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (1048 + i) w2219.S0.mem = some (.lit 0, i)) ∧
    w2219.S0.reg .rsp = some (.ptr 0 8) ∧ w2219.S0.reg .r14 = some (.reg .r14) ∧
    w2219.S0.reg .rbx = some cellE ∧ w2219.S0.reg .r15 = some (.un .trunc .W32 cellE) ∧
    w2219.S0.reg .rbp = some (.ptr 2 0) ∧ w2219.S0.reg .r13 = some bitE := by
  decide +kernel

/-- **`w2266`'s leaves**: `j + 1` in R14, nothing written; at 2219 if it is not `nbits` (slot
`720`), else at 242. -/
theorem w2266_leaf :
    w2266.S0.mem = [] ∧ w2266.S0.reg .rsp = some (.ptr 0 8) ∧
    w2266.S0.reg .r14 = some (.bin .add .W64 (.reg .r14) (.lit 1)) := by
  decide +kernel

/-- **The inlined put's code** in the loop: grow `2290`/`2295`, lookup `2235` (`.LBB484_367`), the
store's cut `.LBB484_373` (`2263`, AL the `linked` flag), conflict `.LBB484_375` (`2271`, back at
`2278`), the error's staging `.LBB484_1157` (`7935`) and exit `.LBB484_1163` (`7991`), spread's
return `2303`, the continuation `.LBB484_374` (`2266`); the word at `1024(%rsp)`, the bit (R13)
and two zeros. -/
@[expose] def putBDE : PutCode where
  iG := 2290
  jP := 8090
  jG := 2295
  iL := 2235
  iA := 2263
  iC := 2271
  jC := 2278
  iCok := 2263
  iSt := 7935
  iE := 7991
  jS := 2303
  iN := 2266
  iN2 := 2266
  q := 1024
  r := .reg .r15
  mr := .rbp
  rr := .reg .rbx
  lk := .rax
  ra := .rcx
  rb := .rax
  e0 := .reg .r13
  e8 := .lit 0
  e16 := .lit 0
  rs := [.rbx, .r13, .r14, .r15]
  rl := [.rbp]
  rm := []

/-- **The put's walks meet `put_cell`'s checks.** -/
theorem putBDE_walks : PutWalks putBDE true where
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

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp
