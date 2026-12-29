module

public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Alloc*` hints (x86-64): the pointer cell's put

The allocation's tail puts `g^base` in the pointer cell (`Machine::put` inlined, `allocPut`): the
word at `1024(%rsp)` (`g^base`, then two zeros), its first lane also at `112(%rsp)`, the cell in
EBX (lookup) and R14 (the calls):

| lookup | store's cut | conflict, back, `Ok` | grow, back | spread's return | errors | continuation |
|---|---|---|---|---|---|---|
| `2572` (`.LBB484_426`) | `2603` | `2993`, `2999`, `3010` | `3044`, `3049` | `3019` | `7935`, `7991` | `2605` |

The errors are staged at `.LBB484_1157` (7935) and written at `.LBB484_1163` (7991) from RCX and
AL.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Alloc

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

set_option Elab.async false

sym_walk aG := run code jt [] 3044 putS0
sym_walk aGR := run code jt [2572] 3049 putS0
sym_walk aC := run code jt [] 2993 putS0
sym_walk aCR := run code jt [3010, 7935] 2999 putS0
sym_walk aA := run code jt [2605] 2603 putS0
sym_walk aSR := run code jt [7991, 2605] 3019 putS0
sym_walk aSt := run code jt [7991] 7935 putS0
sym_walk aEx := run code jt [7658] 7991 putS0

@[expose] public section

/-- **The pointer cell's put**: the cell in RBX (R14 for the calls), the `Mem` loaded into RSI,
the word's first lane at `112(%rsp)`; R13 (`next_free + size`) kept. -/
def allocPut : PutCode where
  iG := 3044
  jG := 3049
  iL := 2572
  jP := 8090
  iA := 2603
  iC := 2993
  jC := 2999
  iCok := 3010
  iSt := 7935
  iE := 7991
  jS := 3019
  iN := 2605
  iN2 := 2605
  q := 1024
  r := .reg .rbx
  mr := .rsi
  rr := .reg .r14
  lk := .rax
  ra := .rcx
  rb := .rax
  e0 := .load 0 120 8
  e8 := .lit 0
  e16 := .lit 0
  rs := [.r13, .r14]
  rl := [.rbx]
  rm := []
  mrPre := false
  al := [120]

end

sym_walk aL := run code jt [2603, 2993] 2572 allocPut.lookS

@[expose] public section

theorem allocPut_walks : PutWalks allocPut true where
  wf := by decide +kernel
  grow := ⟨_, aG, by decide +kernel⟩
  growRet := ⟨_, aGR, by decide +kernel⟩
  look := ⟨_, aL, by decide +kernel⟩
  conf := ⟨_, aC, by decide +kernel⟩
  confRet := ⟨_, aCR, by decide +kernel⟩
  dShape := rfl
  stage := ⟨_, aSt, by decide +kernel⟩
  exit := ⟨_, aEx, by decide +kernel⟩
  after := ⟨_, aA, by decide +kernel⟩
  spreadRet := ⟨_, aSR, by decide +kernel⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Alloc
