module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Out.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutProof
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.PutProof
public meta import ProverX64V3Clmul.Execute.WalkMem.E5.Out.Walks

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the unplaced write's put, the walks

Each iteration of the unplaced write's loop (`.LBB484_879`, 5940) puts the output cell's word,
staged at `1320(%rsp)`, at the cell `base + j` (R15): `E2`'s inlined put (`putK`):

| directive | what |
|---|---|
| `6050` (`.LBB484_897`) | `iG`: `Mem::grow(r12, r15)`, back at `jG = 6055`, then the lookup |
| `5970` (`.LBB484_885`) | `iL`: the page's entry (its bound's panic), the cell; written with another word: `iC`; else the store |
| `6001` (`.LBB484_891`) | `iA`: the cell written, CL whether it was linked; linked: `Mem::spread`, else `iN = 6004` |
| `6029` (`.LBB484_895`) | `iC`: `Mem::conflict(1024(%rsp), mem, r15, 1320(%rsp))`, back at `jC = 6036`: its `Ok`, never, `6001`; its error to the exit |
| `6056` (`.LBB484_898`) | `Mem::spread(1024(%rsp), mem, r15, 1320(%rsp))`, back at `jS = 6063`: `Ok`, `iN2 = 6004`; its error to the exit |

The calls write their result to `1024(%rsp)` (`eo`), and their errors go to the error exit by byte
merges through `1680(%rsp)` and `1968(%rsp)` (`direct`, `exitLeafOk 1024`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Out

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

/-- **The unplaced write's put** (`E2`'s `PutCode`): the cell in R15, the `Mem` in R12, the word
at `1320(%rsp)` compared with R14, RBX and `0`; RBX and R14 the cell's page and its index past the
lookup (`rk`), which the bump reads. -/
@[expose] public def putK : E2.PutCode where
  iG := 6050
  jG := 6055
  iL := 5970
  jP := 8300
  iA := 6001
  iC := 6029
  jC := 6036
  iCok := 6001
  iSt := 7658
  iE := 7658
  jS := 6063
  iN := 6004
  iN2 := 6004
  q := 1320
  r := .reg .r15
  mr := .r12
  rr := .reg .r15
  lk := .rcx
  ra := .rax
  rb := .rcx
  e0 := .reg .r14
  e8 := .reg .rbx
  e16 := .lit 0
  rs := [.r12, .r13, .r15, .rbp]
  rl := [.rbx, .r14]
  rm := []
  eo := 1024
  direct := true
  lim2 := [(0, 1688, 1780), (0, 1976, 2068)]
  rk := [(.rbx, .bin .shr .W32 (.un .trunc .W32 (.reg .r15)) (.lit 16)),
    (.r14, .un (.zext .W16) .W32 (.reg .r15))]

set_option Elab.async false

sym_walk kpG := run code jt [] 6050 E2.putS0
sym_walk kpGR := run code jt [5970] 6055 E2.putS0
sym_walk kpL := run code jt [6001, 6029] 5970 putK.lookS
sym_walk kpC := run code jt [] 6029 E2.putS0
sym_walk kpCR := run code jt [6001, 7658] 6036 E2.putS0
sym_walk kpA := run code jt [6004] 6001 E2.putS0
sym_walk kpSR := run code jt [7658, 6004] 6063 E2.putS0

/-- **The put's walks meet `put_cellG`'s checks.** -/
public theorem putK_walks : E2.PutLookWalksD putK false where
  wf := by decide +kernel
  look := ⟨_, kpL, by decide +kernel⟩
  conf := ⟨_, kpC, by decide +kernel⟩
  confRet := ⟨_, kpCR, by decide +kernel⟩
  after := ⟨_, kpA, by decide +kernel⟩
  spreadRet := ⟨_, kpSR, by decide +kernel⟩
  direct := rfl
  iSt := rfl
  iE := rfl
  tails := ⟨⟨_, kpCR, by decide +kernel⟩, ⟨_, kpSR, by decide +kernel⟩⟩

/-- **`Mem::grow`'s walks** of the put. -/
public theorem putK_grow : E2.PutGrowWalks putK false where
  grow := ⟨_, kpG, by decide +kernel⟩
  growRet := ⟨_, kpGR, by decide +kernel⟩

end ProverX64V3Clmul.Execute.WalkMem.E5.Out
