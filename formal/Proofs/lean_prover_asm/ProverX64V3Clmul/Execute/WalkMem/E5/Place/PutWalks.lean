module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Out.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutProof
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.PutProof
public meta import ProverX64V3Clmul.Execute.WalkMem.E5.Out.Walks

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the placed write's put, the walks

Each pass of the placed write's put loop (`.LBB484_935`, 6411) stages `place_value`'s word at
`1968(%rsp)` (its lanes also at `128(%rsp)` and `96(%rsp)`) and puts it at the cell in EDX, read
from the cells' block: `E2`'s inlined put (`putP`):

| directive | what |
|---|---|
| `6510` (`.LBB484_950`) | `iG`: `Mem::grow(rbp, rdx)`, EDX saved in R14, back at `jG = 6516`, then the lookup |
| `6426` (`.LBB484_937`) | `iL`: the page's entry (its bound's panic, `8325`), the cell; written with another word: `iC`; else the store |
| `6457` (`.LBB484_943`) | `iA`: the cell written, CL whether it was linked; linked: `Mem::spread`, else `iN = 6461` |
| `6488` (`.LBB484_948`) | `iC`: `Mem::conflict(464(%rsp), mem, edx, 1968(%rsp))`, EDX saved in RBP, back at `jC = 6495`: its `Ok`, never, `6457`; its error to `8219` |
| `6518` (`.LBB484_951`) | `Mem::spread(464(%rsp), mem, edx, 1968(%rsp))`, EDX saved in RBP, back at `jS = 6525`: `Ok`, `iN2 = 6530`; its error to `8219` |

The cell is in EDX, a caller-saved register, which the code saves across the calls (`sv`). The
calls write their result to `464(%rsp)` (`eo`); their errors go through `.LBB484_1193` (8184) or
`.LBB484_1194` (8194) by byte merges through `1024(%rsp)` and `1680(%rsp)`, and `.LBB484_1195`
(8206) writes the result: at `8219` (`tE`, `exitLeafOkAt 8219 464`), the handler then frees its
three blocks before the error exit.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Place

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

/-- **The placed write's put** (`E2`'s `PutCode`): the cell in EDX (saved in RBP across
`Mem::conflict` and `Mem::spread`, in R14 across `Mem::grow`), the `Mem` in RBP, the word at
`1968(%rsp)` compared with `128(%rsp)`, `96(%rsp)` and `0`; R15 and R14 the cell's page and its
index past the lookup (`rk`), which the bump reads; RBP the `Mem` at the continuations. -/
@[expose] public def putP : E2.PutCode where
  iG := 6510
  jG := 6516
  iL := 6426
  jP := 8326
  iA := 6457
  iC := 6488
  jC := 6495
  iCok := 6457
  iSt := 8219
  iE := 8219
  jS := 6525
  iN := 6461
  iN2 := 6530
  q := 1968
  r := .reg .rdx
  mr := .rbp
  rr := .reg .rdx
  lk := .rcx
  ra := .rax
  rb := .rcx
  e0 := .load 0 136 8
  e8 := .load 0 104 8
  e16 := .lit 0
  rs := [.rdx, .r12, .r13, .rbx]
  rl := [.rbp]
  rm := [.rbp]
  eo := 464
  direct := true
  lim2 := [(0, 1032, 1124), (0, 1688, 1780)]
  tE := 8219
  sv := [(.rdx, .rbp, .r14)]
  rk := [(.r15, .bin .shr .W32 (.un .trunc .W32 (.reg .rdx)) (.lit 16)),
    (.r14, .un (.zext .W16) .W32 (.reg .rdx))]

set_option Elab.async false

sym_walk ppG := run code jt [] 6510 E2.putS0
sym_walk ppGR := run code jt [6426] 6516 E2.putS0
sym_walk ppL := run code jt [6457, 6488] 6426 putP.lookS
sym_walk ppC := run code jt [] 6488 E2.putS0
sym_walk ppCR := run code jt [6457, 8219] 6495 E2.putS0
sym_walk ppA := run code jt [6461] 6457 E2.putS0
sym_walk ppSR := run code jt [8219, 6530] 6525 E2.putS0

/-- **The put's walks meet `put_cellG`'s checks.** -/
public theorem putP_walks : E2.PutLookWalksD putP false where
  wf := by decide +kernel
  look := ⟨_, ppL, by decide +kernel⟩
  conf := ⟨_, ppC, by decide +kernel⟩
  confRet := ⟨_, ppCR, by decide +kernel⟩
  after := ⟨_, ppA, by decide +kernel⟩
  spreadRet := ⟨_, ppSR, by decide +kernel⟩
  direct := rfl
  iSt := rfl
  iE := rfl
  tails := ⟨⟨_, ppCR, by decide +kernel⟩, ⟨_, ppSR, by decide +kernel⟩⟩

/-- **`Mem::grow`'s walks** of the put. -/
public theorem putP_grow : E2.PutGrowWalks putP false where
  grow := ⟨_, ppG, by decide +kernel⟩
  growRet := ⟨_, ppGR, by decide +kernel⟩

end ProverX64V3Clmul.Execute.WalkMem.E5.Place
