module

public import ProverX64V3Clmul.Pool.Basic
public import Elf.X64.Sym.Walk
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenAtInstanceClosure1
public import ProverAsm.Runtime.Sites.AtValueSite

/-!
# `AtInstance::value`'s trampoline: its cuts (x86-64)

The trampoline of `AtInstance::value`'s `fold_reduce` (`OpenAtInstanceClosure1.code`) is run by walks
of the symbolic executor (`Elf.X64.Sym.Walk`) from cut to cut. The cuts (directive indices of
`code`):

- `56` (`L11`): a task's end, `r11` advanced to the next task's steps;
- `60` (`L6`): a task's head;
- `76` (`L8`): a step's head;
- `125` (`L12`): the epilogue;
- the panic blocks of a step (`panics`), each a walk of its own to its call.

Each walk starts from a symbolic state with the frame as region `0`: the 88 bytes from 8 below the
frame's RSP (where a call pushes its return address) to the return address, so that frame offset `o`
of the code is region offset `o + 8`.
-/

namespace ProverX64V3Clmul.Pool.AtValue

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.KeccakGkr.OpenAtInstanceClosure1
open ProverAsm.Runtime (mleWorkerDtpoff)

@[expose] public section

/-- The panic blocks a step's walk reaches: each calls `panic_bounds_check`. -/
def panics : List Nat := [135, 139]

/-- The walks' cuts. The third panic block (`144`, an empty chunk of the slots) ends the head's walk
as its call. -/
def cuts : List Nat := [56, 60, 76, 125] ++ panics

/-- XMM0's lanes, as they are. -/
def x0L : List Sym := mkLanes 8 (Sym.vreg .mm0)

/-- At the entry: region 0 the frame from 80 below RSP (RSP at its offset 80), region 1 the
environment's two words (RDI). -/
def entryS : SState := initRo [1] [88, 16] [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0)]

/-- The worker's slot's address: the slots' base plus `WORKER_ID · width · 128`. -/
def slotA : Sym :=
  .bin .add .W64 (.load 2 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 3 0 8) (.load 2 8 8)) (.lit 7))

/-- After `__tls_get_addr`: the frame (RSP at its offset 8), region 1 the environment (R15),
region 2 the view (RBX), region 3 the thread's `WORKER_ID`, region 4 the word `fa` at `cl + 16`,
region 5 the word `fcap` at `fa`, region 6 the captures (32 bytes at `fcap`), region 7 the word
`chunk`, region 8 the worker's slot (56 bytes). -/
def backS : SState :=
  initRo [1, 2, 3, 4, 5, 6, 7] [88, 16, 24, 8, 8, 8, 32, 8, 56]
    [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.rbx, .ptr 2 0)] [] []
    [(.bin .add .W64 (.reg .rax) (.label mleWorkerDtpoff), 3, 0), (.load 1 8 8, 4, -16),
      (.load 4 0 8, 5, 0), (.load 5 0 8, 6, 0), (.load 6 0 8, 7, 0), (slotA, 8, 0)]

/-- At a task's head: the frame, region 1 the captures (R8), region 2 the slot (RCX, and the
frame's word at offset `0` points 8 into it); XMM0 its atoms. -/
def taskS : SState :=
  (initRo [1] [88, 32, 56] [(.rsp, .ptr 0 8), (.r8, .ptr 1 0), (.rcx, .ptr 2 0)] [] []
    [(.load 0 8 8, 2, 8)]).setVReg .mm0 x0L

/-- The frame alone, XMM0 its atoms. -/
def frameS : SState := (init [88] [(.rsp, .ptr 0 8)]).setVReg .mm0 x0L

/-- `eq[t]`'s address: R13 plus R15. -/
def eqA : Sym := mkAdd64 (.reg .r13) (.reg .r15)

/-- `sums[t]`'s address: `sums`' pointer plus `2 · R15`. -/
def sumsA : Sym := mkAdd64 (.load 1 0 8) (mkBin .mul .W64 (.reg .r15) (.lit 2))

/-- At a step's head: the frame, region 1 the `AtInstance`'s `sums` pointer and length (8 past
RBP), region 2 `eq[t]`, region 3 `sums[t]`, region 4 the slot (RCX); XMM0 its atoms. -/
def stepS : SState :=
  (initRo [1, 2, 3] [88, 16, 24, 48, 56] [(.rsp, .ptr 0 8), (.rbp, .ptr 1 (-8)), (.rcx, .ptr 4 0)]
    [] [] [(eqA, 2, 0), (sumsA, 3, 0)]).setVReg .mm0 x0L

/-- Whether `S` holds each of `rs` as its atom. -/
def keepsAll (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

end

end ProverX64V3Clmul.Pool.AtValue
