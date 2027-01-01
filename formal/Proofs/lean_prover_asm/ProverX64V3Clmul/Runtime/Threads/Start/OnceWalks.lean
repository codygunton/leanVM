module

public import ProverAsm.Heavy
public import Elf.X64.Sym
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public meta import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadCellInitClosure
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadCellInitClosure
public import Bridge.ProverX64V3Clmul.Code.Runtime.DropBoxFnOnceSlice
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.DropBoxFnOnceSlice

/-!
# The walks of futex `Once::call`, the `call_once_force` closure and the hooks' `drop_glue` (threads, a thread's start)

**futex `Once::call`** (`Isa.OnceCall.code`, called by `OnceLock<Thread>::initialize` at its 16 with RDI the record's
`Once` word, RSI the closure's data and RDX its vtable). The prologue pushes six registers and subtracts 56, so its
frame is 112 bytes with the return address (at `104`), RBP 96 above RSP. The walks touch the frame and the `Once` word
only, and are cut at the other accesses: the GOT loads of `syscall` and `__errno_location` (14, 15), the futex wait
(`call *%r14`, 62), `__errno_location`'s call (65), the closure's call through its vtable (`call *32(%rax)`, 76) and
the futex wake (86).

- `oHead`: from the entry to the GOT loads (14);
- `oLoop`: from after them (16): the state's load and the `lock cmpxchgl` to RUNNING from INCOMPLETE (`3`) or POISONED
  (`2`), to the closure's call (76); or the queued wait (62), or the return on COMPLETE (95);
- `oAfter`: after the closure returns (77): the `xchgl` of COMPLETE into the word, then the futex wake (86) when a
  waiter had queued (bit `4`), else the return (95);
- `oWake`: after the wake (87), the return.

**The `call_once_force` closure** (`Runtime.ThreadCellInitClosure.code`, called by `Once::call` at 76 with RDI its
data, the slot of `initialize`'s frame that holds the address of its environment): its frame is 16 bytes (`pushq
%rax` and the return address). It takes the `Option<Thread>` out of the environment (the pointer at `(%rdi)`, the
environment's word 0 the value's slot, word 8 the record), takes the `Thread` out of the value's slot, and stores it in
the record's handle word; the two `unwrap_failed` calls (the option empty) are cuts. `cEntry` has the closure's data,
the environment and the value's slot as regions with their pointers known (`withKnownBytes`), so the walk follows the
loads.

**`drop_glue<[Box<dyn FnOnce() + Send>]>`** (`Runtime.DropBoxFnOnceSlice.code`, the hooks' 72 with RSI the slice's
length): its frame is 64 bytes (six pushes and `pushq %rax` with the return address). From a length `0` (`dEntry`, the
spawn hooks' empty vector) it returns at once: `dHead` reaches the return (42) with RSI `0`, or the loop's GOT load of
`free` (14), a cut, with RSI not `0`.
-/

namespace ProverAsm.Threads.Start.Once

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- At `Once::call`'s entry: region 0 the 104 bytes below RSP and the return address; region 1 the `Once` word at
RDI. -/
def oEntry : SState := init [112, 4] [(.rsp, .ptr 0 104), (.rdi, .ptr 1 0)]

/-- In `Once::call` after the prologue: the frame, RSP at its base and RBP 96 above; the `Once` word at RBX. -/
def oFr : SState := init [112, 4] [(.rsp, .ptr 0 0), (.rbp, .ptr 0 96), (.rbx, .ptr 1 0)]

/-- `Once::call`'s cuts: the accesses above, the return (95) and the loops' heads (`.LOnceCall_9` 18,
`.LOnceCall_1` 20, `.LOnceCall_6` 48). -/
def oCuts : List Nat := [14, 18, 20, 48, 62, 65, 76, 86, 95]

/-- At the closure's entry: region 0 its 8 bytes below RSP and the return address; region 1 the closure's data (the
slot at RDI, 8 bytes) holding the environment's address; region 2 the environment (16 bytes: the value's slot, the
record) holding the value slot's address at 0 and the record's at 8; region 3 the value's slot (8 bytes); region 4
the record's handle word. -/
def cEntry : SState :=
  (((init [16, 8, 16, 8, 8] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)]).withKnownBytes 1 0 8 (.ptr 2 0)).withKnownBytes 2 0 8
    (.ptr 3 0)).withKnownBytes 2 8 8 (.ptr 4 0)

/-- The closure's cuts: the two `unwrap_failed` calls. -/
def cCuts : List Nat := [16, 20]

/-- At `drop_glue`'s entry: region 0 its 56 bytes below RSP and the return address. -/
def dEntry : SState := init [64] [(.rsp, .ptr 0 56)]

/-- `drop_glue`'s cuts: the loop's GOT load of `free` (14) and the return (42). -/
def dCuts : List Nat := [14, 42]

end

set_option Elab.async false

sym_walk oHead := run ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets oCuts 0 oEntry
sym_walk oJmp := run ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets oCuts 16 oFr
sym_walk oReload := run ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets oCuts 18 oFr
sym_walk oLoop := run ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets oCuts 20 oFr
sym_walk oWait := run ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets oCuts 48 oFr
sym_walk oAfter := run ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets oCuts 77 oFr
sym_walk oWake := run ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets oCuts 87 oFr
sym_walk cWalk := run ProverX64V3Clmul.Runtime.ThreadCellInitClosure.code
  ProverX64V3Clmul.Runtime.ThreadCellInitClosure.jumpTargets cCuts 0 cEntry
sym_walk dHead := run ProverX64V3Clmul.Runtime.DropBoxFnOnceSlice.code
  ProverX64V3Clmul.Runtime.DropBoxFnOnceSlice.jumpTargets dCuts 0 dEntry

end ProverAsm.Threads.Start.Once
