module

public import ProverAsm.Heavy
public import Elf.X64.Sym
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Runtime.LazyKeyLazyInit
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.LazyKeyLazyInit

/-!
# The walks of `LazyKey::lazy_init` (threads, a thread's start)

`thread_start` calls `LazyKey::lazy_init` (`LazyKeyLazyInit.code`) for std's key `DTORS` when no thread has made it
yet. Directive 0 is its label, 1-4 the prologue (`pushq %rbp`, `movq %rsp, %rbp`, `pushq %rbx`, `subq $24, %rsp`): the
frame is 40 bytes below the return address, RBP 32 into it. It reads the key's destructor (`DTORS+8`, 5 and 14), makes
a key (`pthread_key_create`, 8), and where that key is `0` makes another and deletes the first (17, 22); then it
installs its key in `DTORS` by `lock cmpxchgq` (30), and where another thread has installed one first deletes its own
(33). It returns the installed key (42). The stops: a failed `pthread_key_create` (47, `write_fmt` then `abort`), a
second key `0` (55), a failed `pthread_key_delete` (60, `key::unix::fail`).

The walks run the code between the accesses of `DTORS` (the key's two words, region 0 of `lDtors`, read only in the
loads) and the calls; the loads are stepped alone. The `lock cmpxchgq` at 30 is a cut: the symbolic executor does not
step it (its success is not known), and it is stepped as `Pool/Join.lean` steps the join, from any memory.
-/

namespace ProverAsm.Threads.Start.LazyInit

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Runtime

@[expose] public section

/-- At the entry: region 0 the 40 bytes below RSP and the return address. -/
def lEntry : SState := init [48] [(.rsp, .ptr 0 40)]

/-- After the prologue: the frame, RSP at its base and RBP 32 into it. -/
def lFr : SState := init [48] [(.rsp, .ptr 0 0), (.rbp, .ptr 0 32)]

/-- std's static `DTORS` key: the key, then its destructor. -/
def dtorsLabel : Label := "_RNvNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local5guard3key6enable5DTORS"

/-- At a load of `DTORS`' destructor: its word at `DTORS + 8` alone, read only (`DTORS` is 8 below it). -/
def lFn : SState := { init [8] [] [] [] [(.label dtorsLabel, 0, -8)] with roRegions := [0] }

/-- The cuts: the loads of `DTORS`, the calls, the `lock cmpxchgq`, the return. -/
def lCuts : List Nat := [5, 8, 14, 17, 22, 30, 33, 42, 47, 55, 60]

/-- At a direct call after the prologue: the frame and the 8 bytes below it (the return address's slot), RSP 8 into
them and RBP 40. -/
def lCall : SState := init [56] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 40)]

/-- At the return (42): the frame, RSP at the return address (40 into it). -/
def lRetS : SState := init [48] [(.rsp, .ptr 0 40)]

end

set_option Elab.async false

sym_walk lHead := run LazyKeyLazyInit.code LazyKeyLazyInit.jumpTargets lCuts 0 lEntry
sym_walk lMake := run LazyKeyLazyInit.code LazyKeyLazyInit.jumpTargets lCuts 6 lFr
sym_walk lMade := run LazyKeyLazyInit.code LazyKeyLazyInit.jumpTargets lCuts 9 lFr
sym_walk lMake2 := run LazyKeyLazyInit.code LazyKeyLazyInit.jumpTargets lCuts 15 lFr
sym_walk lMade2 := run LazyKeyLazyInit.code LazyKeyLazyInit.jumpTargets lCuts 18 lFr
sym_walk lDel := run LazyKeyLazyInit.code LazyKeyLazyInit.jumpTargets lCuts 23 lFr
sym_walk lSwap := run LazyKeyLazyInit.code LazyKeyLazyInit.jumpTargets lCuts 31 lFr
sym_walk lDel2 := run LazyKeyLazyInit.code LazyKeyLazyInit.jumpTargets lCuts 34 lFr

/-! The calls that end the start (47, 55: the messages on keys; 60: `key::unix::fail`) and the return (42). -/

sym_walk lCall47 := run LazyKeyLazyInit.code LazyKeyLazyInit.jumpTargets [] 47 lCall
sym_walk lCall55 := run LazyKeyLazyInit.code LazyKeyLazyInit.jumpTargets [] 55 lCall
sym_walk lCall60 := run LazyKeyLazyInit.code LazyKeyLazyInit.jumpTargets [] 60 lCall
sym_walk lRet42 := run LazyKeyLazyInit.code LazyKeyLazyInit.jumpTargets [] 42 lRetS

/-! The loads of `DTORS`'s destructor, each one instruction. -/

sym_walk dtors5 := run LazyKeyLazyInit.code LazyKeyLazyInit.jumpTargets [6] 5 lFn
sym_walk dtors14 := run LazyKeyLazyInit.code LazyKeyLazyInit.jumpTargets [15] 14 lFn

end ProverAsm.Threads.Start.LazyInit
