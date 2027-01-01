module

public import ProverAsm.Heavy
public import Elf.X64.Sym
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Std.GetOrInitClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Std.GetOrInitClosure0

/-!
# The walks of the start's small callees (threads, a thread's start)

Three functions that a worker's start calls. Two are walked already, for the spawn loop; their walks serve here too:

- **`register`** (`Register.code`, std's `thread_local::destructors::linux_like::register`, called by the spawn hooks
  at their directive 91 with RDI `SPAWN_HOOKS`' word and RSI its destructor). The pinned file ingests it up to
  `.LBB1017_2` (`ingest_x64_prover_cut`). Its walk is `ProverX64V3Clmul.Runtime.Register`'s `head` and `tail`
  (`Runtime/Register.lean`): the frame's 56 bytes written, the GOT slot of `__cxa_thread_atexit_impl` compared with
  `0` (`head_exit`), and, the slot holding that function's address, not `0` (`RegisterPre`), the frame popped and a
  tail call through the slot (`tail_exit`) with RDI the destructor, RSI the object and RDX `__dso_handle`
  (`tail_regs`). So a worker's `register` is one library call of `StartCalls`' `__cxa_thread_atexit_impl`, from
  `register`'s caller's frame; the list of destructors (the fallback, not ingested) is not reached.
- **`SpawnHooks::drop`** (`SpawnHooksDrop.code`, called by the spawn hooks at their directive 23 with RDI the old
  hooks' word in their frame). Its walk is `ProverAsm.Runtime.Spawn.HooksDrop.wEntry`
  (`ProverAsm/Runtime/X64/Spawn/HooksDrop.lean`), from the word known `0`: it stores the `0` it read and returns,
  reaching no count, hook or `free`. The old hooks of a new thread are none (`FreshTls`: `SPAWN_HOOKS` is `0`).
- **`OnceLock<Thread>::initialize`** (`GetOrInitClosure0.code`, the parallel crate's `handle.set(current())`, called
  by the pool's loop head at its directive 247 with RDI the worker's record and RSI the closure's environment),
  walked here: it loads the record's `Once` word (`8(%rdi)`, directive 1); at `0` (futex `Once`'s COMPLETE) it
  returns (4), else it calls std's futex `Once::call` (16, `Isa/OnceCall`) with the `call_once_force` closure's
  vtable, and after it returns (18). `iHead` (the entry to 4 or 16) and `iRet` (after the call, to 18) touch the frame
  and the `Once` word only. A new worker's record is not complete (its word not `0`), so its start takes the call
  (the loop head's `once31` reads the word, and `sOnce` goes on to 247): `Once::call`
  and the closure (which stores the handle in the record) are still to walk in the threads' model; the closure is
  not ingested yet.
-/

namespace ProverAsm.Threads.Start.Callees

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- At `initialize`'s entry: region 0 the 40 bytes below RSP and the return address; region 1 the record's `Once`
word, RDI 8 below it. -/
def iEntry : SState := init [48, 4] [(.rsp, .ptr 0 40), (.rdi, .ptr 1 (-8))]

/-- After `Once::call` returns (17): the frame alone, RSP at its base. -/
def iFr : SState := init [48] [(.rsp, .ptr 0 0)]

/-- `initialize`'s cuts: the return on a complete `Once` (4), the call of `Once::call` (16) and the return after
it (18). -/
def iCuts : List Nat := [4, 16, 18]

end

set_option Elab.async false

sym_walk iHead := run ProverX64V3Clmul.Std.GetOrInitClosure0.code ProverX64V3Clmul.Std.GetOrInitClosure0.jumpTargets
  iCuts 0 iEntry
sym_walk iRet := run ProverX64V3Clmul.Std.GetOrInitClosure0.code ProverX64V3Clmul.Std.GetOrInitClosure0.jumpTargets
  iCuts 17 iFr

end ProverAsm.Threads.Start.Callees
