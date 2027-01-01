module

public import ProverX64V3Clmul.Runtime.Threads.Start.CallSites
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.Register
import all ProverX64V3Clmul.Runtime.Threads.Start.CallSites

/-!
# The walks of the spawn hooks' call of `register` (threads, a thread's start)

- `hkReg91`: the spawn hooks' call of `register` (91, the 112 bytes of the hooks' frame and the 8 below it);
- `rgRun`: `register` (`Register.code`, ingested up to its fallback `.LRegister_2`) from its entry, the GOT slot of
  `__cxa_thread_atexit_impl` holding its address (`rgEntry`, as `Register.entryS`): the callee-saved registers and
  RAX pushed to the 56 bytes below RSP, the slot compared with `0`; at `0` out to the fallback (`rgRun.S0`), else the
  registers restored and the tail jump to `__cxa_thread_atexit_impl` (`rgRun.S1`), RDI the destructor (RSI at the
  entry), RSI the object (RDI), RDX `__dso_handle`'s word.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- At `register`'s entry (as `Register.entryS`): region 0 the 56 bytes below RSP and the return address, region 1
the GOT slot of `__cxa_thread_atexit_impl`, read only, holding its address. -/
def rgEntry : SState :=
  (initRo [1] [64, 8] [(.rsp, .ptr 0 56)] [(gotLabel "__cxa_thread_atexit_impl", 1)]).withKnownBytes
    1 0 8 (.label "__cxa_thread_atexit_impl")

end

set_option Elab.async false

sym_walk hkReg91 := run ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code
  ProverX64V3Clmul.Pool.Closure0Closure1Closure0.jumpTargets [92] 91 (cPlt 120 8)

sym_walk rgRun := run ProverX64V3Clmul.Runtime.Register.code [] [] 0 rgEntry

end ProverAsm.Threads.Start
