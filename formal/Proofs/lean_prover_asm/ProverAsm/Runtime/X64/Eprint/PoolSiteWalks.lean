module

public import ProverAsm.Runtime.X64.Eprint.Contract
public meta import ProverAsm.Runtime.X64.Eprint.Contract
public import ProverAsm.Runtime.X64.Eprint.NumTo
public meta import ProverAsm.Runtime.X64.Eprint.NumTo
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure02
public meta import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure02
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The message for a refused worker thread: the walks

In the closure that sets the worker pool up: `w721` goes from the way where the thread's blocks are given back, the error in R14, to the call of
`__eprint`, and `w733` from its return to the call of `std::process::abort`. Region `0` is the return address below RSP and the 272 bytes from
RSP on.
-/

namespace ProverAsm.Runtime.Eprint.PoolSite

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

set_option Elab.async false

@[expose] public section

/-- `<std::io::Error as Display>::fmt`. -/
def ioErrorFmtLabel : Label := "_RNvXs3_NtNtCskADBYZwJmSU_4core2io5errorNtB5_5ErrorNtNtB9_3fmt7Display3fmt"

/-- The template of the message. -/
def poolTemplateLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.24"

/-- `std::process::abort`. -/
def processAbortLabel : Label := "_RNvNtCs8ZKwes1zzDd_3std7process5abort"

sym_walk w721 := run code jumpTargets [] 721 (init [280] [(.rsp, .ptr 0 8)])
sym_walk w733 := run code jumpTargets [] 733 (init [8] [(.rsp, .ptr 0 8)])

end

end ProverAsm.Runtime.Eprint.PoolSite
