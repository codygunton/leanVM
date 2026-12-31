module

public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The calls of `__eprint` in `execute_once`: the walks

Each walk goes from the code that follows the last call before the message to the call of `__eprint`. Region `0` is the return address below RSP and the
bytes from RSP on that the message is built in.

- `wProf` from `1721`, after `Result::expect` of the write of the profile: the path, a `String` that RBX points to, the message at `112`.
- `wCycles` from `2012`: the total, a `String` at `80`, the message at `208`.
-/

namespace ProverAsm.Runtime.Eprint.OnceSites

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

set_option Elab.async false

sym_walk wProf := run code [] [] 1721 (init [136] [(.rsp, .ptr 0 8)])
sym_walk wCycles := run code [] [] 2012 (init [232] [(.rsp, .ptr 0 8)])

end ProverAsm.Runtime.Eprint.OnceSites
