module

public import ProverAsm.Runtime.X64.Topology.HashSet.State
public meta import ProverAsm.Runtime.X64.Topology.HashSet.State
public import Bridge.Elf.X64.Basic
public meta import Bridge.Elf.X64.Basic
public import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal3
public meta import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal3
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `do_reserve_and_handle`: the walks

Regions: `0` the frame, 48 bytes below the entry's RSP and the return address; `1` the vector's capacity and address.
The cuts are the two calls of `handle_error`, `28` and `31`; `19` is the return of `finish_grow`.
-/

namespace ProverAsm.Runtime.Topo.HashSet.Reserve

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Std.AllocGlobal3

@[expose] public section

/-- A state with the known registers `regs`. -/
def cutR (regs : List (Reg64 × Sym)) : SState := wst [56, 16] [] regs

/-- The body's registers. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

/-- The registers at a call that does not return. -/
def bare : List (Reg64 × Sym) := [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_walk w0 := run code jumpTargets [28, 31] 0 (cutR [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)])
sym_walk w19 := run code jumpTargets [28, 31] 19 (cutR body)
sym_walk w28 := run code jumpTargets [28, 31] 28 (cutR bare)
sym_walk w31 := run code jumpTargets [28, 31] 31 (cutR bare)

end ProverAsm.Runtime.Topo.HashSet.Reserve
