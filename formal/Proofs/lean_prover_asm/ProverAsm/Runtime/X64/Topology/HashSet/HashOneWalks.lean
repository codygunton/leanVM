module

public import ProverAsm.Runtime.X64.Topology.HashSet.State
public meta import ProverAsm.Runtime.X64.Topology.HashSet.State
public import Bridge.Elf.X64.Basic
public meta import Bridge.Elf.X64.Basic
public import Bridge.ProverX64V3Clmul.Code.Std.StringString2
public meta import Bridge.ProverX64V3Clmul.Code.Std.StringString2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `hash_one`: the walks

Regions: `0` the frame, 96 bytes below the entry's RSP and the return address; read only, `1` the hasher's constant.
The hasher is in the frame, at `16`. The cuts `42`, `57` and `71` are in the last rounds: they keep the terms small, and
nothing is said of the words there.
-/

namespace ProverAsm.Runtime.Topo.HashSet.HashOne

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Std.StringString2

@[expose] public section

/-- The cuts. -/
def cuts : List Nat := [42, 57, 71]

/-- A state with the known registers `regs`. -/
def cutH (regs : List (Reg64 × Sym)) : SState := wst [104, 32] [1] regs [(".LCPI573_0", 1)]

/-- The body's registers. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_walk w0 := run code jumpTargets cuts 0 (cutH [(.rsp, .ptr 0 96)])
sym_walk w20 := run code jumpTargets cuts 20 (cutH [(.rsp, .ptr 0 8), (.rbx, .ptr 0 16)])
sym_walk w25 := run code jumpTargets cuts 25 (cutH body)
sym_walk w42 := run code jumpTargets cuts 42 (cutH body)
sym_walk w57 := run code jumpTargets cuts 57 (cutH body)
sym_walk w71 := run code jumpTargets cuts 71 (cutH body)

end ProverAsm.Runtime.Topo.HashSet.HashOne
