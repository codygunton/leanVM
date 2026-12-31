module

public import ProverAsm.Runtime.X64.Topology.Read.Contract
public meta import ProverAsm.Runtime.X64.Topology.Read.Contract
public import ProverAsm.Runtime.X64.Topology.HashSet.State
public meta import ProverAsm.Runtime.X64.Topology.HashSet.State
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowStd
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowStd
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `RawVecInner::finish_grow` of `std`, for bytes: the walks

Regions: `0` the frame, 80 bytes below the entry's RSP (six pushes, 24 bytes, a callee's return slot) and the return
address; `1` the result, 24 bytes; read only, `2` and `3` the GOT slots of `realloc` and `malloc`. The alignment and
the element's size are the literal `1`.

`28` is the call of `realloc`, for a buffer with a block, `56` that of `malloc`; `79` and `88` are their returns. The
calls of `posix_memalign` are for an alignment above the size: the walks stop there, on conditions that a positive size
refutes.
-/

namespace ProverAsm.Runtime.Topo.FinishGrow

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Topo.HashSet
open ProverX64V3Clmul.Runtime.FinishGrowStd

@[expose] public section

/-- The cuts. -/
def cuts : List Nat := [28, 56]

/-- The regions' labels. -/
def labs : List (Label × Nat) := [(gotLabel "realloc", 2), (gotLabel "malloc", 3)]

/-- The GOT slots. -/
def slots : List Write := [⟨2, 0, 8, .label "realloc"⟩, ⟨3, 0, 8, .label "malloc"⟩]

/-- A state with the known registers `regs`. -/
abbrev cut (regs : List (Reg64 × Sym)) : SState := wst [88, 24, 8, 8] [2, 3] regs labs slots

/-- The entry's registers. -/
def regs0 : List (Reg64 × Sym) := [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0), (.r8, .lit 1), (.r9, .lit 1)]

/-- The registers before a call. -/
def regs1 : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72), (.rbx, .ptr 1 0), (.r8, .lit 1)]

/-- The registers after it. -/
def regs2 : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72), (.rbx, .ptr 1 0)]

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets cuts 0 (cut regs0)
sym_walk w28 := run code jumpTargets cuts 28 (cut regs1)
sym_walk w56 := run code jumpTargets cuts 56 (cut regs1)
sym_walk w79 := run code jumpTargets cuts 79 (cut regs2)
sym_walk w88 := run code jumpTargets cuts 88 (cut regs2)

end ProverAsm.Runtime.Topo.FinishGrow
