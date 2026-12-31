module

public import ProverAsm.Runtime.X64.Topology.HashSet.State
public meta import ProverAsm.Runtime.X64.Topology.HashSet.State
public import Bridge.Elf.X64.Basic
public meta import Bridge.Elf.X64.Basic
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow
public meta import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `finish_grow` of `alloc`, for bytes: the walks

Regions: `0` the frame, 48 bytes below the entry's RSP and the return address; `1` the result, 24 bytes; read only,
`2` and `3` the GOT slots of `malloc` and `realloc`. The cuts are `14` and `24`, before the calls;
`17` and `29` are the calls' returns.
-/

namespace ProverAsm.Runtime.Topo.Inner.Grow

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime.Topo.HashSet (wst)
open ProverX64V3Clmul.Isa.RawVecInnerFinishGrow

@[expose] public section

/-- The regions' labels. -/
def labs : List (Label × Nat) := [(gotLabel "malloc", 2), (gotLabel "realloc", 3)]

/-- The GOT slots. -/
def slots : List Write := [⟨2, 0, 8, .label "malloc"⟩, ⟨3, 0, 8, .label "realloc"⟩]

/-- A state with the known registers `regs`. -/
def cutG (regs : List (Reg64 × Sym)) : SState := wst [56, 24, 8, 8] [2, 3] regs labs slots

/-- The body's registers. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

end

set_option Elab.async false

sym_walk w0 := run code jumpTargets [14, 24] 0 (cutG [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)])
sym_walk w14 := run code jumpTargets [] 14 (cutG body)
sym_walk w24 := run code jumpTargets [] 24 (cutG body)
sym_walk w17 := run code jumpTargets [] 17 (cutG body)
sym_walk w29 := run code jumpTargets [] 29 (cutG body)

end ProverAsm.Runtime.Topo.Inner.Grow
