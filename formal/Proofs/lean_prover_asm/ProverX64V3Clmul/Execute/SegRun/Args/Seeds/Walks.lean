module

public import ProverAsm.Runtime.X64.Topology.HashSet.StateDef
public import Bridge.Elf.X64.Basic
public meta import Bridge.Elf.X64.Basic
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellClosure0
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Runtime.X64.Topology.HashSet.StateDef

/-!
# The seeds' `reserve_rehash`, x86v3clmul: the walks

`RawTable<(u32, Cell)>::reserve_rehash` on a table without a block. Region `0` is the frame, 112 bytes below the entry's RSP and the return
address; region `1` is the header. The cuts: `32` after `fallible_with_capacity`. No walk leaves the others: the rehash in place (`158`, `174`), the
overflow's panic (`319`, `320`), the old table's scan (`41`) and its block's `free` (`140`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args.Seeds

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime.Topo.HashSet (wst)
open ProverX64V3Clmul.Execute.ExecuteCellClosure0

@[expose] public section

/-- The cuts. -/
def cuts : List Nat := [32, 41, 140, 158, 174, 319, 320]

/-- The entry's state: the header is only read. -/
def cutE : SState := wst [120, 32] [1] [(.rsp, .ptr 0 112), (.rdi, .ptr 1 0)]

/-- The state after the call: the header is written. -/
def cutP : SState := wst [120, 32] [] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

end

set_option Elab.async false

sym_walk w0 := run code (jumpTable code) cuts 0 cutE
sym_walk w32 := run code (jumpTable code) cuts 32 cutP

end ProverX64V3Clmul.Execute.SegRun.Args.Seeds
