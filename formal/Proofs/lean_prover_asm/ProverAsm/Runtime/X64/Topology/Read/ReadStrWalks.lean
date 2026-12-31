module

public import ProverAsm.Runtime.X64.Topology.HashSet.State
public meta import ProverAsm.Runtime.X64.Topology.HashSet.State
public import Bridge.ProverX64V3Clmul.Code.Runtime.FileReadToString
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FileReadToString
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `<&std::fs::File as Read>::read_to_string`: the walks

Regions: `0` the frame, 96 bytes below the entry's RSP (six pushes, 40 bytes, a callee's return slot) and the return
address; `1` the `String`'s header, 24 bytes; read only, `2` the descriptor. At `16` are the 24 bytes of a callee's
result, at `40` the size hint's tag.

The returns: `13` of `buffer_capacity_required`, `38` of `finish_grow`, `54` of `default_read_to_end`, `63` of
`from_utf8`. At `48` the buffer has its size, at `76` the new length is known, `77` is the epilogue.
-/

namespace ProverAsm.Runtime.Topo.ReadStr

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Topo.HashSet
open ProverX64V3Clmul.Runtime.FileReadToString

@[expose] public section

/-- The cuts. -/
def cuts : List Nat := [48, 76, 77]

/-- A state with the known registers `regs`. -/
abbrev cut (regs : List (Reg64 × Sym)) : SState := wst [104, 24, 4] [2] regs

/-- The entry's registers. -/
def regs0 : List (Reg64 × Sym) := [(.rsp, .ptr 0 96), (.rsi, .ptr 1 0), (.rdi, .ptr 2 0)]

/-- The body's registers. -/
def regsB : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 88), (.rbx, .ptr 1 0)]

/-- With the address of the descriptor. -/
def regsF : List (Reg64 × Sym) := (.r14, .ptr 2 0) :: regsB

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets cuts 0 (cut regs0)
sym_walk w13 := run code jumpTargets cuts 13 (cut regsF)
sym_walk w38 := run code jumpTargets cuts 38 (cut regsF)
sym_walk w48 := run code jumpTargets cuts 48 (cut regsF)
sym_walk w54 := run code jumpTargets cuts 54 (cut regsB)
sym_walk w63 := run code jumpTargets cuts 63 (cut regsB)
sym_walk w76 := run code jumpTargets cuts 76 (cut regsB)
sym_walk w77 := run code jumpTargets cuts 77 (cut regsB)

end ProverAsm.Runtime.Topo.ReadStr
