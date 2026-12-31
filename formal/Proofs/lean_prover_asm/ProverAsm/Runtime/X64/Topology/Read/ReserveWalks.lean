module

public import ProverAsm.Runtime.X64.Topology.Read.Contract
public meta import ProverAsm.Runtime.X64.Topology.Read.Contract
public import ProverAsm.Runtime.X64.Topology.HashSet.State
public meta import ProverAsm.Runtime.X64.Topology.HashSet.State
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveStd
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveStd
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `RawVecInner::reserve::do_reserve_and_handle` of `std`, for bytes: the walks

Regions: `0` the frame, 64 bytes below the entry's RSP (three pushes, 32 bytes, a callee's return slot) and the return
address; `1` the `Vec`'s capacity and address, 16 bytes. The alignment and the element's size are the literal `1`.
At `8` the sum did not overflow, at `36` it did. `26` is `finish_grow`'s return, its result 24 bytes from the frame's
offset `16`.
-/

namespace ProverAsm.Runtime.Topo.Reserve

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Topo.HashSet
open ProverX64V3Clmul.Runtime.ReserveStd

@[expose] public section

/-- The cuts. -/
def cuts : List Nat := [8, 36]

/-- A state with the known registers `regs`. -/
abbrev cut (regs : List (Reg64 × Sym)) : SState := wst [72, 16] [] regs

/-- The entry's registers. -/
def regs0 : List (Reg64 × Sym) := [(.rsp, .ptr 0 64), (.rdi, .ptr 1 0), (.rcx, .lit 1), (.r8, .lit 1)]

/-- The registers at `8`. -/
def regs8 : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .ptr 0 56), (.rdi, .ptr 1 0), (.rcx, .lit 1), (.r8, .lit 1)]

/-- The registers after the call. -/
def regs26 : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 56), (.rbx, .ptr 1 0)]

/-- Twice the old capacity. -/
def twiceS : Sym := .bin .add .W64 (.load 1 0 8) (.load 1 0 8)

/-- The bytes asked for, if they are more. -/
def bigS : Sym :=
  .ite (.and (.not (.cmp .ult .W64 (.reg .rsi) twiceS)) (.not (.cmp .eq .W64 (.reg .rsi) twiceS))) (.reg .rsi) twiceS

/-- The new capacity: at least 8 bytes. -/
def capS : Sym := .ite (.or (.cmp .ult .W64 bigS (.lit 8)) (.cmp .eq .W64 bigS (.lit 8))) (.lit 8) bigS

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets cuts 0 (cut regs0)
sym_walk w8 := run code jumpTargets cuts 8 (cut regs8)
sym_walk w36 := run code jumpTargets cuts 36 (cut [(.rsp, .ptr 0 8)])
sym_walk w26 := run code jumpTargets cuts 26 (cut regs26)

end ProverAsm.Runtime.Topo.Reserve
