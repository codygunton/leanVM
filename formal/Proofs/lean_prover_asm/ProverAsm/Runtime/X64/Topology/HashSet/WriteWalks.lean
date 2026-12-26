module

public import ProverAsm.Runtime.X64.Topology.HashSet.State
public meta import ProverAsm.Runtime.X64.Topology.HashSet.State
public import Bridge.ProverX64V3Clmul.Code.Std.HasherWrite
public meta import Bridge.ProverX64V3Clmul.Code.Std.HasherWrite
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Hasher::write`: the walks

Regions: `0` the frame, 8 bytes below the entry's RSP and the return address; `1` the hasher, 72 bytes; `2` the bytes
of the message a walk reads, by the address the code computes (`al`). The cuts are every label but the entry's, so
no walk reads the message twice, and `90` is the head of the loop over its words.
-/

namespace ProverAsm.Runtime.Topo.HashSet.Write

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Std.HasherWrite

@[expose] public section

/-- The cuts. -/
def cuts : List Nat := [13, 28, 34, 37, 42, 53, 78, 90, 115, 118, 130, 137, 140, 146]

/-- The state at a cut, reading `n` bytes of the message at the address `a`. -/
def cutW (n : List Nat) (a : List (Sym × Nat × Int)) : SState :=
  wst (16 :: 72 :: n) (List.range' 2 n.length) [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)] [] [] a

/-- The entry's state. -/
def cutE : SState := wst [16, 72] [] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)]

/-- The message's address, `r` bytes on. -/
def at_ (r : Reg64) : Sym := .bin .add .W64 (.reg .rsi) (.reg r)

end

set_option Elab.async false

sym_walk w0 := run code jumpTargets cuts 0 cutE
sym_walk w13 := run code jumpTargets cuts 13 (cutW [4] [(.reg .rsi, 2, 0)])
sym_walk w28 := run code jumpTargets cuts 28 (cutW [2] [(at_ .rax, 2, 0)])
sym_walk w34 := run code jumpTargets cuts 34 (cutW [] [])
sym_walk w37 := run code jumpTargets cuts 37 (cutW [1] [(at_ .rax, 2, 0)])
sym_walk w42 := run code jumpTargets cuts 42 (cutW [] [])
sym_walk w53 := run code jumpTargets cuts 53 (cutW [] [])
sym_walk w78 := run code jumpTargets cuts 78 (cutW [] [])
sym_walk w90 := run code jumpTargets cuts 90 (cutW [8] [(at_ .r8, 2, 0)])
sym_walk w115 := run code jumpTargets cuts 115 (cutW [] [])
sym_walk w118 := run code jumpTargets cuts 118 (cutW [4] [(at_ .r8, 2, 0)])
sym_walk w130 := run code jumpTargets cuts 130 (cutW [2] [(.bin .add .W64 (.reg .rax) (at_ .r8), 2, 0)])
sym_walk w137 := run code jumpTargets cuts 137 (cutW [] [])
sym_walk w140 := run code jumpTargets cuts 140
  (cutW [1] [(.bin .add .W64 (.reg .rsi) (.bin .add .W64 (.reg .rax) (.reg .r8)), 2, 0)])
sym_walk w146 := run code jumpTargets cuts 146 (cutW [] [])

end ProverAsm.Runtime.Topo.HashSet.Write
