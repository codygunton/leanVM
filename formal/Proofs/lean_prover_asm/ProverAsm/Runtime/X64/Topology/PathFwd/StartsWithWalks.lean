module

public import ProverAsm.Runtime.X64.Topology.PathBack.Frame
public meta import ProverAsm.Runtime.X64.Topology.PathBack.Frame
public import Bridge.ProverX64V3Clmul.Code.Runtime.PathStartsWith
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.PathStartsWith
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Path::_starts_with`: the walks

Region `0` is the frame, 448 bytes below the entry's RSP and the return address. In it the path's `Components` are at
`336`, the prefix's at `232`, the components `next` returns at `64` and `8`. The entry reads the first byte of the
path and of the prefix where there is one, a read-only region each.

The cuts, by directive: `25` past the reads, `61` and `64` the returns of the two calls of `next`, `81` the return of
`eq`.
-/

namespace ProverAsm.Runtime.Topo.StartsWith

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime.Topo.PathBack (cutS)
open ProverX64V3Clmul.Runtime.PathStartsWith

set_option Elab.async false

@[expose] public section

/-- A state with windows of the sizes `w`, the known registers `regs`, the aliases `al` and the known bytes `kn`. -/
def cut (w : List Nat) (regs : List (Reg64 × Sym)) (al : List (Sym × Nat × Int)) (kn : List Write) : SState :=
  cutS (456 :: w) (List.range' 1 w.length) regs al kn

/-- The entry's registers. -/
def ent : List (Reg64 × Sym) := [(.rsp, .ptr 0 448)]

/-- RSP and RBP in the body. -/
def sp : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 440)]

/-- The loop's registers. -/
def body : List (Reg64 × Sym) := sp ++ [(.rbx, .ptr 0 176), (.r12, .ptr 0 8), (.r13, .ptr 0 232), (.r15, .ptr 0 353)]

/-- The path's `Components` past its first component: no prefix, `front` and `back` at `2`, the root flag `h`. -/
def kn (h : Nat) : List Write := [⟨0, 352, 1, .lit 255⟩, ⟨0, 392, 1, .lit 2⟩, ⟨0, 393, 1, .lit 2⟩, ⟨0, 394, 1, .lit h⟩]

sym_walk wE00 := run code jumpTargets [25] 0 (cut [] (ent ++ [(.rsi, .lit 0), (.rcx, .lit 0)]) [] [])
sym_walk wE01 := run code jumpTargets [25] 0 (cut [1] (ent ++ [(.rsi, .lit 0)]) [(.reg .rdx, 1, 0)] [])
sym_walk wE10 := run code jumpTargets [25] 0 (cut [1] (ent ++ [(.rcx, .lit 0)]) [(.reg .rdi, 1, 0)] [])
sym_walk wE11 := run code jumpTargets [25] 0 (cut [1, 1] ent [(.reg .rdi, 1, 0), (.reg .rdx, 2, 0)] [])
sym_walk w25 := run code jumpTargets [] 25 (cut [] sp [] [])
sym_walk w61 := run code jumpTargets [] 61 (cut [] body [] [])
sym_walk w64 := run code jumpTargets [] 64 (cut [] body [] [])
sym_walk w81a := run code jumpTargets [] 81 (cut [] body [] (kn 0))
sym_walk w81b := run code jumpTargets [] 81 (cut [] body [] (kn 1))

end

end ProverAsm.Runtime.Topo.StartsWith
