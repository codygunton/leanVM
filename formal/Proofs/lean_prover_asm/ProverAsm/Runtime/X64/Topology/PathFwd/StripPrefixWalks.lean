module

public import ProverAsm.Runtime.X64.Topology.PathBack.Frame
public meta import ProverAsm.Runtime.X64.Topology.PathBack.Frame
public import Bridge.ProverX64V3Clmul.Code.Runtime.PathStripPrefix
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.PathStripPrefix
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Path::_strip_prefix`: the walks

Region `0` is the frame, 528 bytes below the entry's RSP and the return address. In it the path's `Components` are at
`392`, the prefix's at `120`, the components `next` returns at `64` and `8`. The entry reads the first byte of the
path and of the prefix where there is one, a read-only region each.

The cuts, by directive: `25` past the reads, `65` and `68` the returns of the two calls of `next`, `86` the return of
`eq`, `109` nothing left of the prefix, `143` the return of `as_path`.
-/

namespace ProverAsm.Runtime.Topo.StripPrefix

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime.Topo.PathBack (cutS)
open ProverX64V3Clmul.Runtime.PathStripPrefix

set_option Elab.async false

@[expose] public section

/-- A state with windows of the sizes `w`, the known registers `regs`, the aliases `al` and the known bytes `kn`. -/
def cut (w : List Nat) (regs : List (Reg64 × Sym)) (al : List (Sym × Nat × Int)) (kn : List Write) : SState :=
  cutS (536 :: w) (List.range' 1 w.length) regs al kn

/-- The entry's registers. -/
def ent : List (Reg64 × Sym) := [(.rsp, .ptr 0 528)]

/-- RSP and RBP in the body. -/
def sp : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 520)]

/-- The loop's registers. -/
def body : List (Reg64 × Sym) := sp ++ [(.r15, .ptr 0 409)]

/-- The path's `Components` past its first component: no prefix, `front` and `back` at `2`, the root flag `h`. -/
def kn (h : Nat) : List Write := [⟨0, 408, 1, .lit 255⟩, ⟨0, 448, 1, .lit 2⟩, ⟨0, 449, 1, .lit 2⟩, ⟨0, 450, 1, .lit h⟩]

sym_walk wE00 := run code jumpTargets [25] 0 (cut [] (ent ++ [(.rsi, .lit 0), (.rcx, .lit 0)]) [] [])
sym_walk wE01 := run code jumpTargets [25] 0 (cut [1] (ent ++ [(.rsi, .lit 0)]) [(.reg .rdx, 1, 0)] [])
sym_walk wE10 := run code jumpTargets [25] 0 (cut [1] (ent ++ [(.rcx, .lit 0)]) [(.reg .rdi, 1, 0)] [])
sym_walk wE11 := run code jumpTargets [25] 0 (cut [1, 1] ent [(.reg .rdi, 1, 0), (.reg .rdx, 2, 0)] [])
sym_walk w25 := run code jumpTargets [] 25 (cut [] sp [] [])
sym_walk w65 := run code jumpTargets [] 65 (cut [] body [] [])
sym_walk w68 := run code jumpTargets [109] 68 (cut [] body [] [])
sym_walk w109 := run code jumpTargets [109] 109 (cut [] body [] [])
sym_walk w86a := run code jumpTargets [] 86 (cut [] body [] (kn 0))
sym_walk w86b := run code jumpTargets [] 86 (cut [] body [] (kn 1))
sym_walk w143 := run code jumpTargets [] 143 (cut [] sp [] [])

end

end ProverAsm.Runtime.Topo.StripPrefix
