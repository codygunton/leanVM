module

public import ProverAsm.Runtime.X64.Topology.PathBack.Frame
public meta import ProverAsm.Runtime.X64.Topology.PathBack.Frame
public import Bridge.ProverX64V3Clmul.Code.Runtime.PathNextBack
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.PathNextBack
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `<Components as DoubleEndedIterator>::next_back`: the walks

Region `0` is the frame, 128 bytes below the entry's RSP and the return address: the callee's result from `16`, a
spilled pointer at `8`. Region `1` is the result, `2` `self`, `3` one or two bytes of the path. The entry's walk knows
the front's state `1` and the back's state `2`, and is made for each value of the root byte. The cuts, by directive:
`40` the loop of a path with a root, `104` its root, `114` the loop of a path without one, `125` to `138` its test of a
first `.`, `208` to `234` the same test at the path's start, `261` and `263` the return with and without a tag to
write; no run reaches `273` (a state that is not one) or the failed slice checks `279`, `293` and `297`.
-/

namespace ProverAsm.Runtime.Topo.PathBack.Next

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime.PathNextBack

set_option Elab.async false

@[expose] public section

/-- The callee-saved registers the function never uses. -/
def kp : List Reg64 := []

/-- Where it saves the others. -/
def rs : List (Nat × Reg64) := [(80, .rbx), (88, .r12), (96, .r13), (104, .r14), (112, .r15), (120, .rbp)]

/-- RSP, RBP, the result and `self`. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 120), (.rbx, .ptr 1 0), (.r14, .ptr 2 0)]


sym_walk wEntry0 := run code jumpTargets [40, 104, 114, 261, 263, 273, 279, 293, 297, 125, 129, 215, 234] 0
  (cutS [136, 56, 59] [] [(.rsp, .ptr 0 128), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)] [] [⟨2, 56, 1, .lit 1⟩, ⟨2, 57, 1, .lit 2⟩, ⟨2, 58, 1, .lit 0⟩])
sym_walk wEntry1 := run code jumpTargets [40, 104, 114, 261, 263, 273, 279, 293, 297, 125, 129, 215, 234] 0
  (cutS [136, 56, 59] [] [(.rsp, .ptr 0 128), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)] [] [⟨2, 56, 1, .lit 1⟩, ⟨2, 57, 1, .lit 2⟩, ⟨2, 58, 1, .lit 1⟩])
sym_walk w40 := run code jumpTargets [40, 104, 114, 261, 263, 273, 279, 293, 297, 125, 129, 215, 234] 40
  (cutS [136, 56, 59] [] body)
sym_walk w47 := run code jumpTargets [40, 104, 114, 261, 263, 273, 279, 293, 297, 125, 129, 215, 234] 47
  (cutS [136, 56, 59] [] body)
sym_walk w104 := run code jumpTargets [40, 104, 114, 261, 263, 273, 279, 293, 297, 125, 129, 215, 234] 104
  (cutS [136, 56, 59] [] body)
sym_walk w114 := run code jumpTargets [40, 104, 114, 261, 263, 273, 279, 293, 297, 125, 129, 215, 234] 114
  (cutS [136, 56, 59] [] body)
sym_walk w138 := run code jumpTargets [40, 104, 114, 261, 263, 273, 279, 293, 297, 125, 129, 215, 234] 138
  (cutS [136, 56, 59] [] body)
sym_walk w150 := run code jumpTargets [40, 104, 114, 261, 263, 273, 279, 293, 297, 125, 129, 215, 234] 150
  (cutS [136, 56, 59] [] body)
sym_walk w263 := run code jumpTargets [] 263
  (cutS [136, 56, 59] [] body)
sym_walk w261 := run code jumpTargets [] 261
  (cutS [136, 56, 59] [] body)
sym_walk w125 := run code jumpTargets [40, 104, 114, 261, 263, 273, 279, 293, 297, 125, 129, 215, 234] 125
  (cutS [136, 56, 59, 1] [3] (body ++ [(.r8, .ptr 3 0)]))
sym_walk w129 := run code jumpTargets [40, 104, 114, 261, 263, 273, 279, 293, 297, 125, 129, 215, 234] 129
  (cutS [136, 56, 59, 2] [3] (body ++ [(.r8, .ptr 3 0)]))
sym_walk w215 := run code jumpTargets [40, 104, 114, 261, 263, 273, 279, 293, 297, 125, 129, 215, 234] 215
  (cutS [136, 56, 59, 1] [3] (body ++ [(.r8, .ptr 3 0)]))
sym_walk w234 := run code jumpTargets [40, 104, 114, 261, 263, 273, 279, 293, 297, 125, 129, 215, 234] 234
  (cutS [136, 56, 59, 2] [3] (body ++ [(.r8, .ptr 3 0)]))

end

end ProverAsm.Runtime.Topo.PathBack.Next
