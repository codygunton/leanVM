module

public import ProverAsm.Runtime.X64.Topology.PathBack.Frame
public meta import ProverAsm.Runtime.X64.Topology.PathBack.Frame
public import Bridge.ProverX64V3Clmul.Code.Runtime.PathAsPath
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.PathAsPath
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Components::as_path`: the walks

Region `0` is the frame, 192 bytes below the entry's RSP and the return address: the callee's result from `8`, the copy
of `self` from `80`. Region `1` is `self` at the entry, later one or two bytes of the path. The cuts, by directive:
`32` after the copy, `40` to `69` the trim of a front that is past the root, `72` and `79` the tests of the back's and
the front's state, `88`, `109` and `175` the three calls of `parse_next_component_back`, one per loop, `140` to `172`
the test of a first `.` in the third loop, `128` the return, `191` and `196` the failed slice checks.
-/

namespace ProverAsm.Runtime.Topo.PathBack.AsPath

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime.PathAsPath

set_option Elab.async false

@[expose] public section

/-- The callee-saved registers the function never uses. -/
def kp : List Reg64 := []

/-- Where it saves the others. -/
def rs : List (Nat × Reg64) := [(144, .rbx), (152, .r12), (160, .r13), (168, .r14), (176, .r15), (184, .rbp)]

/-- RSP and RBP. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 184)]

/-- The registers of the loops. -/
def loop : List (Reg64 × Sym) := body ++ [(.r15, .ptr 0 8), (.r12, .ptr 0 80)]


sym_walk wEntry := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 0
  (cutS [200, 59] [1] [(.rsp, .ptr 0 192), (.rdi, .ptr 1 0)])
sym_walk w32 := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 32
  (cutS [200] [] body)
sym_walk w56 := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 56
  (cutS [200] [] body)
sym_walk w61 := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 61
  (cutS [200] [] body)
sym_walk w69 := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 69
  (cutS [200] [] body)
sym_walk w72 := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 72
  (cutS [200] [] body)
sym_walk w79 := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 79
  (cutS [200] [] body)
sym_walk w103 := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 103
  (cutS [200] [] body)
sym_walk w128 := run code jumpTargets [] 128
  (cutS [200] [] body)
sym_walk w172 := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 172
  (cutS [200] [] body)
sym_walk w172l := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 172
  (cutS [200] [] loop)
sym_walk w191 := run code jumpTargets [] 191
  (cutS [200] [] body)
sym_walk w196 := run code jumpTargets [] 196
  (cutS [200] [] body)
sym_walk w40 := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 40
  (cutS [200, 1] [1] body [(.bin .add .W64 (.reg .r14) (.reg .rsi), 1, 0)])
sym_walk w59 := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 59
  (cutS [200, 1] [1] (body ++ [(.r14, .ptr 1 0)]))
sym_walk w88 := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 88
  (cutS [200] [] loop)
sym_walk w93 := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 93
  (cutS [200] [] loop)
sym_walk w109 := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 109
  (cutS [200] [] loop)
sym_walk w114 := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 114
  (cutS [200] [] loop)
sym_walk w140 := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 140
  (cutS [200] [] body)
sym_walk w147 := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 147
  (cutS [200] [] loop)
sym_walk w175 := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 175
  (cutS [200] [] loop)
sym_walk w180 := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 180
  (cutS [200] [] loop)
sym_walk w150 := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 150
  (cutS [200, 1] [1] (loop ++ [(.r14, .ptr 1 0)]))
sym_walk w159 := run code jumpTargets [32, 40, 56, 59, 61, 69, 72, 79, 88, 103, 109, 128, 140, 147, 150, 159, 172, 175, 191, 196] 159
  (cutS [200, 2] [1] (loop ++ [(.r14, .ptr 1 0)]))

end

end ProverAsm.Runtime.Topo.PathBack.AsPath
