module

public import ProverAsm.Runtime.X64.Topology.PathBack.Frame
public meta import ProverAsm.Runtime.X64.Topology.PathBack.Frame
public import Bridge.ProverX64V3Clmul.Code.Runtime.PathBufPop
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.PathBufPop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `PathBuf::pop`: the walks

Region `0` is the frame, 176 bytes below the entry's RSP and the return address: `next_back`'s result from `16`, the
`Components` of the path from `72`. Region `1` is the vector's length, `2` its capacity and address, or two bytes of the
path. The cuts, by directive: `13` a path that is not empty, `28`, `34` and `51` the returns of `next_back`, `as_path`
and `slow_path`, `42` the test for a boundary between two characters.
-/

namespace ProverAsm.Runtime.Topo.PathBack.Pop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime.PathBufPop

set_option Elab.async false

@[expose] public section

/-- The callee-saved registers the function never uses. -/
def kp : List Reg64 := [.r13]

/-- Where it saves the others. -/
def rs : List (Nat × Reg64) := [(136, .rbx), (144, .r12), (152, .r14), (160, .r15), (168, .rbp)]

/-- RSP and RBP. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 168)]


sym_walk wEntry := run code jumpTargets [13] 0
  (cutS [184, 8, 16] [2] [(.rsp, .ptr 0 176), (.rdi, .ptr 2 0)] [(.ptr 2 16, 1, 0)])
sym_walk w13 := run code jumpTargets [] 13
  (cutS [184, 1] [1] (body ++ [(.r14, .ptr 1 0)]))
sym_walk w28 := run code jumpTargets [] 28
  (cutS [184] [] body)
sym_walk w34 := run code jumpTargets [42] 34
  (cutS [184, 8] [] (body ++ [(.rbx, .ptr 1 (-16))]))
sym_walk w42 := run code jumpTargets [] 42
  (cutS [184, 8, 2] [2] (body ++ [(.rbx, .ptr 1 (-16))]) [(.bin .add .W64 (.bin .add .W64 (.reg .r14) (.reg .rdx)) (.lit 18446744073709551615), 2, 0),
    (.bin .add .W64 (.reg .r14) (.reg .rdx), 2, 1)])
sym_walk w51 := run code jumpTargets [] 51
  (cutS [184, 8] [] (body ++ [(.rbx, .ptr 1 (-16))]))

end

end ProverAsm.Runtime.Topo.PathBack.Pop
