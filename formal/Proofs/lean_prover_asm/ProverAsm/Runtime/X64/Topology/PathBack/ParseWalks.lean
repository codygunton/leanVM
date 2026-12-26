module

public import ProverAsm.Runtime.X64.Topology.PathBack.Frame
public meta import ProverAsm.Runtime.X64.Topology.PathBack.Frame
public import Bridge.ProverX64V3Clmul.Code.Runtime.PathParseBack
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.PathParseBack
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Components::parse_next_component_back`: the walks

Region `0` is the frame, 8 bytes below the entry's RSP and the return address; the others change from walk to walk:
the result, `self`, one or two bytes of the path. The cuts, by directive: `9` after the root byte, `64` and `81` the
test of a first `.` in a path of one and of more bytes, `27` and `33` the search for the last `/` before and after its
bound check, `43` the component found, `51` and `68` its tag for two bytes and for one, `88` and `93` the two failed
slice checks, which no run reaches.
-/

namespace ProverAsm.Runtime.Topo.PathBack.Parse

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime.PathParseBack

set_option Elab.async false

@[expose] public section

/-- The callee-saved registers the function never uses. -/
def kp : List Reg64 := [.rbx, .r12, .r13, .r14, .r15]

/-- Where it saves the others. -/
def rs : List (Nat × Reg64) := [(0, .rbp)]

/-- `-1`. -/
abbrev ones : Nat := 18446744073709551615


sym_walk wEntry := run code jumpTargets [9] 0 (cutS [16, 32, 59] [2] [(.rsp, .ptr 0 8), (.rsi, .ptr 2 0)])
sym_walk w9 := run code jumpTargets [27, 64, 81, 88] 9 (cutS [16, 32, 59] [2] [(.rsp, .ptr 0 0), (.rsi, .ptr 2 0)])
sym_walk wa64 := run code jumpTargets [27, 88] 64
  (cutS [16, 59, 1] [1, 2] [(.rsp, .ptr 0 0), (.rsi, .ptr 1 0), (.rdx, .ptr 2 0)])
sym_walk w81 := run code jumpTargets [27, 88] 81
  (cutS [16, 59, 2] [1, 2] [(.rsp, .ptr 0 0), (.rsi, .ptr 1 0), (.rdx, .ptr 2 0)])
sym_walk w27 := run code jumpTargets [33, 43] 27 (cutS [16] [] [(.rsp, .ptr 0 0)])
sym_walk w33 := run code jumpTargets [27, 43, 93] 33 (cutS [16, 1] [1] [(.rsp, .ptr 0 0)]
  [(.bin .add .W64 (.bin .add .W64 (.reg .r8) (.reg .r10)) (.lit 18446744073709551615), 1, 0)])
sym_walk w43 := run code jumpTargets [51, 68] 43 (cutS [16, 32] [] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)])
sym_walk w51 := run code jumpTargets [] 51 (cutS [16, 32, 2] [2]
  [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0), (.rcx, .ptr 2 0)] [(.bin .add .W64 (.reg .r8) (.reg .rax), 2, 0)])
sym_walk w68 := run code jumpTargets [] 68 (cutS [16, 32, 1] [2]
  [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0), (.rcx, .ptr 2 0)] [(.bin .add .W64 (.reg .r8) (.reg .rax), 2, 0)])

end

end ProverAsm.Runtime.Topo.PathBack.Parse
