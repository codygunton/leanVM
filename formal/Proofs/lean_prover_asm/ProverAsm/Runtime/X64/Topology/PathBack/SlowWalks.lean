module

public import ProverAsm.Runtime.X64.Topology.PathBack.Frame
public meta import ProverAsm.Runtime.X64.Topology.PathBack.Frame
public import Bridge.ProverX64V3Clmul.Code.Runtime.OsStrBoundary
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.OsStrBoundary
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `os_str::Slice::try_check_public_boundary::slow_path`: the walks

Region `0` is the frame, 80 bytes below the entry's RSP and the return address: `from_utf8`'s result from `16`. The
cuts, by directive: `22` and `44` the returns of `from_utf8`, `27` a tail that is not UTF-8 from its first byte, `39`
the loop over the starts of a character that the boundary may cut.
-/

namespace ProverAsm.Runtime.Topo.PathBack.Slow

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime.OsStrBoundary

set_option Elab.async false

@[expose] public section

/-- The callee-saved registers the function never uses. -/
def kp : List Reg64 := [.r13]

/-- Where it saves the others. -/
def rs : List (Nat × Reg64) := [(40, .rbx), (48, .r12), (56, .r14), (64, .r15), (72, .rbp)]

/-- RSP and RBP. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72)]


sym_walk wEntry := run code jumpTargets [] 0
  (cutS [88] [] [(.rsp, .ptr 0 80)])
sym_walk w22 := run code jumpTargets [27, 39] 22
  (cutS [88] [] body)
sym_walk w27 := run code jumpTargets [27, 39] 27
  (cutS [88] [] body)
sym_walk w39 := run code jumpTargets [27, 39] 39
  (cutS [88] [] body)
sym_walk w44 := run code jumpTargets [27, 39] 44
  (cutS [88] [] body)

end

end ProverAsm.Runtime.Topo.PathBack.Slow
