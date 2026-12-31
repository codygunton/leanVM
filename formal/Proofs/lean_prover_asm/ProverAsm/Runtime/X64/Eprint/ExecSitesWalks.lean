module

public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The calls of `__eprint` in `walk::<Mem>` and `walk::<Segment>` that print `&String` and `String`: the walks

Each walk goes from the code that follows the last call before the message (or from the start of the block that builds it) to the call of `__eprint`.
Region `0` is the return address below RSP and the bytes from RSP on that the message's words are written to. The name has the function and the
assembly line of the call (`mem188271` is in `walk::<Mem>`, line 188271).
-/

namespace ProverAsm.Runtime.Eprint.ExecSites

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute

set_option Elab.async false

sym_walk w_mem186475 := run ExecuteMem.code [] [] 1204 (init [168] [(.rsp, .ptr 0 8)])
sym_walk w_mem188271 := run ExecuteMem.code [] [] 2920 (init [200] [(.rsp, .ptr 0 8)])
sym_walk w_mem188303 := run ExecuteMem.code [] [] 2950 (init [184] [(.rsp, .ptr 0 8)])
sym_walk w_mem188333 := run ExecuteMem.code [] [] 2976 (init [184] [(.rsp, .ptr 0 8)])
sym_walk w_seg212807 := run SegmentsSegment.code [] [] 1720 (init [216] [(.rsp, .ptr 0 8)])
sym_walk w_seg215099 := run SegmentsSegment.code [] [] 3891 (init [248] [(.rsp, .ptr 0 8)])
sym_walk w_seg215131 := run SegmentsSegment.code [] [] 3921 (init [232] [(.rsp, .ptr 0 8)])
sym_walk w_seg215648 := run SegmentsSegment.code [] [] 4409 (init [232] [(.rsp, .ptr 0 8)])

end ProverAsm.Runtime.Eprint.ExecSites
