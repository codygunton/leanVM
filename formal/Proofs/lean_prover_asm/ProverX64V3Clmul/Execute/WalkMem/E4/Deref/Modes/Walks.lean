module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the modes' walks (`Modes.States`)

`w<i>` runs from directive `i` (a cut or a call's return) to the next cuts, calls and exits (the
bumps `5262`, the error exit `7658`, the panics).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

set_option Elab.async false

/-! ## The dispatch -/

sym_walk w4854 := run code jt [4870, 4926, 4981, 5190, 8352] 4854 sNone

/-! ## `Cell` -/

sym_walk w4981 := run code jt [5007, 5190, 8242, 8388] 4981 (sRead .r13)
sym_walk w5190 := run code jt [5216, 8242, 8388] 5190 (sRead .r15)
sym_walk w6938 := run code jt [5007, 8388] 6938 sNone
sym_walk w6950 := run code jt [5216, 8388] 6950 sNone
sym_walk w5007 := run code jt [5262, 7658] 5007 (sPut .r15)
sym_walk w5216 := run code jt [5262, 7658] 5216 (sPut .r13)
sym_walk w6869 := run code jt [5262, 7658] 6869 sNone
sym_walk w6914 := run code jt [5262, 7658] 6914 sNone
sym_walk w6970 := run code jt [5262, 7658] 6970 sNone
sym_walk w5260 := run code jt [5262] 5260 sNone

/-! ## `Pc` -/

sym_walk w6817 := run code jt [4870, 8352] 6817 sNone
sym_walk w4870 := run code jt [4899, 8344] 4870 (sPowK (kLoOf (.un .trunc .W32 (.reg .r13))))
sym_walk w4899 := run code jt [4907, 5053, 8374] 4899 (sTag .r9 .rdi [(.r11, .ptr 2 0)])
sym_walk w4907 := run code jt [4907, 5053] 4907 (sSlotM .rdx .rdi)
sym_walk w5051 := run code jt [5053] 5051 sNone
sym_walk w5053 := run code jt [5074, 8348] 5053 sPowB
sym_walk w6837 := run code jt [5074] 6837 sNone
sym_walk w5074 := run code jt [5262, 8083] 5074 sPutA2
sym_walk w6776 := run code jt [5262, 7658] 6776 sNone
sym_walk w5113 := run code jt [5262, 7658] 5113 sNone

/-! ## `Fp` -/

sym_walk w6827 := run code jt [4926, 8352] 6827 sNone
sym_walk w4926 := run code jt [4956, 8344] 4926 (sPowK (kLoOf (.load 0 56 8)))
sym_walk w4956 := run code jt [4964, 5122, 8374] 4956 (sTag .r9 .rdi [(.r11, .ptr 2 0)])
sym_walk w4964 := run code jt [4964, 5122] 4964 (sSlotM .rdx .rdi)
sym_walk w5120 := run code jt [5122] 5120 sNone
sym_walk w5122 := run code jt [5143, 8348] 5122 sPowB
sym_walk w6843 := run code jt [5143] 6843 sNone
sym_walk w5143 := run code jt [5262, 8083] 5143 sPutA2
sym_walk w6797 := run code jt [5262, 7658] 6797 sNone
sym_walk w5182 := run code jt [5262, 7658] 5182 sNone

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
