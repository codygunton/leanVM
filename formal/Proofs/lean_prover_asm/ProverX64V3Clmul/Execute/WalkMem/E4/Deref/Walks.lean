module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the walks (`Deref.States`)

`w<i>` runs from directive `i` (the entry `3387`, a cut or a call's return) to the next cuts, calls
and exits (the back edge `5720`, the error exit `7658`, the panics).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

set_option Elab.async false

sym_walk w3387 := run code jt [3410] 3387 sNone
sym_walk w3401 := run code jt [3410, 7065] 3401 sNone
sym_walk w3410 := run code jt [3445, 3451, 8083] 3410 s3410
sym_walk w3445 := run code jt [3451] 3445 s3445
sym_walk w3451 := run code jt [3470, 8279] 3451 sNone
sym_walk w3470 := run code jt [3479, 3634, 8291] 3470 (sTag .rsi .r12)
sym_walk w3479 := run code jt [3479, 3634, 3643, 4733] 3479 (sSlot .rcx .r12)
sym_walk w3634 := run code jt [] 3634 sNone
sym_walk w3640 := run code jt [3643, 4733] 3640 sNone
sym_walk w3643 := run code jt [4733, 4842, 4854] 3643 sNone
sym_walk w4733 := run code jt [4766, 4782] 4733 sNone
sym_walk w4742 := run code jt [4766, 4782] 4742 sNone
sym_walk w4766 := run code jt [4742] 4766 sProd
sym_walk w4782 := run code jt [4809, 8340] 4782 sProd
sym_walk w4809 := run code jt [4818, 4829, 8291] 4809 (sTag .rdi .r12)
sym_walk w4818 := run code jt [4818, 4829, 4837, 7833] 4818 (sSlot .rcx .r12)
sym_walk w4829 := run code jt [] 4829 sNone
sym_walk w4834 := run code jt [4837, 7833] 4834 sNone
sym_walk w4837 := run code jt [4842, 4854] 4837 sNone
sym_walk w4842 := run code jt [] 4842 sNone
sym_walk w4850 := run code jt [4854, 7658] 4850 sNone
sym_walk w4854 := run code jt [4870, 4926, 5007, 5216, 8242, 8352, 8388] 4854 s4854
sym_walk w4870 := run code jt [4899, 8344] 4870 s4870
sym_walk w4899 := run code jt [4907, 5045, 8374] 4899 (sTag .r9 .rdi [(.r11, .ptr 2 0)])
sym_walk w4907 := run code jt [4907, 5045, 5053] 4907 (sSlot .rdx .rdi)
sym_walk w4926 := run code jt [4956, 8344] 4926 s4926
sym_walk w4956 := run code jt [4964, 5114, 8374] 4956 (sTag .r9 .rdi [(.r11, .ptr 2 0)])
sym_walk w4964 := run code jt [4964, 5114, 5122] 4964 (sSlot .rdx .rdi)
sym_walk w5007 := run code jt [5037, 5246] 5007 (sPut .r15)
sym_walk w5037 := run code jt [] 5037 sNone
sym_walk w5044 := run code jt [6970] 5044 sNone
sym_walk w5045 := run code jt [] 5045 sNone
sym_walk w5051 := run code jt [5053] 5051 sNone
sym_walk w5053 := run code jt [5074, 8348] 5053 s5053
sym_walk w5074 := run code jt [5107, 5262, 8083] 5074 sPutA2
sym_walk w5107 := run code jt [] 5107 sNone
sym_walk w5113 := run code jt [5182] 5113 sNone
sym_walk w5114 := run code jt [] 5114 sNone
sym_walk w5120 := run code jt [5122] 5120 sNone
sym_walk w5122 := run code jt [5143, 8348] 5122 s5053
sym_walk w5143 := run code jt [5176, 5262, 8083] 5143 sPutA2
sym_walk w5176 := run code jt [] 5176 sNone
sym_walk w5182 := run code jt [5260, 7991] 5182 sNone
sym_walk w5216 := run code jt [5246, 6963] 5216 (sPut .r13)
sym_walk w5246 := run code jt [5248] 5246 sNone
sym_walk w5248 := run code jt [5260, 7658] 5248 sNone
sym_walk w5260 := run code jt [5262] 5260 sNone
sym_walk w5262 := run code jt [5265] 5262 s5262
sym_walk w5265 := run code jt [5285, 8083] 5265 (sCell .r13)
sym_walk w5285 := run code jt [5309, 5330, 8083] 5285 (sCell .r15)
sym_walk w5309 := run code jt [] 5309 s5309
sym_walk w5314 := run code jt [5322, 8304] 5314 sNone
sym_walk w5322 := run code jt [5330] 5322 s5322
sym_walk w5330 := run code jt [5335] 5330 sNone
sym_walk w5335 := run code jt [5340] 5335 s5335
sym_walk w5340 := run code jt [5720] 5340 s5340
sym_walk w6715 := run code jt [3410] 6715 sNone
sym_walk w6757 := run code jt [5265] 6757 sNone
sym_walk w6763 := run code jt [5285] 6763 sNone
sym_walk w6776 := run code jt [5107, 5262, 7935] 6776 sNone
sym_walk w6797 := run code jt [5176, 5262, 7935] 6797 sNone
sym_walk w6817 := run code jt [4870, 8352] 6817 sNone
sym_walk w6827 := run code jt [4926, 8352] 6827 sNone
sym_walk w6837 := run code jt [5074] 6837 sNone
sym_walk w6843 := run code jt [5143] 6843 sNone
sym_walk w6869 := run code jt [5037, 5246, 6925] 6869 sNone
sym_walk w6914 := run code jt [5246, 6925, 6963] 6914 sNone
sym_walk w6925 := run code jt [5248] 6925 sNone
sym_walk w6938 := run code jt [5007, 8388] 6938 sNone
sym_walk w6950 := run code jt [5216, 8388] 6950 sNone
sym_walk w6963 := run code jt [] 6963 sNone
sym_walk w6970 := run code jt [5248] 6970 sNone
sym_walk w7065 := run code jt [7658] 7065 sNone
sym_walk w7347 := run code jt [7658] 7347 s7347
sym_walk w7833 := run code jt [] 7833 sNone
sym_walk w7845 := run code jt [7658] 7845 sNone
sym_walk w7935 := run code jt [7991] 7935 sNone
sym_walk w7991 := run code jt [7658] 7991 sNone

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
