module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.States
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.WalkLog
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.States
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.WalkLog
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Jump` handler (x86-64): the jump's walks

From 4053 (`c` nonzero, the row pushed), `GPow::log_below` twice, inlined:

| walk | from | what |
|---|---|---|
| `jA` | 4053 | `d`'s (RBP) home slot in the g-power index, its bounds check (8375), the tag byte (4070) |
| `jT1`, `jL1` | 4070, 4079 | the tag bit, then the slots: a miss (4090), `d` found (5833), the next slot |
| `jE1` | 5833 | `d`'s exponent in EBX, below the program's size (4098) or not (`NotAGPower`, 7872) |
| `jM1`, `jR1` | 4090, 4095 | `GPow::log_miss(g, d, size)`, then its `Some` (4098) or `None` (7872) |
| `jB` | 4098 | `f`'s (`128(%rsp)`) home slot, its bounds check (8284), the tag byte (4114) |
| `jT2`, `jL2` | 4114, 4122 | the tag bit, then the slots: a miss (4133), `f` found (5842), the next slot |
| `jE2` | 5842 | `f`'s exponent at `92(%rsp)` (the new `fp`), on to 4141 |
| `jM2`, `jR2` | 4133, 4139 | `GPow::log_miss(g, f, MAX_CELLS)`, its result's value at `92(%rsp)` |
| `jH` | 4141 | `Some`: the loop's head 126 (EDI the new pc, RCX the steps one more); `None`: 7885 |
| `jN1`, `jN2` | 7872, 7885 | `ExecError::new` for `NotAGPower` (`d`, `f`), then (`jN1r`, `jN2r`) the error exit |
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (sTag sSlot errRetS)

set_option Elab.async false

sym_walk jA := run code jt [4070, 8375] 4053 sNone
sym_walk jT1 := run code jt [4090, 8296, 4079] 4070 (sTag .rdi .r12)
sym_walk jL1 := run code jt [4090, 5833, 4079] 4079 (sSlot .rcx .r12)
sym_walk jE1 := run code jt [4098, 7872] 5833 (sSlot .rcx .r12)
sym_walk jM1 := run code jt [] 4090 sNone
sym_walk jR1 := run code jt [4098, 7872] 4095 sNone
sym_walk jB := run code jt [4114, 8284] 4098 sNone
sym_walk jT2 := run code jt [4133, 8296, 4122] 4114 (sTag .rsi .r12 [(.rbp, .ptr 2 0)])
sym_walk jL2 := run code jt [4133, 5842, 4122] 4122 (sSlot .rcx .r12)
sym_walk jE2 := run code jt [4141] 5842 (sSlot .rcx .r12)
sym_walk jM2 := run code jt [] 4133 sNone
sym_walk jR2 := run code jt [4141] 4139 sNone
sym_walk jH := run code jt [126, 7885] 4141 sNone
sym_walk jN1 := run code jt [] 7872 sNone
sym_walk jN2 := run code jt [] 7885 sNone

#print jA.S0
#print jA.S1
#print jT1.S0
#print jT1.S2
#print jL1.S1
#print jL1.S2
#print jE1.S0
#print jM1.S0
#print jR1.S0
#print jB.S1
#print jT2.S2
#print jL2.S2
#print jE2.S0
#print jM2.S0
#print jR2.S0
#print jH.S0
#print jN1.S0
#print jN2.S0

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
