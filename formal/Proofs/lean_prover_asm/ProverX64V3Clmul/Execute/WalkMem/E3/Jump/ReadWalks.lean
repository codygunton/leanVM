module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.States
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Err
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public import ProverX64V3Clmul.Execute.WalkMem.ReadPush
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.States
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Err
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public meta import ProverX64V3Clmul.Execute.WalkMem.ReadPush
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Jump` handler (x86-64): the reads' walks

The three reads `read(fp + oc)`, `read(fp + od)`, `read(fp + of)` (`execute.rs:1365`), each
`Machine::read` inlined: the cell past `used` grows the `Mem` (`Mem::grow`, `.LBB484_988`, `_989`,
`_992`); the page's entry and the cell (`E4.Deref.sCell`, R15 the cell): the page past the table
panics (8083), else the count, state and `counts` stored; a cell not written pushed on the unwritten
reads (`RawVec<u32>::grow_one` first on a full `Vec`); then the word in `K` (its upper limbs zero),
else `ExecError::new` with `NotInK` (`.LBB484_1071`, `_1072`, `_1082`).

| read | entry | grow | store | `grow_one` | push (length) | `K` test | error |
|---|---|---|---|---|---|---|---|
| `c` (R14) | 3806 | 6740 → 6745 | 3811 | 3841 | 3844 (R13) | 3850 → 3854 | 7359 |
| `d` (EBX) | 3854 | 6746 → 6751 | 3857 | 3888 | 3891 (R14) | 3897 → 3901 | 7375 |
| `f` (`112(%rsp)`) | 3901 | 6764 → 6769 | 3905 | 3935 | 3938 (R14) | 3945 | 7470 |

The `K` test of `f` (3945) goes on to the row's push: a full last chunk (4002) or not (4023).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (sCell)

set_option Elab.async false

/-! ## The read of `c` -/

sym_walk wU1 := run code jt [3811, 6740] 3806 E2.putS0
sym_walk wG1 := run code jt [] 6740 E2.putS0
sym_walk wJ1 := run code jt [3811] 6745 E2.putS0
sym_walk wR1 := run code jt [3841, 3844, 3850, 8083] 3811 (sCell .r15)
sym_walk wO1 := run code jt [] 3841 (handlerS [] [] [] [])
sym_walk wP1 := run code jt [3850] 3844 (pushS .r13)
sym_walk wK1 := run code jt [7359, 3854] 3850 sMa

/-! ## The read of `d` -/

sym_walk wU2 := run code jt [3857, 6746] 3854 sMa
sym_walk wG2 := run code jt [] 6746 E2.putS0
sym_walk wJ2 := run code jt [3857] 6751 E2.putS0
sym_walk wR2 := run code jt [3888, 3891, 3897, 8083] 3857 (sCell .r15)
sym_walk wO2 := run code jt [] 3888 (handlerS [] [] [] [])
sym_walk wP2 := run code jt [3897] 3891 (pushS .r14)
sym_walk wK2 := run code jt [7375, 3901] 3897 sNone

/-! ## The read of `f` -/

sym_walk wU3 := run code jt [3905, 6764] 3901 sNone
sym_walk wG3 := run code jt [] 6764 E2.putS0
sym_walk wJ3 := run code jt [3905] 6769 E2.putS0
sym_walk wR3 := run code jt [3935, 3938, 3945, 8083] 3905 (sCell .r15)
sym_walk wO3 := run code jt [] 3935 (handlerS [] [] [] [])
sym_walk wP3 := run code jt [3945] 3938 (pushS .r14)
sym_walk wK3 := run code jt [7470, 4002, 4023] 3945 sNone

/-! ## `NotInK`: `ExecError::new`, then the error exit -/

sym_walk wE1 := run code jt [] 7359 sNone
sym_walk wE2 := run code jt [] 7375 sNone
sym_walk wE3 := run code jt [] 7470 sNone
sym_walk wE1r := run code jt [7658] 7374 (E4.Deref.errRetS true)
sym_walk wE2r := run code jt [7658] 7389 (E4.Deref.errRetS true)
sym_walk wE3r := run code jt [7658] 7485 (E4.Deref.errRetS true)

#print wU1.S0
#print wU2.S0
#print wU3.S0
#print wK1.S0
#print wK1.S1
#print wK2.S0
#print wK2.S1
#print wK3.S0
#print wK3.S1
#print wK3.S2
#print wR1.S0
#print wR1.S1
#print wR1.S2
#print wR2.S0
#print wR2.S1
#print wR2.S2
#print wR3.S0
#print wR3.S1
#print wR3.S2
#print wJ2.S0
#print wE2r.S0

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
