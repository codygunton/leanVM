module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.States
public meta import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.States
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `KECCAK` handler before its inlined `keccak_f` (x86-64): the walks

The handler's walks from its entry (3497) to the inlined `keccak_f` (4237), `States.lean`'s table:

- `wEnt`: the entry to the cells' loop (3555);
- `wC0` to `wC16`: cell `c`'s iteration (RBX `4 c`), to the next (3555; the last to 3730), or
  `ExecError::new` for `OutOfMemory` (fault at `1024(%rsp)` into `464`, back at 3570; fault at
  `464` into `752`, back at 3585); `wE1r`, `wE2r` the error's copy and the exit (7658);
- `w623`: `out` and `place`'s byte spilled, to the reads' loop (3736);
- read `c` (R15 `4 c`): the ensure (`wU0`, `wU16`, `Mem::grow` `wG`, `wGr`), the store (`wS0`; the
  `counts` maximum is a branch, `ja .LBB484_628`, so the store walk has two leaves for each case),
  `grow_one` (`wO`), the push (`wP`), the top limb's test (`wK0`, `wK16`: on to the next read, to
  `keccak_input`, or `KeccakInput` at 7030, `wKe`, `wKer`);
- `wIn`: `keccak_input`'s call; `wInR`: its result, `Err` (`{closure#20}`, `wInE`) or the push on
  `keccak_steps` (`grow_one` `wLg` first if full), `wLp` to 4237.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Pre

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (entryOf cellOf)

set_option Elab.async false

/-- Read `c`'s store walk (`3740`): region `5` the page's entry, `6` the cell (EBX). -/
@[expose] public def sStoreAt (c : Nat) : SState :=
  handlerS [8, 32] [5] [(.r15, .lit (4 * c)), (.r14, .lit (272 - 16 * c)), (.r13, .ptr 2 0)] []
    [(entryOf (.un .trunc .W32 (.reg .rbx)), 5, 0), (cellOf 5 (.reg .rbx), 6, 0)] []
    [alignFactAt 0 120 16]

/-- The push's slot: the unwritten reads' pointer (the `Mem`'s `32`) plus `4` RBP. -/
@[expose] public def pushAK : Sym := .bin .add .W64 (.load 2 32 8) (.bin .mul .W64 (.reg .rbp) (.lit 4))

/-- At the push (`3773`): region `5` the slot, R13 the `Mem`. -/
@[expose] public def sPushK : SState := handlerS [4] [] [(.r13, .ptr 2 0)] [] [(pushAK, 5, 0)]

/-- After a read (`3779`), R15 `4 c`, R14 `272 - 16 c`. -/
@[expose] public def sAfterAt (c : Nat) : SState :=
  handlerS [] [] [(.r15, .lit (4 * c)), (.r14, .lit (272 - 16 * c)), (.r13, .ptr 2 0)] [] [] []
    [alignFactAt 0 120 16]

/-- The new lanes' element: the `Vec`'s pointer (its `8`) plus `200` RBX. -/
@[expose] public def laneElA : Sym := .bin .add .W64 (.load 4 8 8) (.bin .mul .W64 (.reg .rbx) (.lit 200))

@[expose] public def sLanePush : SState := handlerS [200] [] [] [] [(laneElA, 5, 0)]

sym_walk wEnt := run code jt [3555] 3497 sEnt
sym_walk wC0 := run code jt [3555, 3730] 3555 (sCellAt 0)
sym_walk wC1 := run code jt [3555, 3730] 3555 (sCellAt 1)
sym_walk wC2 := run code jt [3555, 3730] 3555 (sCellAt 2)
sym_walk wC3 := run code jt [3555, 3730] 3555 (sCellAt 3)
sym_walk wC4 := run code jt [3555, 3730] 3555 (sCellAt 4)
sym_walk wC5 := run code jt [3555, 3730] 3555 (sCellAt 5)
sym_walk wC6 := run code jt [3555, 3730] 3555 (sCellAt 6)
sym_walk wC7 := run code jt [3555, 3730] 3555 (sCellAt 7)
sym_walk wC8 := run code jt [3555, 3730] 3555 (sCellAt 8)
sym_walk wC9 := run code jt [3555, 3730] 3555 (sCellAt 9)
sym_walk wC10 := run code jt [3555, 3730] 3555 (sCellAt 10)
sym_walk wC11 := run code jt [3555, 3730] 3555 (sCellAt 11)
sym_walk wC12 := run code jt [3555, 3730] 3555 (sCellAt 12)
sym_walk wC13 := run code jt [3555, 3730] 3555 (sCellAt 13)
sym_walk wC14 := run code jt [3555, 3730] 3555 (sCellAt 14)
sym_walk wC15 := run code jt [3555, 3730] 3555 (sCellAt 15)
sym_walk wC16 := run code jt [3555, 3730] 3555 (sCellAt 16)
sym_walk wE1r := run code jt [7658, 3574] 3570 sNone
sym_walk wE2r := run code jt [7658, 3550] 3585 sNone
sym_walk w623 := run code jt [3736] 3730 sNone
sym_walk wU0 := run code jt [3740, 3789] 3736 (sReadAt 0)
sym_walk wU16 := run code jt [3740, 3789] 3736 (sReadAt 16)
sym_walk wG := run code jt [] 3789 sNone
sym_walk wGr := run code jt [3740] 3794 sNone
sym_walk wS0 := run code jt [3779, 3773, 3770, 8083] 3740 (sStoreAt 0)
sym_walk wO := run code jt [] 3770 sNone
sym_walk wP := run code jt [3779] 3773 sPushK
sym_walk wK0 := run code jt [3736, 4151, 7030] 3779 (sAfterAt 0)
sym_walk wK16 := run code jt [3736, 4151, 7030] 3779 (sAfterAt 16)
sym_walk wKe := run code jt [] 7030 sNone
sym_walk wKer := run code jt [7658] 7039 sNone
sym_walk wIn := run code jt [] 4151 sNone
sym_walk wInR := run code jt [7916, 4214, 4217] 4165 sNone
sym_walk wInE := run code jt [] 7916 sNone
sym_walk wLg := run code jt [] 4214 sNone
sym_walk wLp := run code jt [4237] 4217 sLanePush



end ProverX64V3Clmul.Execute.WalkMem.E5.Pre
