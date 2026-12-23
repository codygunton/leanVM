module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.States
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit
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

/-- The entry's writes: the reads' limbs (`144(%rsp)`), the flags' words (`1344`, `1348`, `1416`),
the offsets and the flags' copy (`1888`), the counts and the cells (`2208`, `2336`). -/
@[expose] public def entLim : List (Nat × Nat × Nat) :=
  [(0, 152, 424), (0, 1352, 1360), (0, 1424, 1432), (0, 1896, 1944), (0, 2216, 2412)]

/-- The flags' word the entry writes to `1416(%rsp)`: the flags' bytes `0` to `3` (R10B, the op's
bytes `2`, `3`, R9's low byte), zero-extended. -/
@[expose] public def flagsS : Sym :=
  .un .trunc .W32 (.bin .add .W64 (.un (.bytes 0 1) .W64 (.un .trunc .W8 (.reg .r10)))
    (.bin .shl .W64 (.bin .add .W64
        (.un (.bytes 0 1) .W64 (.un .trunc .W16 (.un (.zext .W16) .W32 (.load 5 2 2))))
        (.bin .shl .W64 (.bin .add .W64
            (.un (.bytes 1 1) .W64 (.un .trunc .W16 (.un (.zext .W16) .W32 (.load 5 2 2))))
            (.bin .shl .W64 (.un (.bytes 0 1) .W64 (.un .trunc .W32 (.reg .r9))) (.lit 8)))
          (.lit 8)))
      (.lit 8)))

/-- The entry's words `(offset, bytes, value)` of region `0`: the ten offsets in `cell_parts`'
order (`m` from RBX, RBP, `tail`, `b8` from R14, `cap`, `out` and `x` from the op), the flags'
words. -/
@[expose] public def entWords : List (Nat × Nat × Sym) :=
  [(1896, 4, .un .trunc .W32 (.reg .rbx)), (1900, 4, .un .trunc .W32 (.reg .r8)),
    (1904, 4, .un .trunc .W32 (.reg .rbp)),
    (1908, 4, .un .trunc .W32 (.bin .shr .W64 (.reg .rbp) (.lit 32))),
    (1912, 4, .un .trunc .W32 (.reg .r14)),
    (1916, 4, .un .trunc .W32 (.bin .shr .W64 (.reg .r14) (.lit 32))),
    (1920, 4, .load 5 32 4), (1924, 4, .load 5 36 4), (1928, 8, .load 5 40 8),
    (1352, 4, .bin .shr .W32 (.un .trunc .W32 (.reg .r9)) (.lit 8)),
    (1356, 4, .bin .shr .W32 (.un .trunc .W32 (.reg .r9)) (.lit 16)), (1424, 8, flagsS)]

/-- **The entry's leaf** (3555): its writes in `entLim` (off the locals, `frameFree`), the words
`entWords`, the counts' 120 bytes zero (15 words); RBX `0`, R13 the `Mem`, R12 `out`, R15 the placed byte;
RSP `R`. -/
public theorem ent_leaf : writesWithin wEnt.S0 entLim = true ∧ frameFree false [5] entLim = true ∧
    entWords.all (fun w ↦ (List.range w.2.1).all fun t ↦
      decide (findWrite 0 (w.1 + t) wEnt.S0.mem = some (w.2.2, t))) = true ∧
    (List.range 15).all (fun q ↦ (List.range 8).all fun t ↦
      decide (findWrite 0 (2216 + 8 * q + t) wEnt.S0.mem = some (.lit 0, t))) = true ∧
    wEnt.S0.reg .rsp = some (.ptr 0 8) ∧ wEnt.S0.reg .rbx = some (.lit 0) ∧
    wEnt.S0.reg .r13 = some (.ptr 2 0) ∧ wEnt.S0.reg .r12 = some (.load 5 36 4) ∧
    wEnt.S0.reg .r15 = some (.bin .shr .W32 (.reg .r9) (.lit 24)) := by
  decide +kernel
/-! ## The cells' loop -/

/-- The cells' loop's cuts: the next cell (or the reads, `3730`), the two `OutOfMemory` errors. -/
@[expose] public def cellCuts : List Nat := [3555, 3730, 3565, 3580]

/-- Cell `c`'s operand's index and step (`cell_parts`' entry). -/
@[expose] public def cellOp (c : Nat) : Nat := (ProverAsm.Model.Execute.keccakCells.getD c (0, 0)).1

@[expose] public def cellStep (c : Nat) : Nat := (ProverAsm.Model.Execute.keccakCells.getD c (0, 0)).2

/-- `fp + offset`: `fp` (`48(%rsp)`) plus the offset's `u32` (`1888(%rsp)`'s entry). -/
@[expose] public def sumA (c : Nat) : Sym :=
  .bin .add .W64 (.load 0 56 8) (.load 0 (1896 + 4 * cellOp c) 4)

/-- `fp + offset + step`. -/
@[expose] public def sumB (c : Nat) : Sym :=
  if cellStep c = 0 then sumA c else .bin .add .W64 (sumA c) (.lit (cellStep c))

@[expose] public def inA (c : Nat) : SBool := .cmp .ult .W64 (sumA c) (.lit 268435456)

@[expose] public def inB (c : Nat) : SBool := .cmp .ult .W64 (sumB c) (.lit 268435456)

/-- Where cell `c`'s iteration goes on: the next cell's, or after the last the reads. -/
@[expose] public def cellNext (c : Nat) : Nat := if c = 16 then 3730 else 3555

/-- The registers the cells' loop keeps: the `Mem` (R13), `out` (R12), the placed byte (R15). -/
@[expose] public def cellKeep : List Reg64 := [.r12, .r13, .r15]

/-- **Cell `c`'s leaf on to the next**: the cell's `u32` (`sumB c`) at `2336 + 4 c`, RBX `4 c + 4`,
RSP `R`, `cellKeep` kept. -/
@[expose] public def cellLeaf0 (c : Nat) (S : SState) : Bool :=
  writesWithin S [(0, 2344 + 4 * c, 2348 + 4 * c)] &&
    frameFree false [5] [(0, 2344 + 4 * c, 2348 + 4 * c)] &&
    (List.range 4).all (fun i ↦
      decide (findWrite 0 (2344 + 4 * c + i) S.mem = some (.un .trunc .W32 (sumB c), i))) &&
    decide (S.reg .rbx = some (.lit (4 * c + 4))) && decide (S.reg .rsp = some (.ptr 0 8)) &&
    cellKeep.all (fun r ↦ decide (S.reg r = some (.reg r)))

/-- **An error's leaf** of the cells' loop: nothing written (`writesWithin`), RSP `R`, RSI the program
(`72(%rsp)`). -/
@[expose] public def cellErrLeaf (S : SState) : Bool :=
  writesWithin S [] && decide (S.reg .rsp = some (.ptr 0 8)) &&
    decide (S.reg .rsi = some (.load 0 80 8))

/-- **Cell `c`'s walk's leaves**: on (both sums below `MAX_CELLS`), `fp + offset + step` out
(3580), `fp + offset` out (3565). -/
@[expose] public def cellChk (c : Nat) : Option (List Leaf) → Bool
  | some [l0, l1, l2] =>
    decide (l0.conds = [(inB c, true), (inA c, true)]) && decide (l0.stop = .at (cellNext c)) &&
      cellLeaf0 c l0.S &&
    decide (l1.conds = [(inB c, false), (inA c, true)]) && decide (l1.stop = .at 3580) &&
      cellErrLeaf l1.S &&
    decide (l2.conds = [(inA c, false)]) && decide (l2.stop = .at 3565) && cellErrLeaf l2.S
  | _ => false

/-- The 17 iterations' walks pass `cellChk` (kernel-checked here, rule 14). -/
public theorem cells_chk : (List.range 17).all (fun c ↦
    cellChk c (run code jt cellCuts 3555 (sCellAt c))) = true := by
  decide +kernel

/-- **Cell `c`'s walk** (`c < 17`). -/
public theorem cell_walk {c : Nat} (hc : c < 17) : ∃ S0 S1 S2,
    run code jt cellCuts 3555 (sCellAt c) =
      some [⟨[(inB c, true), (inA c, true)], S0, .at (cellNext c)⟩,
        ⟨[(inB c, false), (inA c, true)], S1, .at 3580⟩, ⟨[(inA c, false)], S2, .at 3565⟩] ∧
      cellLeaf0 c S0 = true ∧ cellErrLeaf S1 = true ∧ cellErrLeaf S2 = true := by
  have h := List.all_eq_true.mp cells_chk c (List.mem_range.mpr hc)
  revert h
  generalize run code jt cellCuts 3555 (sCellAt c) = r
  intro h
  match r, h with
  | some [⟨cs0, S0, st0⟩, ⟨cs1, S1, st1⟩, ⟨cs2, S2, st2⟩], h =>
    simp only [cellChk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h0⟩, rfl⟩, rfl⟩, h1⟩, rfl⟩, rfl⟩, h2⟩ := h
    exact ⟨S0, S1, S2, rfl, h0, h1, h2⟩

sym_walk wE1 := run code jt [] 3565 sNone
sym_walk wE2 := run code jt [] 3580 sNone

/-- **The errors' calls** as `WalkMem.oom_exitAt` takes them: `ExecError::new` into `464(%rsp)`
with the fault at `1024(%rsp)` (3565), into `752(%rsp)` with the fault at `464(%rsp)` (3580); RSI
kept. -/
public theorem e1_leaf : (∀ t < 4, findWrite 0 (1024 + 8 + t) wE1.S0.mem = some (.lit 6, t)) ∧
    wE1.S0.reg .rdi = some (.ptr 0 ((464 + 8 : Nat) : Int)) ∧
    wE1.S0.reg .rcx = some (.ptr 0 ((1024 + 8 : Nat) : Int)) ∧
    wE1.S0.reg .rsi = some (.reg .rsi) ∧ wE1.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wE1.S0 [(0, 0, 8), (0, 1024 + 8, 1024 + 12)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 1024 + 8, 1024 + 12)] = true := by
  decide +kernel

public theorem e2_leaf : (∀ t < 4, findWrite 0 (464 + 8 + t) wE2.S0.mem = some (.lit 6, t)) ∧
    wE2.S0.reg .rdi = some (.ptr 0 ((752 + 8 : Nat) : Int)) ∧
    wE2.S0.reg .rcx = some (.ptr 0 ((464 + 8 : Nat) : Int)) ∧
    wE2.S0.reg .rsi = some (.reg .rsi) ∧ wE2.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wE2.S0 [(0, 0, 8), (0, 464 + 8, 464 + 12)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 464 + 8, 464 + 12)] = true := by
  decide +kernel

sym_walk wE1r := run code jt [7658, 3574] 3570 sNone
sym_walk wE2r := run code jt [7658, 3550] 3585 sNone

/-- **The errors' returns** (`exitLeafOk`: the result's copy and the error exit, or on). -/
public theorem e1r_ok : ∃ lv, run code jt [7658, 3574] 3570 (handlerS [] [] [] []) = some lv ∧
    lv.all (exitLeafOk 464 []) = true :=
  ⟨_, wE1r, by decide +kernel⟩

public theorem e2r_ok : ∃ lv, run code jt [7658, 3550] 3585 (handlerS [] [] [] []) = some lv ∧
    lv.all (exitLeafOk 752 []) = true :=
  ⟨_, wE2r, by decide +kernel⟩
sym_walk w623 := run code jt [3736] 3730 sNone

/-- **The cells done** (3730 to the reads, 3736): `out` (R12) to `2080(%rsp)`, the placed byte (R15)
to `1296(%rsp)`; R15 `0`, R14 `272`, R13 kept; RSP `R`. -/
public theorem w623_leaf : writesWithin w623.S0 [(0, 1304, 1312), (0, 2088, 2096)] = true ∧
    frameFree false [] [(0, 1304, 1312), (0, 2088, 2096)] = true ∧
    (∀ t < 8, findWrite 0 (1304 + t) w623.S0.mem = some (.reg .r15, t)) ∧
    (∀ t < 8, findWrite 0 (2088 + t) w623.S0.mem = some (.reg .r12, t)) ∧
    w623.S0.reg .rsp = some (.ptr 0 8) ∧ w623.S0.reg .r15 = some (.lit 0) ∧
    w623.S0.reg .r14 = some (.lit 272) ∧ w623.S0.reg .r13 = some (.reg .r13) := by
  decide +kernel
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
