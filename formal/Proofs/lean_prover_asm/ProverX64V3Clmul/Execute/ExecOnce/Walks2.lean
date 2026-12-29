module

public import ProverX64V3Clmul.Execute.ExecOnce.Cuts2
public import ProverX64V3Clmul.Execute.ExecOnce.Walks0
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainSymsPart
public meta import ProverX64V3Clmul.Execute.ExecOnce.Cuts2
public meta import ProverX64V3Clmul.Execute.ExecOnce.Jt
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd

/-!
# `execute_once` (x86-64): the walks of the hint map's loop from their cuts (`ExecOnce.Cuts2`)

Each walk's leaves, in the walker's order (run P1e, `explore-execonce-p1e.txt`):

- `wHloop` from `hloop`: `S0` `h = 0`, to `p231` (218: the buffer `8`, no chunk, `t = k = 0`);
  `S1` `h ≠ 0`, to `grp0`;
- `wGrp0` from `grp0`: `S0` to `item`, the mask `NOT` of the first group's top bits;
- `wItem` from `item`: `S0` a slot left, to `bkt`; `S1` none, to `grp`;
- `wGrp` from `grp`: `S0` an empty group, to `grp`; `S1` a group with a full slot, to `bkt`;
- `wBkt` from `bkt`: `pc ≥ n`, to the bounds panic's block (3377, dead: `pcLt`), and on to `put`,
  one state (`S0`: the walk stops at both cuts right after `cmp`/`jbe`); `t = capacity`, `grow_one`
  (`S1`, dead: `t < h = capacity`);
- `wPut` from `put`: `S0` an item left, to `item`; `S1` none and no chunk, to `p231` (dead: `t ≥ 1`;
  taken as an edge anyway); `S2` `malloc(56 ⌈t / 1024⌉)`;
- `wMr2` from `mr2`: `S0` null, `handle_error` (an allocation failure's stop); `S1` to `p231`.

`sym_walk` names each distinct state once (`w.S0`, `w.S1`, ... in the leaves' order): `wItem`'s and
`wGrp`'s two leaves share one state (`S0`), their conditions alone differ.

The window ghosts: 42 the group's control bytes, 38 the bucket, 39 the event's slot, 46 `at[pc]`.
The masks are `Worker.RetainSyms`'s (`notGrpS`, `mergeGrpS`, `blsrS`), the walker's forms of the
`retain` loops' same instructions.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce
open ProverX64V3Clmul.Execute.SegRun.Worker (notGrpS mergeGrpS blsrS)

set_option Elab.async false

sym_walk wHloop := run code jt cuts2 hloop.i hloop.S
sym_walk wGrp0 := run code jt cuts2 grp0.i grp0.S
sym_walk wItem := run code jt cuts2 item.i item.S
sym_walk wGrp := run code jt cuts2 grp.i grp.S
sym_walk wBkt := run code jt cuts2 bkt.i bkt.S
sym_walk wPut := run code jt cuts2 put.i put.S
sym_walk wMr2 := run code jt cuts2 mr2.i mr2.S

public section

/-! ## The edges' ghosts -/

/-- The bucket of mask `x`'s lowest slot in the group whose data base is `b`, plus 32. -/
@[expose] def bktAt (x b : Sym) : Sym := .bin .sub .W64 b (.bin .shl .W32 (.un .ctz .W32 x) (.lit 5))

/-- The next group's data base: `R13 - 512`. -/
@[expose] def nextBaseS : Sym := addc (.var 41) 18446744073709551104

/-- `k` past the bucket: `k + len`. -/
@[expose] def kS : Sym := .bin .add .W64 (.load 10 24 8) (.var 43)

/-- The items left, one fewer. -/
@[expose] def decS : Sym := .bin .sub .W64 (.var 44) (.lit 1)

/-- `hloop` to `grp0`: the first group at the program's control bytes. -/
@[expose] def σG0 : List (Nat × Sym) := [(42, .load 2 72 8)]

/-- `hloop` to `p231`, `h = 0`. -/
@[expose] def σH0 : List (Nat × Sym) :=
  [(43, .lit 0), (45, .lit 0), (48, .lit 8), (49, .lit 0), (50, .bin .merge .W8 (.ptr 2 0) (.lit 1))]

/-- `grp0` to `item`: group 0, nothing taken. -/
@[expose] def σI0 : List (Nat × Sym) :=
  [(40, notGrpS 10), (41, .ptr 10 0), (42, .ptr 10 16), (43, .lit 0), (44, .var 33), (45, .lit 0)]

/-- `item` to `bkt`: the bucket of the mask's lowest slot, the event's slot. -/
@[expose] def σIB : List (Nat × Sym) := [(38, addc bktS 18446744073709551584), (39, evS)]

/-- `grp` to `grp`: the next group. -/
@[expose] def σGG : List (Nat × Sym) := [(41, nextBaseS), (42, .ptr 10 16)]

/-- `grp` to `bkt`: the group's mask, its lowest slot's bucket, the event's slot. -/
@[expose] def σGB : List (Nat × Sym) :=
  [(40, mergeGrpS 10), (41, nextBaseS), (42, .ptr 10 16),
    (38, addc (bktAt (mergeGrpS 10) nextBaseS) 18446744073709551584), (39, evS)]

/-- `bkt` to `put`: the new length, `pc`, `at[pc]`. -/
@[expose] def σBP : List (Nat × Sym) :=
  [(45, addc (.var 45) 1), (46, .bin .add .W64 (.var 32) (.bin .mul .W64 (.load 10 0 4) (.lit 4))),
    (47, .load 10 0 4)]

/-- `put` to `item`: the slot taken, `k + len`, one item fewer. -/
@[expose] def σPI : List (Nat × Sym) := [(40, blsrS (.var 40)), (43, kS), (44, decS)]

/-- `put` to `p231` with no chunk. -/
@[expose] def σPE : List (Nat × Sym) :=
  [(43, kS), (44, decS), (48, .lit 8), (49, .lit 0), (50, .bin .merge .W8 (.var 42) (.lit 1))]

/-- `put` to `malloc`'s return. -/
@[expose] def σPM : List (Nat × Sym) := [(43, kS), (44, decS), (49, chunksS)]

/-- A leaf's writes: the frame and the first `n` bytes of region `r`. -/
@[expose] def limW (r n : Nat) : List (Nat × Nat × Nat) := [(0, 0, frameSize), (r, 0, n)]

/-! ## The edge checks -/

theorem ok_hloop :
    edgeOk2 σH0 hloop p231 10 wHloop.S0 lim0 = true ∧
    edgeOk2 σG0 hloop grp0 10 wHloop.S1 lim0 = true := by
  decide +kernel

theorem ok_grp0 : edgeOk2 σI0 grp0 item 10 wGrp0.S0 lim0 = true := by
  decide +kernel

theorem ok_item :
    edgeOk2 σIB item bkt 10 wItem.S0 lim0 = true ∧ edgeOk2 [] item grp 10 wItem.S0 lim0 = true := by
  decide +kernel

theorem ok_grp :
    edgeOk2 σGG grp grp 10 wGrp.S0 lim0 = true ∧ edgeOk2 σGB grp bkt 10 wGrp.S0 lim0 = true := by
  decide +kernel

theorem ok_bkt : edgeOk2 σBP bkt put 11 wBkt.S0 (limW 11 32) = true := by
  decide +kernel

theorem ok_put :
    edgeOk2 σPI put item 10 wPut.S0 (limW 11 4) = true ∧
    edgeOk2 σPE put p231 10 wPut.S1 (limW 11 4) = true ∧
    callOk2 σPM [(.rax, 48)] [] put mr2 10 wPut.S2 (limW 11 4) [] [] = true := by
  decide +kernel

theorem ok_mr2 : edgeOk2 [(50, .lit 0)] mr2 p231 10 wMr2.S1 lim0 = true := by
  decide +kernel

/-! ## The leaves' conditions and values the steps read -/

/-- **The event `bkt` writes** (region 11, the event's slot): the bucket's `Vec`'s pointer and
length (its bytes `16` and `24`), `k`, `NO_MARK`. -/
theorem bkt_mem :
    (∀ i < 8, findWrite 11 (0 + i) wBkt.S0.mem = some (.load 10 16 8, i)) ∧
    (∀ i < 8, findWrite 11 (8 + i) wBkt.S0.mem = some (.load 10 24 8, i)) ∧
    (∀ i < 8, findWrite 11 (16 + i) wBkt.S0.mem = some (.var 43, i)) ∧
    (∀ i < 4, findWrite 11 (24 + i) wBkt.S0.mem = some (.lit 4294967295, i)) := by
  decide +kernel

/-- **`at[pc]` as `put` writes it** (region 11, the table's slot): the events' new length, on 32
bits, on the way back to `item` and to `malloc`. -/
theorem put_mem :
    (∀ i < 4, findWrite 11 (0 + i) wPut.S0.mem = some (.un .trunc .W32 (.var 45), i)) ∧
    (∀ i < 4, findWrite 11 (0 + i) wPut.S2.mem = some (.un .trunc .W32 (.var 45), i)) := by
  decide +kernel

/-- `malloc(56 ⌈t / 1024⌉)`'s call from `put`. -/
theorem mr2_call :
    wPut.S2.reg .rsp = some (.ptr 0 0) ∧
    wPut.S2.reg .rdi = some (.bin .mul .W64 chunksS (.lit 56)) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.ExecOnce
