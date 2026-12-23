module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Ends.ExitWalks
public import ProverX64V3Clmul.Execute.Ends.Drop
public meta import ProverX64V3Clmul.Execute.SegWalk.Loop.Ends.ExitWalks
public meta import ProverX64V3Clmul.Execute.Ends.Drop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Segment>`'s error exit: its walks (x86-64)

From `.LBB520_1616` (10251) the error exit frees the run's taken parts, all from the loop's frame:

- six groups, one per table of the frame's `RowSet`, the last first (group `g` the table `5 - g`,
  at `rowsOff (5 - g)`): the head (`H g`) loads the chunks' pointer (RBX) and count (R14) and skips
  the loop if there are none, else R12 eight past the first chunk's header; the loop's body
  (`H g + 12`) frees a chunk's buffer through R15 (`free`'s address, `callq *%r15`) if its capacity
  is not `0`, returning to `H g + 18`, which jumps to the step (`H g + 8`: R12 by 24, R14 down);
  then the outer `Vec`'s buffer is freed (`H g + 19`, through `free`'s GOT slot), if its capacity is
  not `0`; on to the next group (`H g + 25`);
- the profile (`None`: no free), the bytecode counts and the taken streams (10401, 10409, 10415);
- the epilogue at 10421 (`.LBB520_1664`): the saved registers popped, `ret`.

Region 0 is the frame (as the write-back's), region 1 `free`'s GOT slot, region 2 (in the loop's
body) a chunk's header. Each walk's leaves are checked against shapes (`meets`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.Ends (LSpec meets cZ cT cDec)

@[expose] public section

/-- **An exit's symbolic state** (`Ends.exitS`): the frame and `free`'s GOT slot, RSP `R`
(`.ptr 0 8`). -/
abbrev errS : SState := Ends.exitS exFrameBytes

/-- **At a chunks' loop's body** (`Ends.exitChunkS`): also a chunk's header (16 bytes: capacity,
pointer) at `R12 - 8`. -/
abbrev chunkS : SState := Ends.exitChunkS exFrameBytes .r12

/-- Group `g`'s head. -/
def errH (g : Nat) : Nat := 10251 + 25 * g

/-- Group `g`'s step. -/
def errI (g : Nat) : Nat := errH g + 8

/-- Group `g`'s loop body. -/
def errB (g : Nat) : Nat := errH g + 12

/-- Group `g`'s return from a chunk's free. -/
def errR (g : Nat) : Nat := errH g + 18

/-- Group `g`'s outer free. -/
def errO (g : Nat) : Nat := errH g + 19

/-- Group `g`'s successor (the next group's head, or the profile's free at 10401). -/
def errN (g : Nat) : Nat := errH g + 25

/-- The frame offset of group `g`'s table (`rowsOff (5 - g)`), as region 0's (`+ 8`). -/
def errSlot (g : Nat) : Nat := [1424, 1280, 1248, 1216, 1184, 1152].getD g 0 + 8

/-- The head's shapes: no chunks, on to the outer free; else the loop, R12 eight past the first
chunk's header; RBX the chunks' pointer, R14 their count. Every shape of a group keeps R15
(`free`'s address, which the body calls through). -/
def headSp (g : Nat) : List LSpec :=
  let o := errSlot g
  let rs : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .load 0 (o + 8) 8), (.r15, .reg .r15)]
  [⟨[(cT (.load 0 (o + 16) 8), true)], .at (errO g), [], rs⟩,
    ⟨[(cT (.load 0 (o + 16) 8), false)], .at (errB g), [],
      rs ++ [(.r14, .load 0 (o + 16) 8), (.r12, .bin .add .W64 (.load 0 (o + 8) 8) (.lit 8))]⟩]

/-- The body's shapes: a chunk of capacity `0` (never: a chunk has `CHUNK` rows), on to the step;
or the free of its buffer through R15. -/
def bodySp (g : Nat) : List LSpec :=
  [⟨[(cZ (.load 2 0 8), true)], .at (errI g), [], [(.rsp, .ptr 0 8), (.r15, .reg .r15)]⟩,
    ⟨[(cZ (.load 2 0 8), false)], .callAt (.reg .r15) (errR g), [⟨0, 0, 8, .retAddr⟩],
      [(.rsp, .ptr 0 0), (.rdi, .load 2 8 8), (.rbx, .reg .rbx), (.r14, .reg .r14),
        (.r12, .ptr 2 8), (.r15, .reg .r15)]⟩]

/-- The return's shape: on to the step, the loop's registers kept. -/
def retSp (g : Nat) : List LSpec :=
  [⟨[], .at (errI g), [], [(.rsp, .ptr 0 8), (.r15, .reg .r15), (.rbx, .reg .rbx), (.r14, .reg .r14),
    (.r12, .reg .r12)]⟩]

/-- The step's shapes: the last chunk, on to the outer free; else the next one. -/
def incSp (g : Nat) : List LSpec :=
  let rs : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .reg .rbx),
    (.r14, .bin .sub .W64 (.reg .r14) (.lit 1)), (.r12, .bin .add .W64 (.lit 24) (.reg .r12)),
    (.r15, .reg .r15)]
  [⟨[(cDec, true)], .at (errO g), [], rs⟩, ⟨[(cDec, false)], .at (errB g), [], rs⟩]

/-- The outer free's shapes: capacity `0`, on; else the free of the buffer at RBX. -/
def outerSp (g : Nat) : List LSpec :=
  [⟨[(cZ (.load 0 (errSlot g) 8), true)], .at (errN g), [], [(.rsp, .ptr 0 8), (.r15, .reg .r15)]⟩,
    ⟨[(cZ (.load 0 (errSlot g) 8), false)], .callAt (.load 1 0 8) (errN g),
      [⟨0, 0, 8, .retAddr⟩], [(.rsp, .ptr 0 0), (.rdi, .reg .rbx), (.r15, .reg .r15)]⟩]

/-- **Group `g`'s walks**, their leaves of the shapes. -/
structure GroupWalks (g : Nat) : Prop where
  head : ∃ lv, run SegmentsSegment.code exJt [errB g, errO g] (errH g) errS = some lv ∧
    meets lv (headSp g) = true
  body : ∃ lv, run SegmentsSegment.code exJt [errI g, errO g] (errB g) chunkS = some lv ∧
    meets lv (bodySp g) = true
  ret : ∃ lv, run SegmentsSegment.code exJt [errI g] (errR g) errS = some lv ∧
    meets lv (retSp g) = true
  inc : ∃ lv, run SegmentsSegment.code exJt [errB g, errO g] (errI g) errS = some lv ∧
    meets lv (incSp g) = true
  outer : ∃ lv, run SegmentsSegment.code exJt [errN g] (errO g) errS = some lv ∧
    meets lv (outerSp g) = true

/-- The profile's test (`cap - 1 > 2 ^ 64 - 3`, unsigned: the niche `None` frees nothing). -/
def cProf : SBool :=
  (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 0 1128 8) (.lit 1)) (.lit 18446744073709551613)).not.and
    (SBool.cmp .eq .W64 (.bin .sub .W64 (.load 0 1128 8) (.lit 1)) (.lit 18446744073709551613)).not

/-- The tail's shapes: the profile (10401), the counts (10409), the streams (10415). -/
def profSp : List LSpec :=
  [⟨[(cProf, true)], .at 10409, [], [(.rsp, .ptr 0 8)]⟩,
    ⟨[(cProf, false)], .callAt (.load 1 0 8) 10409, [⟨0, 0, 8, .retAddr⟩], [(.rsp, .ptr 0 0)]⟩]

def countsSp : List LSpec :=
  [⟨[(cZ (.load 0 1344 8), true)], .at 10415, [], [(.rsp, .ptr 0 8)]⟩,
    ⟨[(cZ (.load 0 1344 8), false)], .callAt (.load 1 0 8) 10415, [⟨0, 0, 8, .retAddr⟩],
      [(.rsp, .ptr 0 0), (.rdi, .load 0 1120 8)]⟩]

def streamsSp : List LSpec :=
  [⟨[(cZ (.load 0 1352 8), true)], .at 10421, [], [(.rsp, .ptr 0 8)]⟩,
    ⟨[(cZ (.load 0 1352 8), false)], .callAt (.load 1 0 8) 10421, [⟨0, 0, 8, .retAddr⟩],
      [(.rsp, .ptr 0 0), (.rdi, .load 0 832 8)]⟩]

/-- The epilogue's shape: nothing written; the saved registers popped, RSP past the return
address, `ret`. -/
def epiSp : List LSpec :=
  [⟨[], .ret (.load 0 2800 8), [], [(.rbx, .load 0 2752 8), (.r12, .load 0 2760 8),
    (.r13, .load 0 2768 8), (.r14, .load 0 2776 8), (.r15, .load 0 2784 8), (.rbp, .load 0 2792 8),
    (.rsp, .ptr 0 2808)]⟩]

end

set_option Elab.async false

sym_walk wErrH0 := run SegmentsSegment.code exJt [10263, 10270] 10251 errS
sym_walk wErrB0 := run SegmentsSegment.code exJt [10259, 10270] 10263 chunkS
sym_walk wErrR0 := run SegmentsSegment.code exJt [10259] 10269 errS
sym_walk wErrI0 := run SegmentsSegment.code exJt [10263, 10270] 10259 errS
sym_walk wErrO0 := run SegmentsSegment.code exJt [10276] 10270 errS
sym_walk wErrH1 := run SegmentsSegment.code exJt [10288, 10295] 10276 errS
sym_walk wErrB1 := run SegmentsSegment.code exJt [10284, 10295] 10288 chunkS
sym_walk wErrR1 := run SegmentsSegment.code exJt [10284] 10294 errS
sym_walk wErrI1 := run SegmentsSegment.code exJt [10288, 10295] 10284 errS
sym_walk wErrO1 := run SegmentsSegment.code exJt [10301] 10295 errS
sym_walk wErrH2 := run SegmentsSegment.code exJt [10313, 10320] 10301 errS
sym_walk wErrB2 := run SegmentsSegment.code exJt [10309, 10320] 10313 chunkS
sym_walk wErrR2 := run SegmentsSegment.code exJt [10309] 10319 errS
sym_walk wErrI2 := run SegmentsSegment.code exJt [10313, 10320] 10309 errS
sym_walk wErrO2 := run SegmentsSegment.code exJt [10326] 10320 errS
sym_walk wErrH3 := run SegmentsSegment.code exJt [10338, 10345] 10326 errS
sym_walk wErrB3 := run SegmentsSegment.code exJt [10334, 10345] 10338 chunkS
sym_walk wErrR3 := run SegmentsSegment.code exJt [10334] 10344 errS
sym_walk wErrI3 := run SegmentsSegment.code exJt [10338, 10345] 10334 errS
sym_walk wErrO3 := run SegmentsSegment.code exJt [10351] 10345 errS
sym_walk wErrH4 := run SegmentsSegment.code exJt [10363, 10370] 10351 errS
sym_walk wErrB4 := run SegmentsSegment.code exJt [10359, 10370] 10363 chunkS
sym_walk wErrR4 := run SegmentsSegment.code exJt [10359] 10369 errS
sym_walk wErrI4 := run SegmentsSegment.code exJt [10363, 10370] 10359 errS
sym_walk wErrO4 := run SegmentsSegment.code exJt [10376] 10370 errS
sym_walk wErrH5 := run SegmentsSegment.code exJt [10388, 10395] 10376 errS
sym_walk wErrB5 := run SegmentsSegment.code exJt [10384, 10395] 10388 chunkS
sym_walk wErrR5 := run SegmentsSegment.code exJt [10384] 10394 errS
sym_walk wErrI5 := run SegmentsSegment.code exJt [10388, 10395] 10384 errS
sym_walk wErrO5 := run SegmentsSegment.code exJt [10401] 10395 errS
sym_walk wErrProf := run SegmentsSegment.code exJt [10409] 10401 errS
sym_walk wErrCnt := run SegmentsSegment.code exJt [10415] 10409 errS
sym_walk wErrStr := run SegmentsSegment.code exJt [10421] 10415 errS
sym_walk wErrEpi := run SegmentsSegment.code exJt [] 10421 errS

public section

theorem groupWalks0 : GroupWalks 0 :=
  ⟨⟨_, wErrH0, by decide +kernel⟩, ⟨_, wErrB0, by decide +kernel⟩, ⟨_, wErrR0, by decide +kernel⟩,
    ⟨_, wErrI0, by decide +kernel⟩, ⟨_, wErrO0, by decide +kernel⟩⟩

theorem groupWalks1 : GroupWalks 1 :=
  ⟨⟨_, wErrH1, by decide +kernel⟩, ⟨_, wErrB1, by decide +kernel⟩, ⟨_, wErrR1, by decide +kernel⟩,
    ⟨_, wErrI1, by decide +kernel⟩, ⟨_, wErrO1, by decide +kernel⟩⟩

theorem groupWalks2 : GroupWalks 2 :=
  ⟨⟨_, wErrH2, by decide +kernel⟩, ⟨_, wErrB2, by decide +kernel⟩, ⟨_, wErrR2, by decide +kernel⟩,
    ⟨_, wErrI2, by decide +kernel⟩, ⟨_, wErrO2, by decide +kernel⟩⟩

theorem groupWalks3 : GroupWalks 3 :=
  ⟨⟨_, wErrH3, by decide +kernel⟩, ⟨_, wErrB3, by decide +kernel⟩, ⟨_, wErrR3, by decide +kernel⟩,
    ⟨_, wErrI3, by decide +kernel⟩, ⟨_, wErrO3, by decide +kernel⟩⟩

theorem groupWalks4 : GroupWalks 4 :=
  ⟨⟨_, wErrH4, by decide +kernel⟩, ⟨_, wErrB4, by decide +kernel⟩, ⟨_, wErrR4, by decide +kernel⟩,
    ⟨_, wErrI4, by decide +kernel⟩, ⟨_, wErrO4, by decide +kernel⟩⟩

theorem groupWalks5 : GroupWalks 5 :=
  ⟨⟨_, wErrH5, by decide +kernel⟩, ⟨_, wErrB5, by decide +kernel⟩, ⟨_, wErrR5, by decide +kernel⟩,
    ⟨_, wErrI5, by decide +kernel⟩, ⟨_, wErrO5, by decide +kernel⟩⟩

/-- **The six groups' walks.** -/
theorem groupWalks : ∀ g < 6, GroupWalks g
  | 0, _ => groupWalks0
  | 1, _ => groupWalks1
  | 2, _ => groupWalks2
  | 3, _ => groupWalks3
  | 4, _ => groupWalks4
  | 5, _ => groupWalks5

theorem profWalk : ∃ lv, run SegmentsSegment.code exJt [10409] 10401 errS = some lv ∧
    meets lv profSp = true := ⟨_, wErrProf, by decide +kernel⟩

theorem countsWalk : ∃ lv, run SegmentsSegment.code exJt [10415] 10409 errS = some lv ∧
    meets lv countsSp = true := ⟨_, wErrCnt, by decide +kernel⟩

theorem streamsWalk : ∃ lv, run SegmentsSegment.code exJt [10421] 10415 errS = some lv ∧
    meets lv streamsSp = true := ⟨_, wErrStr, by decide +kernel⟩

theorem epiWalk : ∃ lv, run SegmentsSegment.code exJt [] 10421 errS = some lv ∧
    meets lv epiSp = true := ⟨_, wErrEpi, by decide +kernel⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
