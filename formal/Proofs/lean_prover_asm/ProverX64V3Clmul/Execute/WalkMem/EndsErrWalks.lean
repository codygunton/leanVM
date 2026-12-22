module

public import ProverX64V3Clmul.Execute.WalkMem.EndsDrop
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.EndsDrop
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s error exit: its walks (x86-64)

From `.LBB484_1099` (7658) the error exit frees the run's taken parts, all from the loop's frame:

- six groups, one per `Rows<_>` of the `RowSet` at `R + 1488`, the last first (group `g` the
  `Rows` `5 - g`): the head (`H g`) loads the chunks' pointer (RBX) and count (R14) and skips the
  loop if there are none; the loop's body (`B g`) frees a chunk's buffer (its header at `R15 - 8`)
  if its capacity is not `0`, returning to `B g + 6`, which steps R15 by 24 and R14 down; then the
  outer `Vec`'s buffer is freed (`O g`), if its capacity is not `0`; on to the next group (`N g`);
- the profile (`None`: no free), the bytecode counts and the taken streams (7803, 7811, 7817);
- the epilogue at 7823: the saved registers popped, `ret`.

Each walk's leaves are checked against shapes (`meets`): the conditions, the stop, the writes and
the registers a proof reads. `groupWalks g` bundles group `g`'s four.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- Group `g`'s head. -/
def errH (g : Nat) : Nat := [7658, 7683, 7707, 7731, 7755, 7779].getD g 0

/-- Group `g`'s loop body. -/
def errB (g : Nat) : Nat := [7670, 7694, 7718, 7742, 7766, 7790].getD g 0

/-- Group `g`'s outer free. -/
def errO (g : Nat) : Nat := [7677, 7701, 7725, 7749, 7773, 7797].getD g 0

/-- Group `g`'s successor (the next group's head, or the counts' frees at 7803). -/
def errN (g : Nat) : Nat := [7683, 7707, 7731, 7755, 7779, 7803].getD g 0

/-- The frame slot of group `g`'s `Rows` (`R + 1488 + 32 (5 - g)`). -/
def errSlot (g : Nat) : Nat := 1488 + 32 * (5 - g)

/-- `x = 0`, as `cmp $0, x` tests it. -/
def cZ (x : Sym) : SBool := .cmp .eq .W64 x (.lit 0)

/-- `x = 0`, as `test x, x` tests it. -/
def cT (x : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)

/-- `R14 - 1 = 0`. -/
def cDec : SBool := cZ (.bin .sub .W64 (.reg .r14) (.lit 1))

/-- The head's shapes: no chunks, on to the outer free; else the loop, R15 eight past the first
chunk's header; RBX the chunks' pointer, R14 their count. -/
def headSp (g : Nat) : List LSpec :=
  let o := errSlot g
  let rs : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .load 0 (o + 16) 8)]
  [⟨[(cT (.load 0 (o + 24) 8), true)], .at (errO g), [], rs⟩,
    ⟨[(cT (.load 0 (o + 24) 8), false)], .at (errB g), [],
      rs ++ [(.r14, .load 0 (o + 24) 8), (.r15, .bin .add .W64 (.load 0 (o + 16) 8) (.lit 8))]⟩]

/-- The body's shapes: a chunk of capacity `0` (never, a chunk has `CHUNK` rows), or the free of
its buffer. -/
def bodySp (g : Nat) : List LSpec :=
  [⟨[(cDec, true), (cZ (.load 2 0 8), true)], .at (errO g), [], []⟩,
    ⟨[(cDec, false), (cZ (.load 2 0 8), true)], .at (errB g), [], []⟩,
    ⟨[(cZ (.load 2 0 8), false)], .callAt (.load 1 0 8) (errB g + 6), [⟨0, 0, 8, .retAddr⟩],
      [(.rsp, .ptr 0 0), (.rdi, .load 2 8 8), (.rbx, .reg .rbx), (.r14, .reg .r14),
        (.r15, .ptr 2 8)]⟩]

/-- The step's shapes: the last chunk, on to the outer free; else the next one. -/
def incSp (g : Nat) : List LSpec :=
  let rs : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .reg .rbx),
    (.r14, .bin .sub .W64 (.reg .r14) (.lit 1)), (.r15, .bin .add .W64 (.lit 24) (.reg .r15))]
  [⟨[(cDec, true)], .at (errO g), [], rs⟩, ⟨[(cDec, false)], .at (errB g), [], rs⟩]

/-- The outer free's shapes: capacity `0`, on; else the free of the buffer at RBX. -/
def outerSp (g : Nat) : List LSpec :=
  [⟨[(cZ (.load 0 (errSlot g + 8) 8), true)], .at (errN g), [], [(.rsp, .ptr 0 8)]⟩,
    ⟨[(cZ (.load 0 (errSlot g + 8) 8), false)], .callAt (.load 1 0 8) (errN g),
      [⟨0, 0, 8, .retAddr⟩], [(.rsp, .ptr 0 0), (.rdi, .reg .rbx)]⟩]

/-- **Group `g`'s walks**, their leaves of the shapes. -/
structure GroupWalks (g : Nat) : Prop where
  head : ∃ lv, run ExecuteMem.code jt [errB g, errO g] (errH g) (dropS []) = some lv ∧
    meets lv (headSp g) = true
  body : ∃ lv, run ExecuteMem.code jt [errB g, errO g] (errB g) chunkS = some lv ∧
    meets lv (bodySp g) = true
  inc : ∃ lv, run ExecuteMem.code jt [errB g, errO g] (errB g + 6) (dropS []) = some lv ∧
    meets lv (incSp g) = true
  outer : ∃ lv, run ExecuteMem.code jt [errN g] (errO g) (dropS []) = some lv ∧
    meets lv (outerSp g) = true

/-- The profile's test: `cap - 1 ≥ 2 ^ 64 - 3` (unsigned): `None` (`cap = 2 ^ 63`… or the niche
`2 ^ 64 - 1` here) frees nothing. -/
def cProf : SBool :=
  (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 0 1392 8) (.lit 1)) (.lit 18446744073709551613)).not.and
    (SBool.cmp .eq .W64 (.bin .sub .W64 (.load 0 1392 8) (.lit 1)) (.lit 18446744073709551613)).not

/-- The tail's shapes: the profile (7803), the counts (7811), the streams (7817). -/
def profSp : List LSpec :=
  [⟨[(cProf, true)], .at 7811, [], [(.rsp, .ptr 0 8)]⟩,
    ⟨[(cProf, false)], .callAt (.load 1 0 8) 7811, [⟨0, 0, 8, .retAddr⟩], [(.rsp, .ptr 0 0)]⟩]

def countsSp : List LSpec :=
  [⟨[(cZ (.load 0 1440 8), true)], .at 7817, [], [(.rsp, .ptr 0 8)]⟩,
    ⟨[(cZ (.load 0 1440 8), false)], .callAt (.load 1 0 8) 7817, [⟨0, 0, 8, .retAddr⟩],
      [(.rsp, .ptr 0 0), (.rdi, .load 0 1384 8)]⟩]

def streamsSp : List LSpec :=
  [⟨[(cZ (.load 0 1448 8), true)], .at 7823, [], [(.rsp, .ptr 0 8)]⟩,
    ⟨[(cZ (.load 0 1448 8), false)], .callAt (.load 1 0 8) 7823, [⟨0, 0, 8, .retAddr⟩],
      [(.rsp, .ptr 0 0), (.rdi, .load 0 1280 8)]⟩]

/-- The epilogue's shape: nothing written; the saved registers popped, RSP past the return
address, `ret`. -/
def epiSp : List LSpec :=
  [⟨[], .ret (.load 0 2688 8), [], [(.rbx, .load 0 2640 8), (.r12, .load 0 2648 8),
    (.r13, .load 0 2656 8), (.r14, .load 0 2664 8), (.r15, .load 0 2672 8), (.rbp, .load 0 2680 8),
    (.rsp, .ptr 0 2696)]⟩]

end

set_option Elab.async false

sym_walk wErrH0 := run ExecuteMem.code jt [7670, 7677] 7658 (dropS [])
sym_walk wErrB0 := run ExecuteMem.code jt [7670, 7677] 7670 chunkS
sym_walk wErrI0 := run ExecuteMem.code jt [7670, 7677] 7676 (dropS [])
sym_walk wErrO0 := run ExecuteMem.code jt [7683] 7677 (dropS [])
sym_walk wErrH1 := run ExecuteMem.code jt [7694, 7701] 7683 (dropS [])
sym_walk wErrB1 := run ExecuteMem.code jt [7694, 7701] 7694 chunkS
sym_walk wErrI1 := run ExecuteMem.code jt [7694, 7701] 7700 (dropS [])
sym_walk wErrO1 := run ExecuteMem.code jt [7707] 7701 (dropS [])
sym_walk wErrH2 := run ExecuteMem.code jt [7718, 7725] 7707 (dropS [])
sym_walk wErrB2 := run ExecuteMem.code jt [7718, 7725] 7718 chunkS
sym_walk wErrI2 := run ExecuteMem.code jt [7718, 7725] 7724 (dropS [])
sym_walk wErrO2 := run ExecuteMem.code jt [7731] 7725 (dropS [])
sym_walk wErrH3 := run ExecuteMem.code jt [7742, 7749] 7731 (dropS [])
sym_walk wErrB3 := run ExecuteMem.code jt [7742, 7749] 7742 chunkS
sym_walk wErrI3 := run ExecuteMem.code jt [7742, 7749] 7748 (dropS [])
sym_walk wErrO3 := run ExecuteMem.code jt [7755] 7749 (dropS [])
sym_walk wErrH4 := run ExecuteMem.code jt [7766, 7773] 7755 (dropS [])
sym_walk wErrB4 := run ExecuteMem.code jt [7766, 7773] 7766 chunkS
sym_walk wErrI4 := run ExecuteMem.code jt [7766, 7773] 7772 (dropS [])
sym_walk wErrO4 := run ExecuteMem.code jt [7779] 7773 (dropS [])
sym_walk wErrH5 := run ExecuteMem.code jt [7790, 7797] 7779 (dropS [])
sym_walk wErrB5 := run ExecuteMem.code jt [7790, 7797] 7790 chunkS
sym_walk wErrI5 := run ExecuteMem.code jt [7790, 7797] 7796 (dropS [])
sym_walk wErrO5 := run ExecuteMem.code jt [7803] 7797 (dropS [])
sym_walk wErrProf := run ExecuteMem.code jt [7811] 7803 (dropS [])
sym_walk wErrCnt := run ExecuteMem.code jt [7817] 7811 (dropS [])
sym_walk wErrStr := run ExecuteMem.code jt [7823] 7817 (dropS [])
sym_walk wErrEpi := run ExecuteMem.code jt [] 7823 (dropS [])

public section

theorem groupWalks0 : GroupWalks 0 :=
  ⟨⟨_, wErrH0, by heavy_decide⟩, ⟨_, wErrB0, by heavy_decide⟩, ⟨_, wErrI0, by heavy_decide⟩,
    ⟨_, wErrO0, by heavy_decide⟩⟩

theorem groupWalks1 : GroupWalks 1 :=
  ⟨⟨_, wErrH1, by heavy_decide⟩, ⟨_, wErrB1, by heavy_decide⟩, ⟨_, wErrI1, by heavy_decide⟩,
    ⟨_, wErrO1, by heavy_decide⟩⟩

theorem groupWalks2 : GroupWalks 2 :=
  ⟨⟨_, wErrH2, by heavy_decide⟩, ⟨_, wErrB2, by heavy_decide⟩, ⟨_, wErrI2, by heavy_decide⟩,
    ⟨_, wErrO2, by heavy_decide⟩⟩

theorem groupWalks3 : GroupWalks 3 :=
  ⟨⟨_, wErrH3, by heavy_decide⟩, ⟨_, wErrB3, by heavy_decide⟩, ⟨_, wErrI3, by heavy_decide⟩,
    ⟨_, wErrO3, by heavy_decide⟩⟩

theorem groupWalks4 : GroupWalks 4 :=
  ⟨⟨_, wErrH4, by heavy_decide⟩, ⟨_, wErrB4, by heavy_decide⟩, ⟨_, wErrI4, by heavy_decide⟩,
    ⟨_, wErrO4, by heavy_decide⟩⟩

theorem groupWalks5 : GroupWalks 5 :=
  ⟨⟨_, wErrH5, by heavy_decide⟩, ⟨_, wErrB5, by heavy_decide⟩, ⟨_, wErrI5, by heavy_decide⟩,
    ⟨_, wErrO5, by heavy_decide⟩⟩

/-- **The six groups' walks.** -/
theorem groupWalks : ∀ g < 6, GroupWalks g
  | 0, _ => groupWalks0
  | 1, _ => groupWalks1
  | 2, _ => groupWalks2
  | 3, _ => groupWalks3
  | 4, _ => groupWalks4
  | 5, _ => groupWalks5

theorem profWalk : ∃ lv, run ExecuteMem.code jt [7811] 7803 (dropS []) = some lv ∧
    meets lv profSp = true := ⟨_, wErrProf, by heavy_decide⟩

theorem countsWalk : ∃ lv, run ExecuteMem.code jt [7817] 7811 (dropS []) = some lv ∧
    meets lv countsSp = true := ⟨_, wErrCnt, by heavy_decide⟩

theorem streamsWalk : ∃ lv, run ExecuteMem.code jt [7823] 7817 (dropS []) = some lv ∧
    meets lv streamsSp = true := ⟨_, wErrStr, by heavy_decide⟩

theorem epiWalk : ∃ lv, run ExecuteMem.code jt [] 7823 (dropS []) = some lv ∧
    meets lv epiSp = true := ⟨_, wErrEpi, by heavy_decide⟩

end

end ProverX64V3Clmul.Execute.WalkMem
