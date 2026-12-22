module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Cuts
public meta import ProverX64V3Clmul.Execute.SegRun.Worker.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# The segment worker (x86-64): the walks from the cuts (`Worker.Cuts`)

Each walk's leaves at the next cut are checked here (`ok_*`), from the segment's head through
`Prediction::args`' call (`postArgs`). `postArgs`' walk reaches the `retain` loops' heads (`152`,
`219`) and `Prediction::own`'s call; those have no cuts yet. The entry's edge to the head is not an `edgeOk2`: the head's closures
(regions 6 to 10) are new there, and their words come from the precondition, not from the walk.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecuteRunClosure0

set_option Elab.async false

sym_walk wEnt := run code (jumpTable code) cuts 0 entry.S

sym_walk wHead := run code (jumpTable code) cuts head.i head.S

sym_walk wAlloc1 := run code (jumpTable code) cuts alloc1.i alloc1.S

sym_walk wVec1 := run code (jumpTable code) cuts vec1.i vec1.S

sym_walk wOne1 := run code (jumpTable code) cuts one1.i one1.S

sym_walk wAlloc2 := run code (jumpTable code) cuts alloc2.i alloc2.S

sym_walk wVec2 := run code (jumpTable code) cuts vec2.i vec2.S

sym_walk wOne2 := run code (jumpTable code) cuts one2.i one2.S

sym_walk wPreArgs := run code (jumpTable code) cuts preArgs.i preArgs.S

sym_walk wPostArgs := run code (jumpTable code) cuts postArgs.i postArgs.S

/-! ## The walks' leaves at the next cut -/

@[expose] public section

/-- `n = min(start(a).cursors.len(), steps.len())`, as the head computes it from the prediction. -/
def nMinS : Sym := .ite (.cmp .ult .W64 (.load 8 48 8) (.load 8 16 8)) (.load 8 48 8) (.load 8 16 8)

/-- The windows at entry `i` of the arrays at `s`, `c` and `b`: ghosts `w`, `w + 1`, `w + 2`. -/
def winσ (s c b : Sym) (w : Nat) (i : Sym) : List (Nat × Sym) :=
  [(w, .bin .add .W64 s (.bin .mul .W64 i (.lit 8))), (w + 1, .bin .add .W64 c (.bin .mul .W64 i (.lit 8))),
    (w + 2, .bin .add .W64 b (.bin .mul .W64 i (.lit 8)))]

/-- The first vector loop's offset `x` and its windows. -/
def byteσ (x : Sym) : List (Nat × Sym) :=
  [(43, x), (44, .bin .add .W64 (.var 47) x), (45, .bin .add .W64 (.var 48) x),
    (46, .bin .add .W64 (.var 41) x)]

/-- `i + 1`, the next entry. -/
def inc (j : Nat) : Sym := .bin .add .W64 (.var j) (.lit 1)

/-- The windows of the first block's loops at entry `i`. -/
def win1 (w : Nat) (i : Sym) : List (Nat × Sym) := winσ (.var 47) (.var 48) (.var 41) w i

/-- The windows of the second block's loops at entry `i`. -/
def win2 (w : Nat) (i : Sym) : List (Nat × Sym) := winσ (.var 47) (.var 48) (.var 42) w i

/-- The head's ghosts at the first `malloc`: `n`, the steps' and the cursors' pointers. -/
def σHead : List (Nat × Sym) := [(39, nMinS), (47, .load 8 40 8), (48, .load 8 8 8)]

/-- With no cursors, the blocks are the dangling `8`. -/
def σHeadNone : List (Nat × Sym) := [(39, nMinS), (41, .lit 8), (42, .lit 8)]

/-- The frame's range a leaf writes. -/
def lim0 : List (Nat × Nat × Nat) := [(0, 0, frameSize)]

/-- The frame and a loop's block window of `sz` bytes. -/
def limW (sz : Nat) : List (Nat × Nat × Nat) := [(0, 0, frameSize), (13, 0, sz)]

end

public section

theorem ok_head :
    edgeOk2 σHeadNone head preArgs 11 wHead.S3 lim0 = true ∧
    (head.dirty ++ lim0).all (covered σHeadNone [] head preArgs) = true ∧
    callOk2 σHead [(.rax, 40)] [] head alloc1 11 wHead.S4 lim0 [] [] = true ∧
    (head.dirty ++ lim0 ++ []).all (covered σHead (exOf [(.rax, 40)] []) head alloc1) = true ∧
    wHead.S4.reg .rsp = some (.ptr 0 0) ∧
    wHead.S4.reg .rdi = some (.bin .mul .W64 nMinS (.lit 8)) := by
  heavy_decide

theorem ok_alloc1 :
    edgeOk2 ((41, .var 40) :: byteσ (.lit 0)) alloc1 vec1 11 wAlloc1.S1 lim0 = true ∧
    (alloc1.dirty ++ lim0).all (covered ((41, .var 40) :: byteσ (.lit 0)) [] alloc1 vec1) = true ∧
    edgeOk2 ((41, .var 40) :: (49, .lit 0) :: winσ (.var 47) (.var 48) (.var 40) 50 (.lit 0))
      alloc1 one1 11 wAlloc1.S2 lim0 = true ∧
    (alloc1.dirty ++ lim0).all (covered ((41, .var 40) :: (49, .lit 0) ::
      winσ (.var 47) (.var 48) (.var 40) 50 (.lit 0)) [] alloc1 one1) = true := by
  heavy_decide

theorem ok_vec1 :
    edgeOk2 (byteσ (.bin .add .W64 (.lit 64) (.var 43))) vec1 vec1 11 wVec1.S0 (limW 64) = true ∧
    lim0.all (covered (byteσ (.bin .add .W64 (.lit 64) (.var 43))) [] vec1 vec1) = true ∧
    edgeOk2 ((49, nFloorS) :: win1 50 nFloorS) vec1 one1 11 wVec1.S1 (limW 64) = true ∧
    lim0.all (covered ((49, nFloorS) :: win1 50 nFloorS) [] vec1 one1) = true ∧
    callOk2 [] [(.rax, 42)] [] vec1 alloc2 11 wVec1.S2 (limW 64) [] [] = true ∧
    lim0.all (covered [] (exOf [(.rax, 42)] []) vec1 alloc2) = true ∧
    wVec1.S2.reg .rsp = some (.ptr 0 0) ∧ wVec1.S2.reg .rdi = some n8S := by
  heavy_decide

theorem ok_one1 :
    edgeOk2 ((49, inc 49) :: win1 50 (inc 49)) one1 one1 11 wOne1.S0 (limW 8) = true ∧
    lim0.all (covered ((49, inc 49) :: win1 50 (inc 49)) [] one1 one1) = true ∧
    callOk2 [] [(.rax, 42)] [] one1 alloc2 11 wOne1.S1 (limW 8) [] [] = true ∧
    lim0.all (covered [] (exOf [(.rax, 42)] []) one1 alloc2) = true ∧
    wOne1.S1.reg .rsp = some (.ptr 0 0) ∧ wOne1.S1.reg .rdi = some n8S := by
  heavy_decide

theorem ok_alloc2 :
    edgeOk2 ((53, .lit 0) :: win2 54 (.lit 0)) alloc2 vec2 11 wAlloc2.S1 lim0 = true ∧
    (alloc2.dirty ++ lim0).all (covered ((53, .lit 0) :: win2 54 (.lit 0)) [] alloc2 vec2) = true ∧
    edgeOk2 ((57, .lit 0) :: win2 58 (.lit 0)) alloc2 one2 11 wAlloc2.S2 lim0 = true ∧
    (alloc2.dirty ++ lim0).all (covered ((57, .lit 0) :: win2 58 (.lit 0)) [] alloc2 one2) =
      true := by
  heavy_decide

theorem ok_vec2 :
    edgeOk2 ((53, .bin .add .W64 (.lit 8) (.var 53)) :: win2 54 (.bin .add .W64 (.lit 8) (.var 53)))
      vec2 vec2 11 wVec2.S0 (limW 64) = true ∧
    lim0.all (covered ((53, .bin .add .W64 (.lit 8) (.var 53)) ::
      win2 54 (.bin .add .W64 (.lit 8) (.var 53))) [] vec2 vec2) = true ∧
    edgeOk2 [] vec2 preArgs 11 wVec2.S1 (limW 64) = true ∧
    lim0.all (covered [] [] vec2 preArgs) = true ∧
    edgeOk2 ((57, nFloorS) :: win2 58 nFloorS) vec2 one2 11 wVec2.S2 (limW 64) = true ∧
    lim0.all (covered ((57, nFloorS) :: win2 58 nFloorS) [] vec2 one2) = true := by
  heavy_decide

/-- `Prediction::args`' results: the seeds' table's four words at frame offset 192. -/
def argsRes : List (Nat × Nat × Nat) := [(0, 192, 61), (0, 200, 62), (0, 208, 63), (0, 216, 64)]

/-- The bytes `Prediction::args` writes: its result. -/
def argsLim : List (Nat × Nat × Nat) := [(0, 192, 224)]

theorem ok_preArgs :
    callOk2 [] [] argsRes preArgs postArgs 11 wPreArgs.S0 lim0 argsLim [] = true ∧
    (preArgs.dirty ++ lim0 ++ argsLim).all (covered [] (exOf [] argsRes) preArgs postArgs) = true ∧
    wPreArgs.S0.reg .rsp = some (.ptr 0 0) ∧ wPreArgs.S0.reg .rdi = some (.ptr 0 192) ∧
    wPreArgs.S0.reg .rsi = some (.ptr 8 0) ∧ wPreArgs.S0.reg .rdx = some (.var 30) := by
  heavy_decide

theorem ok_one2 :
    edgeOk2 ((57, inc 57) :: win2 58 (inc 57)) one2 one2 11 wOne2.S0 (limW 8) = true ∧
    lim0.all (covered ((57, inc 57) :: win2 58 (inc 57)) [] one2 one2) = true ∧
    edgeOk2 [] one2 preArgs 11 wOne2.S1 (limW 8) = true ∧
    lim0.all (covered [] [] one2 preArgs) = true := by
  heavy_decide

end

end ProverX64V3Clmul.Execute.SegRun.Worker
