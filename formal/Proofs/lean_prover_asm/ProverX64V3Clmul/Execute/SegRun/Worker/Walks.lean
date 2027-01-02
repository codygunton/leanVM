module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainSyms
public meta import ProverX64V3Clmul.Execute.SegRun.Worker.RetainSyms
public meta import ProverX64V3Clmul.Execute.SegRun.Worker.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.DecideFast
public meta import Elf.X64.Sym.Cfg.Call2
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.DecideFast

/-!
# The segment worker (x86-64): the walks from the cuts (`Worker.Cuts`)

Each walk's leaves at the next cut are checked here (`ok_*`), from the segment's head through
`Prediction::args`' call (`postArgs`), the `retain` loops (`ok_retainA`, `ok_retainB`),
`Prediction::own`'s call (`ok_own`), the streams, the counts and `walk::<Segment>` (`ok_seg`), and
the output (`ok_out`). Two edges are not checked here: the entry's to the head and the last cut's
(`outW`) back to the head. The head's closures (regions 7 to 14) are new there, the bounds' window
at the next segment, and their words come from the precondition, not from the walk.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecuteRunClosure0

set_option Elab.async false

/-- The jumps of the code, a hint for the walks: each use is checked against the code. The check of each walk would else look
for the labels of all earlier jumps again. After a change of the code, take the list from `jumpTable code`. -/
@[expose] public def jt : List (Nat × Nat) :=
  [(9, 628), (19, 653), (22, 657), (29, 637), (56, 72), (63, 665), (69, 79), (71, 555), (78, 117),
  (114, 91), (115, 561), (131, 275), (139, 209), (146, 152), (151, 270), (154, 163), (162, 156),
  (169, 148), (173, 646), (208, 148), (213, 219), (218, 270), (221, 225), (223, 235), (234, 228),
  (240, 215), (269, 215), (298, 300), (336, 639), (338, 365), (344, 669), (362, 350), (364, 367),
  (373, 387), (381, 673), (386, 391), (450, 477), (452, 477), (469, 514), (475, 524), (476, 529),
  (497, 548), (500, 503), (506, 521), (508, 521), (512, 524), (513, 529), (523, 529), (546, 15),
  (547, 628), (552, 524), (553, 529), (563, 555), (572, 660), (578, 581), (580, 617), (613, 590),
  (615, 625), (624, 617), (627, 117), (645, 677), (652, 677), (664, 677), (672, 641), (682, 695),
  (685, 695), (689, 692), (701, 738), (702, 744), (705, 741), (709, 716), (712, 735), (719, 735),
  (725, 735), (730, 735), (737, 744)]

sym_walk wEnt := run code jt cuts 0 entry.S

sym_walk wHead := run code jt cuts head.i head.S

sym_walk wAlloc1 := run code jt cuts alloc1.i alloc1.S

sym_walk wVec1 := run code jt cuts vec1.i vec1.S

sym_walk wOne1 := run code jt cuts one1.i one1.S

sym_walk wAlloc2 := run code jt cuts alloc2.i alloc2.S

sym_walk wVec2 := run code jt cuts vec2.i vec2.S

sym_walk wOne2 := run code jt cuts one2.i one2.S

sym_walk wPreArgs := run code jt cuts preArgs.i preArgs.S

sym_walk wPostArgs := run code jt cuts postArgs.i postArgs.S

sym_walk wGroup0 := run code jt cuts group0.i group0.S

sym_walk wPostOwn := run code jt cuts postOwn.i postOwn.S

sym_walk wMallocS := run code jt cuts mallocS.i mallocS.S

sym_walk wCopyS := run code jt cuts copyS.i copyS.S

sym_walk wCntS := run code jt cuts cntS.i cntS.S

sym_walk wCallocC := run code jt cuts callocC.i callocC.S

sym_walk wAtW := run code jt cuts atW.i atW.S

sym_walk wPostWalk := run code jt cuts postWalk.i postWalk.S

sym_walk wMc1 := run code jt cuts mc1.i mc1.S

sym_walk wMc2 := run code jt cuts mc2.i mc2.S

sym_walk wDropOk := run code jt cuts dropOk.i dropOk.S

sym_walk wSomeO := run code jt cuts someO.i someO.S

sym_walk wMc3 := run code jt cuts mc3.i mc3.S

sym_walk wErrO := run code jt cuts errO.i errO.S

sym_walk wMcE1 := run code jt cuts mcE1.i mcE1.S

sym_walk wMcE2 := run code jt cuts mcE2.i mcE2.S

sym_walk wDropE := run code jt cuts dropE.i dropE.S

sym_walk wFE1 := run code jt cuts fE1.i fE1.S

sym_walk wFE2 := run code jt cuts fE2.i fE2.S

sym_walk wFr1 := run code jt cuts fr1.i fr1.S

sym_walk wFree1 := run code jt cuts free1.i free1.S

sym_walk wFree2 := run code jt cuts free2.i free2.S

sym_walk wSlot := run code jt cuts slot.i slot.S

sym_walk wOutW := run code jt cuts outW.i outW.S

sym_walk wFin := run code jt cuts fin.i fin.S

/-- The state of a stop call's walk: RSP 8 into the 8 bytes below it, RDI the error's alignment (ghost 0). -/
@[expose] public def stopS : SState := init [8] [(.rsp, .ptr 0 8), (.rdi, .var 0)]

sym_walk wStop638 := run code (jumpTable code) [] 638 stopS
sym_walk wStop644 := run code (jumpTable code) [] 644 stopS
sym_walk wStop651 := run code (jumpTable code) [] 651 stopS
sym_walk wStop656 := run code (jumpTable code) [] 656 stopS
sym_walk wStop659 := run code (jumpTable code) [] 659 stopS
sym_walk wStop663 := run code (jumpTable code) [] 663 stopS
sym_walk wStop668 := run code (jumpTable code) [] 668 stopS
sym_walk wStop676 := run code (jumpTable code) [] 676 stopS

sym_walk wHeadA := run code jt cuts headA.i headA.S

sym_walk wGroupA := run code jt cuts groupA.i groupA.S

sym_walk wBucketA := run code jt cuts bucketA.i bucketA.S

sym_walk wSlotA := run code jt cuts slotA.i slotA.S

sym_walk wCopyA := run code jt cuts copyA.i copyA.S

sym_walk wEraseA := run code jt cuts eraseA.i eraseA.S

sym_walk wDelA := run code jt cuts delA.i delA.S

sym_walk wMirA := run code jt cuts mirA.i mirA.S

sym_walk wHeadB := run code jt cuts headB.i headB.S

sym_walk wGroupB := run code jt cuts groupB.i groupB.S

sym_walk wBucketB := run code jt cuts bucketB.i bucketB.S

sym_walk wEraseB := run code jt cuts eraseB.i eraseB.S

sym_walk wDelB := run code jt cuts delB.i delB.S

sym_walk wMirB := run code jt cuts mirB.i mirB.S

/-! ## The walks' leaves at the next cut -/

@[expose] public section

/-! ### The `retain` loops' edges

Each ghost of a loop cut is the leaf's value: a register's, a frame word's, or a window's base (its
alias less its offset, under the others). `edgeOk2` then checks the rest: the registers that share
a ghost, the words, the regions. -/

/-- The ghosts of `B`'s registers, as the leaf `S` has them. -/
def σRegs (B : Cut2) (S : SState) : List (Nat × Sym) :=
  B.regs.filterMap fun p ↦ match p.2 with
    | .var j => if 18 ≤ j then (S.reg p.1).map (j, ·) else none
    | _ => none

/-- The ghosts of `B`'s frame words, as the leaf `S` has them. -/
def σWords (B : Cut2) (S : SState) : List (Nat × Sym) :=
  B.words.filterMap fun w ↦ match w.r, w.v with
    | 0, .var j => if 18 ≤ j then match findWrite 0 w.off (S.mem ++ S.known) with
        | some (v, 0) => some (j, v)
        | _ => none else none
    | _, _ => none

/-- The windows' bases (regions 16 on), from their aliases under `σ`. -/
def σWin (σ : List (Nat × Sym)) (A B : Cut2) : List (Nat × Sym) :=
  B.aliases.filterMap fun q ↦ if 16 ≤ q.2.1 then
    match B.rs[q.2.1]?, tsub σ [] A.toCut B.toCut q.1 with
    | some (g, _), some e => some (g, if q.2.2 = 0 then e
        else .bin .add .W64 e (.lit (Int.toNat ((-q.2.2) % 2 ^ 64))))
    | _, _ => none else none

/-- The ghosts at the edge from `A` to `B` by the leaf `S`. -/
def σOf (A B : Cut2) (S : SState) : List (Nat × Sym) :=
  let σ := σRegs B S ++ σWords B S
  σ ++ σWin σ A B

/-- What a loop cut's walk writes: the frame, the page pointers' `Vec` and its windows. -/
def limOf (A : Cut2) : List (Nat × Nat × Nat) :=
  A.dirty ++ ((A.rs.drop 16).zipIdx 16).map fun p ↦ (p.2, 0, p.1.2)

/-- The edge from `A` to `B` by the leaf `S`: `edgeOk2` with the ghosts `σOf`, `A`'s dirty ranges
in `B`'s. -/
def loopEdge (A B : Cut2) (S : SState) : Bool :=
  edgeOk2 (σOf A B S) A B 16 S (limOf A) && A.dirty.all (covered (σOf A B S) [] A B)

/-- `n = min(start(a).cursors.len(), steps.len())`, as the head computes it from the prediction. -/
def nMinS : Sym := .ite (.cmp .ult .W64 (.load 9 48 8) (.load 9 16 8)) (.load 9 48 8) (.load 9 16 8)

/-- The windows at entry `i` of the arrays at `s`, `c` and `b`: ghosts `w`, `w + 1`, `w + 2`. -/
def winσ (s c b : Sym) (w : Nat) (i : Sym) : List (Nat × Sym) :=
  [(w, .bin .add .W64 s (.bin .mul .W64 i (.lit 8))),
    (w + 1, .bin .add .W64 c (.bin .mul .W64 i (.lit 8))),
    (w + 2, .bin .add .W64 b (.bin .mul .W64 i (.lit 8)))]

/-- The first vector loop's offset `x` and its windows, the block at ghost `blk`. -/
def byteσB (blk : Nat) (x : Sym) : List (Nat × Sym) :=
  [(43, x), (44, .bin .add .W64 (.var 47) x), (45, .bin .add .W64 (.var 48) x),
    (46, .bin .add .W64 (.var blk) x)]

/-- The first vector loop's offset `x` and its windows. -/
def byteσ (x : Sym) : List (Nat × Sym) := byteσB 41 x

/-- `i + 1`, the next entry. -/
def inc (j : Nat) : Sym := .bin .add .W64 (.var j) (.lit 1)

/-- The windows of the first block's loops at entry `i`. -/
def win1 (w : Nat) (i : Sym) : List (Nat × Sym) := winσ (.var 47) (.var 48) (.var 41) w i

/-- The windows of the second block's loops at entry `i`. -/
def win2 (w : Nat) (i : Sym) : List (Nat × Sym) := winσ (.var 47) (.var 48) (.var 42) w i

/-- The head's ghosts at the first `malloc`: `n`, the steps' and the cursors' pointers. -/
def σHead : List (Nat × Sym) := [(39, nMinS), (47, .load 9 40 8), (48, .load 9 8 8)]

/-- With no cursors, the blocks are the dangling `8`. -/
def σHeadNone : List (Nat × Sym) := [(39, nMinS), (41, .lit 8), (42, .lit 8)]

/-- The frame's range a leaf writes. -/
def lim0 : List (Nat × Nat × Nat) := [(0, 0, frameSize)]

/-- `Prediction::own`'s result: four `u32` at body 880. -/
def ownRes : List (Nat × Nat × Nat) := [(0, 888, 104), (0, 896, 105)]

/-- The ghosts at a call edge from `A` to `B` by the leaf `S`: `σOf`'s but the results'. -/
def σCall (B : Cut2) (S : SState) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) :
    List (Nat × Sym) :=
  (σRegs B S ++ σWords B S).filter fun q ↦ !(exOf res resM).contains q.1

/-- A call leaf's edge from `A` to `B`: `callOk2` with the ghosts `σCall`, the callee's results
`res` (registers) and `resM` (frame words) and its writes `clim`, `A`'s dirty ranges and the
callee's in `B`'s. -/
def callEdge (A B : Cut2) (S : SState) (res : List (Reg64 × Nat))
    (resM clim : List (Nat × Nat × Nat)) : Bool :=
  callOk2 (σCall B S res resM) res resM A B 16 S (limOf A) clim [] &&
    (A.dirty ++ clim).all (covered (σCall B S res resM) (exOf res resM) A B)

/-! `decide` proves both part by part, so by the faster forms (`Elf.X64.Sym.Cfg.DecideFast`). -/

instance (A B : Cut2) (S : SState) : Decidable (loopEdge A B S = true) :=
  decidable_of_iff (edgeOk2 (σOf A B S) A B 16 S (limOf A) = true ∧
    A.dirty.all (covered (σOf A B S) [] A B) = true) Bool.and_eq_true_iff.symm

instance (A B : Cut2) (S : SState) (res : List (Reg64 × Nat)) (resM clim : List (Nat × Nat × Nat)) :
    Decidable (callEdge A B S res resM clim = true) :=
  decidable_of_iff (callOk2 (σCall B S res resM) res resM A B 16 S (limOf A) clim [] = true ∧
    (A.dirty ++ clim).all (covered (σCall B S res resM) (exOf res resM) A B) = true) Bool.and_eq_true_iff.symm

/-- The bytes `Prediction::own` writes: its result. -/
def ownLim : List (Nat × Nat × Nat) := [(0, 888, 904)]

/-- The bytes a `memcpy` writes, by the directive it returns to: the run's copy, the segment's, the
out's, output `c` past its tag. -/
def memcpyLim : Nat → List (Nat × Nat × Nat)
  | 459 | 483 => [(0, 888, 1176)]
  | 464 | 489 => [(0, 1176, 1448)]
  | 520 => [(0, 1472, 2048)]
  | 539 => [(16, 8, 584)]
  | _ => []

/-- The frame and a loop's block window of `sz` bytes. -/
def limW (sz : Nat) : List (Nat × Nat × Nat) := [(0, 0, frameSize), (17, 0, sz)]

/-! ### The edges into the head

The head's closures (regions 7 to 14) are new at both edges into it (`head0`, region `7` on). From
the entry their bases and words are loads of loads from the environment's word (region 1):
`derefAt 1 a o`, the word at `a + o`, names one. From the last cut they are its own, but for the
bounds' window, which moves to the next segment's. -/

/-- The word at the address `a + o`, read through region `r`: `o + (a - base r)` bytes into it. -/
def derefAt (r : Nat) (a : Sym) (o : Nat) : Sym := .loadx r o (.bin .sub .W64 a (.ptr r 0)) 8

/-- The `map_collect` closure: the environment's word. -/
def mcS : Sym := .load 1 0 8

/-- The dispatch closure. -/
def dcS : Sym := derefAt 1 mcS 8

/-- The dispatch closure's word at `o`. -/
def dcW (o : Nat) : Sym := derefAt 1 dcS o

/-- The outputs' pointer's address. -/
def opS : Sym := derefAt 1 mcS 0

/-- The bounds' window at segment `lo` (RSI): `bp + 8 lo`. -/
def bwinS : Sym := .bin .add .W64 (dcW 0) (.bin .mul .W64 (.var Reg64.rsi.idx) (.lit 8))

/-- The head's ghosts at the entry's edge: `c = lo`, the closures (`mcS`, `dcS`, the prediction,
the bounds' window, the outputs' pointer, `par_lo`, the streams' and the counts' `Vec`s), the
dispatch closure's words, the bounds `bounds[lo]`, `bounds[lo + 1]`, the outputs' base. -/
def σEnt : List (Nat × Sym) :=
  [(26, .var Reg64.rsi.idx), (120, mcS), (23, dcS), (24, dcW 16), (25, bwinS), (27, opS),
    (33, dcW 32), (35, dcW 48), (36, dcW 56), (28, dcW 0), (29, dcW 8), (32, dcW 24),
    (34, dcW 40), (37, dcW 64), (30, derefAt 1 bwinS 0), (31, derefAt 1 bwinS 8),
    (38, derefAt 1 opS 0)]

/-- The head's ghosts at the last cut's edge: `c + 1`, the bounds' window `8` bytes on, its words
`bounds[c + 1]` (the last cut's second) and `bounds[c + 2]`. -/
def σLoop : List (Nat × Sym) :=
  [(26, inc 26), (25, .bin .add .W64 (.var 25) (.lit 8)), (30, .load 10 8 8), (31, .load 10 16 8)]

end

public section

theorem ok_head :
    edgeOk2 (σHeadNone ++ σWords preArgs wHead.S3) head preArgs 15 wHead.S3 lim0 = true ∧
    (head.dirty ++ lim0).all (covered (σHeadNone ++ σWords preArgs wHead.S3) [] head preArgs) =
      true ∧
    callOk2 (σHead ++ σWords alloc1 wHead.S4) [(.rax, 40)] [] head alloc1 15 wHead.S4 lim0 [] [] =
      true ∧
    (head.dirty ++ lim0 ++ []).all
      (covered (σHead ++ σWords alloc1 wHead.S4) (exOf [(.rax, 40)] []) head alloc1) = true ∧
    wHead.S4.reg .rsp = some (.ptr 0 0) ∧
    wHead.S4.reg .rdi = some (.bin .mul .W64 nMinS (.lit 8)) := by
  heavy_decide

/-- The head's leaves' frame words, as literals, and RSP at its stop calls. -/
theorem ok_head2 :
    σWords preArgs wHead.S3 = [(38, .var 38), (26, .var 26), (30, .var 30), (31, .var 31),
      (108, .load 9 28 4), (109, .load 9 92 4), (110, .load 9 24 4), (111, .load 9 88 4),
      (106, .load 9 24 4), (107, .load 9 88 4)] ∧
    σWords alloc1 wHead.S4 = [(38, .var 38), (26, .var 26), (30, .var 30), (31, .var 31),
      (108, .load 9 28 4), (109, .load 9 92 4), (110, .load 9 24 4), (111, .load 9 88 4)] ∧
    wHead.S0.reg .rsp = some (.ptr 0 8) ∧ wHead.S1.reg .rsp = some (.ptr 0 8) ∧
    wHead.S2.reg .rsp = some (.ptr 0 8) ∧ writesWithin wHead.S4 lim0 = true := by
  heavy_decide

theorem ok_alloc1 :
    edgeOk2 ((41, .var 40) :: byteσB 40 (.lit 0)) alloc1 vec1 15 wAlloc1.S1 lim0 = true ∧
    (alloc1.dirty ++ lim0).all (covered ((41, .var 40) :: byteσB 40 (.lit 0)) [] alloc1 vec1) =
      true ∧
    edgeOk2 ((41, .var 40) :: (49, .lit 0) :: winσ (.var 47) (.var 48) (.var 40) 50 (.lit 0))
      alloc1 one1 15 wAlloc1.S2 lim0 = true ∧
    (alloc1.dirty ++ lim0).all (covered ((41, .var 40) :: (49, .lit 0) ::
      winσ (.var 47) (.var 48) (.var 40) 50 (.lit 0)) [] alloc1 one1) = true := by
  heavy_decide

theorem ok_vec1 :
    edgeOk2 (byteσ (.bin .add .W64 (.lit 64) (.var 43))) vec1 vec1 15 wVec1.S0 (limW 64) = true ∧
    lim0.all (covered (byteσ (.bin .add .W64 (.lit 64) (.var 43))) [] vec1 vec1) = true ∧
    edgeOk2 ((49, nFloorS) :: win1 50 nFloorS) vec1 one1 15 wVec1.S1 (limW 64) = true ∧
    lim0.all (covered ((49, nFloorS) :: win1 50 nFloorS) [] vec1 one1) = true ∧
    callOk2 (σWords alloc2 wVec1.S2) [(.rax, 42)] [] vec1 alloc2 15 wVec1.S2 (limW 64) [] [] =
      true ∧
    lim0.all (covered (σWords alloc2 wVec1.S2) (exOf [(.rax, 42)] []) vec1 alloc2) = true ∧
    wVec1.S2.reg .rsp = some (.ptr 0 0) ∧ wVec1.S2.reg .rdi = some n8S := by
  heavy_decide

theorem ok_one1 :
    edgeOk2 ((49, inc 49) :: win1 50 (inc 49)) one1 one1 15 wOne1.S0 (limW 8) = true ∧
    lim0.all (covered ((49, inc 49) :: win1 50 (inc 49)) [] one1 one1) = true ∧
    callOk2 (σWords alloc2 wOne1.S1) [(.rax, 42)] [] one1 alloc2 15 wOne1.S1 (limW 8) [] [] =
      true ∧
    lim0.all (covered (σWords alloc2 wOne1.S1) (exOf [(.rax, 42)] []) one1 alloc2) = true ∧
    wOne1.S1.reg .rsp = some (.ptr 0 0) ∧ wOne1.S1.reg .rdi = some n8S := by
  heavy_decide

/-- `k - 2` (ghost 30 `k = a`), as the loops compute it. -/
@[expose] public def kS : Sym := .bin .add .W64 (.var 30) (.lit 18446744073709551614)

/-- A 64-bit word's low 32 bits. -/
@[expose] public def mask32 (x : Sym) : Sym := .bin .and .W64 x (.lit 4294967295)

/-- **A vector lane's cursor**: `cursors[i] + steps[i] (k - 2)` at byte `o` of the windows, the
product from its 32-bit halves. -/
@[expose] public def laneW (o : Nat) : Sym :=
  .bin .add .W64
    (.bin .add .W64 (.bin .mul .W64 (mask32 (.load 15 o 8)) (mask32 kS))
      (.bin .shl .W64
        (.bin .add .W64 (.bin .mul .W64 (mask32 (.load 15 o 8)) (mask32 (.bin .shr .W64 kS (.lit 32))))
          (.bin .mul .W64 (mask32 (.bin .shr .W64 (.load 15 o 8) (.lit 32))) (mask32 kS)))
        (.lit 32)))
    (.load 16 o 8)

/-- **A scalar loop's cursor**: `cursors[i] + steps[i] (k - 2)`. -/
@[expose] public def oneW : Sym := .bin .add .W64 (.load 16 0 8) (.bin .mul .W64 (.load 15 0 8) kS)

/-- The frame's words at `alloc2` from the first block's loops. -/
@[expose] public def σAlloc2 : List (Nat × Sym) :=
  [(38, .var 38), (26, .var 26), (30, .var 30), (31, .var 31), (108, .var 108), (109, .var 109),
    (110, .var 110), (111, .var 111), (106, .load 9 24 4), (107, .load 9 88 4)]

/-- **The first block's loops' leaves**: what they write in the block's window, RSP at the stop,
the frame's words at the second `malloc`. -/
theorem ok_loop1 :
    wAlloc1.S0.reg .rsp = some (.ptr 0 8) ∧
    (∀ j < 8, ∀ i < 8, findWrite 17 (8 * j + i) wVec1.S0.mem = some (laneW (8 * j), i)) ∧
    (∀ j < 8, ∀ i < 8, findWrite 17 (8 * j + i) wVec1.S1.mem = some (laneW (8 * j), i)) ∧
    (∀ j < 8, ∀ i < 8, findWrite 17 (8 * j + i) wVec1.S2.mem = some (laneW (8 * j), i)) ∧
    (∀ i < 8, findWrite 17 i wOne1.S0.mem = some (oneW, i)) ∧
    (∀ i < 8, findWrite 17 i wOne1.S1.mem = some (oneW, i)) ∧
    σWords alloc2 wVec1.S2 = σAlloc2 ∧ σWords alloc2 wOne1.S1 = σAlloc2 ∧
    writesWithin wVec1.S2 (limW 64) = true ∧ writesWithin wOne1.S1 (limW 8) = true := by
  heavy_decide

/-- A register's value is a literal other than 0. -/
def nzLit : Option Sym → Bool
  | some (.lit v) => BitVec.ofNat 64 v != 0#64
  | _ => false

theorem nzLit_eq {o : Option Sym} (h : nzLit o = true) : ∃ v : Nat, o = some (.lit v) ∧ BitVec.ofNat 64 v ≠ 0#64 := by
  unfold nzLit at h
  split at h
  · exact ⟨_, rfl, bne_iff_ne.mp h⟩
  · cases h

/-- The calls of `handle_error` keep RDI. -/
theorem ok_stop : wStop644.S0.reg .rdi = some (.var 0) ∧ wStop663.S0.reg .rdi = some (.var 0) ∧ wStop668.S0.reg .rdi = some (.var 0) ∧
    wStop676.S0.reg .rdi = some (.var 0) := by
  heavy_decide

/-- **RDI at the calls of `handle_error` after a null pointer**: the alignment, not 0, so the error is a failed allocation (0 is a capacity overflow). -/
theorem ok_abort : nzLit (wAlloc1.S0.reg .rdi) = true ∧ nzLit (wAlloc2.S0.reg .rdi) = true ∧ nzLit (wMallocS.S0.reg .rdi) = true ∧
    nzLit (wCallocC.S0.reg .rdi) = true := by
  heavy_decide

/-- RSP at `alloc2`'s stop call. -/
theorem ok_loop2 : wAlloc2.S0.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

theorem ok_alloc2 :
    edgeOk2 ((53, .lit 0) :: win2 54 (.lit 0)) alloc2 vec2 15 wAlloc2.S1 lim0 = true ∧
    (alloc2.dirty ++ lim0).all (covered ((53, .lit 0) :: win2 54 (.lit 0)) [] alloc2 vec2) = true ∧
    edgeOk2 ((57, .lit 0) :: win2 58 (.lit 0)) alloc2 one2 15 wAlloc2.S2 lim0 = true ∧
    (alloc2.dirty ++ lim0).all (covered ((57, .lit 0) :: win2 58 (.lit 0)) [] alloc2 one2) =
      true := by
  heavy_decide

theorem ok_vec2 :
    edgeOk2 ((53, .bin .add .W64 (.lit 8) (.var 53)) :: win2 54 (.bin .add .W64 (.lit 8) (.var 53)))
      vec2 vec2 15 wVec2.S0 (limW 64) = true ∧
    lim0.all (covered ((53, .bin .add .W64 (.lit 8) (.var 53)) ::
      win2 54 (.bin .add .W64 (.lit 8) (.var 53))) [] vec2 vec2) = true ∧
    edgeOk2 [] vec2 preArgs 15 wVec2.S1 (limW 64) = true ∧
    lim0.all (covered [] [] vec2 preArgs) = true ∧
    edgeOk2 ((57, nFloorS) :: win2 58 nFloorS) vec2 one2 15 wVec2.S2 (limW 64) = true ∧
    lim0.all (covered ((57, nFloorS) :: win2 58 nFloorS) [] vec2 one2) = true := by
  heavy_decide

/-- `Prediction::args`' results: the seeds' table's four words at frame offset 192. -/
@[expose] def argsRes : List (Nat × Nat × Nat) := [(0, 192, 61), (0, 200, 62), (0, 208, 63), (0, 216, 64)]

/-- The bytes `Prediction::args` writes: its result. -/
@[expose] def argsLim : List (Nat × Nat × Nat) := [(0, 192, 224)]

theorem ok_preArgs :
    callOk2 [] [] argsRes preArgs postArgs 16 wPreArgs.S0 lim0 argsLim [] = true ∧
    (preArgs.dirty ++ lim0 ++ argsLim).all (covered [] (exOf [] argsRes) preArgs postArgs) = true ∧
    wPreArgs.S0.reg .rsp = some (.ptr 0 0) ∧ wPreArgs.S0.reg .rdi = some (.ptr 0 192) ∧
    wPreArgs.S0.reg .rsi = some (.ptr 9 0) ∧ wPreArgs.S0.reg .rdx = some (.var 30) ∧
    writesWithin wPreArgs.S0 lim0 = true := by
  heavy_decide

theorem ok_postArgs : loopEdge postArgs group0 wPostArgs.S1 = true := by
  decide +kernel

theorem ok_own :
    callEdge postArgs postOwn wPostArgs.S0 [] ownRes ownLim &&
      callEdge bucketA postOwn wBucketA.S0 [] ownRes ownLim &&
      callEdge mirA postOwn wMirA.S0 [] ownRes ownLim &&
      callEdge bucketB postOwn wBucketB.S0 [] ownRes ownLim &&
      callEdge mirB postOwn wMirB.S0 [] ownRes ownLim = true := by
  heavy_decide

/-- The ghosts at `Prediction::own`'s call edges, the table's `growth_left` `gr` and `items` `it`
(`σCall` of each). -/
@[expose] def σOwn (gr it : Sym) : List (Nat × Sym) :=
  [(39, .var 39), (42, .var 42), (100, .load 15 8 8), (101, .load 15 16 8), (61, .var 61),
    (38, .var 38), (26, .var 26), (30, .var 30), (31, .var 31), (108, .var 108), (109, .var 109),
    (110, .var 110), (111, .var 111), (106, .var 106), (107, .var 107), (61, .var 61),
    (62, .var 62), (102, gr), (103, it), (42, .var 42), (41, .var 41), (62, .var 62)]

/-- `Prediction::own`'s arguments at a call leaf: RSP the frame's base, RDI the result's slot at
frame 888, RSI the prediction, RDX `a`, RCX `b`. -/
@[expose] def ownArgs (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.reg .rdi == some (.ptr 0 888) &&
    S.reg .rsi == some (.ptr 9 0) && S.reg .rdx == some (.var 30) && S.reg .rcx == some (.var 31)

/-- **`Prediction::own`'s call leaves**: their ghosts (`σOwn`) and arguments. -/
theorem ok_own2 :
    σCall postOwn wPostArgs.S0 [] ownRes = σOwn (.var 63) (.var 64) ∧
    σCall postOwn wBucketA.S0 [] ownRes = σOwn (.var 71) (.var 70) ∧
    σCall postOwn wMirA.S0 [] ownRes = σOwn (.var 93) (.bin .sub .W64 (.var 70) (.lit 1)) ∧
    σCall postOwn wBucketB.S0 [] ownRes = σOwn (.var 71) (.var 70) ∧
    σCall postOwn wMirB.S0 [] ownRes = σOwn (.var 93) (.bin .sub .W64 (.var 70) (.lit 1)) ∧
    (ownArgs wPostArgs.S0 && ownArgs wBucketA.S0 && ownArgs wMirA.S0 && ownArgs wBucketB.S0 &&
      ownArgs wMirB.S0) = true ∧
    writesWithin wPostArgs.S0 lim0 = true := by
  heavy_decide

/-- The ghosts at `postArgs`' edge to `group0`: the first group's window (ghost 98) at the control
bytes, the others kept. -/
@[expose] def σGroup0 : List (Nat × Sym) :=
  [(41, .var 41), (39, .var 39), (61, .var 61), (62, .var 62), (64, .var 64), (32, .var 32),
    (42, .var 42), (38, .var 38), (26, .var 26), (30, .var 30), (31, .var 31), (108, .var 108),
    (109, .var 109), (110, .var 110), (111, .var 111), (106, .var 106), (107, .var 107),
    (61, .var 61), (62, .var 62), (63, .var 63), (64, .var 64), (42, .var 42), (62, .var 62),
    (98, .var 61)]

theorem ok_postArgs2 : σOf postArgs group0 wPostArgs.S1 = σGroup0 := by
  heavy_decide

theorem ok_retainA :
    loopEdge group0 headA wGroup0.S1 && loopEdge headA bucketA wHeadA.S0 &&
      loopEdge headA groupA wHeadA.S1 && loopEdge groupA groupA wGroupA.S0 &&
      loopEdge groupA bucketA wGroupA.S1 && loopEdge bucketA headA wBucketA.S1 &&
      loopEdge bucketA slotA wBucketA.S3 && loopEdge slotA copyA wSlotA.S0 &&
      loopEdge copyA eraseA wCopyA.S0 && loopEdge eraseA delA wEraseA.S0 &&
      loopEdge delA mirA wDelA.S0 && loopEdge mirA headA wMirA.S1 = true := by
  decide +kernel

theorem ok_retainB :
    loopEdge group0 headB wGroup0.S0 && loopEdge headB groupB wHeadB.S0 &&
      loopEdge headB bucketB wHeadB.S1 && loopEdge groupB groupB wGroupB.S0 &&
      loopEdge groupB bucketB wGroupB.S1 && loopEdge bucketB headB wBucketB.S1 &&
      loopEdge bucketB eraseB wBucketB.S2 && loopEdge eraseB delB wEraseB.S0 &&
      loopEdge delB mirB wDelB.S0 && loopEdge mirB headB wMirB.S1 = true := by
  decide +kernel

/-! ### The `retain` loops' ghosts

Each edge's ghosts (`σOf`) are its `σ` list's changes (`SigIs`): every other ghost it maps to
itself. The values are `Worker.RetainSyms`'. -/

/-- **`σ` changes exactly the ghosts `ch` gives**, to their values: every other entry of `σ` maps a
ghost to itself. -/
@[expose] def SigIs (σ ch : List (Nat × Sym)) : Bool :=
  σ.all (fun p ↦ p.2 == .var p.1 || ch.contains p) && ch.all fun q ↦ σ.lookup q.1 == some q.2

/-- The next group's pointer (ghost 75) and its buckets' base (76): `+ 16`, `- 640`. -/
@[expose] def nextPtrS : Sym := .bin .add .W64 (.lit 16) (.var 75)
@[expose] def nextBaseS : Sym := .bin .add .W64 (.lit 18446744073709550976) (.var 76)

/-- A bucket's window (ghost 80): 40 bytes below its end `base - 40 j` (`bucketEnd`). -/
@[expose] def bucketWinS (base x : Sym) : Sym :=
  .bin .add .W64 (.bin .add .W64 base (.bin .mul .W64 (step79S x) (.lit 8)))
    (.lit 18446744073709551576)

/-- A bucket's end from ghosts 76 and 79 (`bucketEnd 76 79`). -/
@[expose] def bendS : Sym := .bin .add .W64 (.var 76) (.bin .mul .W64 (.var 79) (.lit 8))

/-- The seed's key (`u32`) and page (`key >> 16`). -/
@[expose] def keyS : Sym := .load 16 0 4
@[expose] def pageS : Sym := .bin .shr .W32 keyS (.lit 16)

/-- A cell's offset in its page: `(key & 0xFFFF) << 5`. -/
@[expose] def offS : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 (.var 81)) (.lit 5)

@[expose] def σG0A : List (Nat × Sym) :=
  [(70, .var 64), (71, .var 63), (72, .var 64), (73, .load 15 16 8),
    (75, .bin .add .W64 (.var 61) (.lit 16)), (76, .var 61), (77, notGrpS 16), (74, .load 15 8 8)]
@[expose] def σG0B : List (Nat × Sym) :=
  [(70, .var 64), (71, .var 63), (72, .var 64), (75, .bin .add .W64 (.var 61) (.lit 16)),
    (76, .var 61), (77, notGrpS 16)]
@[expose] def σHB : List (Nat × Sym) :=
  [(79, step79S (.var 77)), (80, bucketWinS (.var 76) (.var 77))]
@[expose] def σHG : List (Nat × Sym) := [(78, .var 75)]
@[expose] def σGG : List (Nat × Sym) :=
  [(75, nextPtrS), (76, nextBaseS), (77, mergeGrpS 16), (78, nextPtrS)]
@[expose] def σGB : List (Nat × Sym) :=
  [(79, step79S (mergeGrpS 16)), (75, nextPtrS), (76, nextBaseS), (77, mergeGrpS 16),
    (80, bucketWinS nextBaseS (mergeGrpS 16))]
@[expose] def σBH : List (Nat × Sym) :=
  [(72, .bin .sub .W64 (.var 72) (.lit 1)), (77, blsrS (.var 77))]
@[expose] def σBS : List (Nat × Sym) :=
  [(81, keyS), (82, pageS), (83, .bin .add .W64 (.var 74) (.bin .mul .W64 pageS (.lit 8)))]
@[expose] def σSC : List (Nat × Sym) :=
  [(84, bendS), (85, .load 16 0 8), (86, offS),
    (87, .bin .add .W64 bendS (.lit 18446744073709551584)),
    (90, .bin .add .W64 (.load 16 0 8) offS)]
/-- To `erase`'s group loads from the bucket's end `e`. -/
@[expose] def σE (e : Sym) : List (Nat × Sym) :=
  [(88, idxS e), (89, beforeS e), (94, .bin .add .W64 (.var 61) (beforeS e)),
    (95, .bin .add .W64 (.var 61) (idxS e))]
@[expose] def σED : List (Nat × Sym) :=
  [(92, ctrlS 16 17), (93, growS 16 17 (.var 71)), (96, .bin .add .W64 (.var 61) (.var 88))]
@[expose] def σDM : List (Nat × Sym) :=
  [(97, .bin .add .W64 (.bin .add .W64 (.var 61) (.var 89)) (.lit 16))]
@[expose] def σMH : List (Nat × Sym) :=
  [(70, .bin .sub .W64 (.var 70) (.lit 1)), (71, .var 93), (72, .bin .sub .W64 (.var 72) (.lit 1)),
    (77, blsrS (.var 77))]

/-- **The `retain` loops' ghosts**, edge by edge. -/
theorem ok_retainσ :
    (SigIs (σOf group0 headA wGroup0.S1) σG0A && SigIs (σOf group0 headB wGroup0.S0) σG0B &&
      SigIs (σOf headA bucketA wHeadA.S0) σHB && SigIs (σOf headA groupA wHeadA.S1) σHG &&
      SigIs (σOf groupA groupA wGroupA.S0) σGG && SigIs (σOf groupA bucketA wGroupA.S1) σGB &&
      SigIs (σOf bucketA headA wBucketA.S1) σBH && SigIs (σOf bucketA slotA wBucketA.S3) σBS &&
      SigIs (σOf slotA copyA wSlotA.S0) σSC && SigIs (σOf copyA eraseA wCopyA.S0) (σE (.var 84)) &&
      SigIs (σOf eraseA delA wEraseA.S0) σED && SigIs (σOf delA mirA wDelA.S0) σDM &&
      SigIs (σOf mirA headA wMirA.S1) σMH &&
      SigIs (σOf headB bucketB wHeadB.S1) σHB && SigIs (σOf headB groupB wHeadB.S0) σHG &&
      SigIs (σOf groupB groupB wGroupB.S0) σGG && SigIs (σOf groupB bucketB wGroupB.S1) σGB &&
      SigIs (σOf bucketB headB wBucketB.S1) σBH && SigIs (σOf bucketB eraseB wBucketB.S2) (σE bendS) &&
      SigIs (σOf eraseB delB wEraseB.S0) σED && SigIs (σOf delB mirB wDelB.S0) σDM &&
      SigIs (σOf mirB headB wMirB.S1) σMH) = true := by
  heavy_decide

/-- **The `retain` loops' leaves' writes**: the frame's; `copyA`'s the cell (region 17), the
control byte's stores the byte (region 16). -/
theorem ok_retainLeaves :
    (writesWithin wGroup0.S0 lim0 && writesWithin wGroup0.S1 lim0 &&
      writesWithin wHeadA.S0 lim0 && writesWithin wHeadA.S1 lim0 &&
      writesWithin wGroupA.S0 lim0 && writesWithin wGroupA.S1 lim0 &&
      writesWithin wBucketA.S1 lim0 && writesWithin wBucketA.S3 lim0 &&
      writesWithin wSlotA.S0 lim0 && writesWithin wCopyA.S0 [(17, 0, 32)] &&
      writesWithin wEraseA.S0 lim0 && writesWithin wDelA.S0 [(16, 0, 1)] &&
      writesWithin wMirA.S1 [(16, 0, 1)] &&
      writesWithin wHeadB.S0 lim0 && writesWithin wHeadB.S1 lim0 &&
      writesWithin wGroupB.S0 lim0 && writesWithin wGroupB.S1 lim0 &&
      writesWithin wBucketB.S1 lim0 && writesWithin wBucketB.S2 lim0 &&
      writesWithin wEraseB.S0 lim0 && writesWithin wDelB.S0 [(16, 0, 1)] &&
      writesWithin wMirB.S1 [(16, 0, 1)]) = true ∧
    wCopyA.S0.mem = [⟨17, 24, 8, .load 16 24 8⟩, ⟨17, 16, 8, .load 16 16 8⟩,
      ⟨17, 8, 8, .load 16 8 8⟩, ⟨17, 0, 8, .load 16 0 8⟩] ∧
    wDelA.S0.mem = [⟨16, 0, 1, .un .trunc .W8 (.var 92)⟩] ∧
    wMirA.S1.mem = [⟨16, 0, 1, .un .trunc .W8 (.var 92)⟩] ∧
    wDelB.S0.mem = [⟨16, 0, 1, .un .trunc .W8 (.var 92)⟩] ∧
    wMirB.S1.mem = [⟨16, 0, 1, .un .trunc .W8 (.var 92)⟩] ∧
    wBucketA.S2.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

/-- **The `retain` loops' call leaves' writes** (to `Prediction::own`, after the last full bucket):
a bucket's the frame's; a mirror's the frame's and the control byte (region 16). -/
theorem ok_ownLeaves :
    (writesWithin wBucketA.S0 lim0 && writesWithin wMirA.S0 (lim0 ++ [(16, 0, 1)]) &&
      writesWithin wBucketB.S0 lim0 && writesWithin wMirB.S0 (lim0 ++ [(16, 0, 1)])) = true ∧
    wMirA.S0.mem.filter (·.r == 16) = [⟨16, 0, 1, .un .trunc .W8 (.var 92)⟩] ∧
    wMirB.S0.mem.filter (·.r == 16) = [⟨16, 0, 1, .un .trunc .W8 (.var 92)⟩] := by
  heavy_decide

/-- **The edges into the head**: from the entry when `lo < hi`, from the last cut when `c + 1 < hi`;
the closures' regions new (from 7), the frame's range covered (the last cut's other dirty range,
the output slot, is the proof's). -/
theorem ok_heads :
    edgeOk2 σEnt entry head0 7 wEnt.S1 lim0 = true ∧
    (entry.dirty ++ lim0).all (covered σEnt [] entry head0) = true ∧
    edgeOk2 σLoop outW head0 7 wOutW.S0 [] = true ∧
    lim0.all (covered σLoop [] outW head0) = true := by
  heavy_decide

/-- **The edges to the return**: from the entry when `lo ≥ hi`, from the last cut when
`c + 1 = hi`; the return itself. -/
theorem ok_fin :
    edgeOk2 [] entry fin 7 wEnt.S0 lim0 = true ∧
    (entry.dirty ++ lim0).all (covered [] [] entry fin) = true ∧
    edgeOk2 [] outW fin 7 wOutW.S0 [] = true ∧
    lim0.all (covered [] [] outW fin) = true ∧
    exitOk frameSize fin.toCut wFin.S0 (.var 16) lim0 = true := by
  heavy_decide

theorem ok_one2 :
    edgeOk2 ((57, inc 57) :: win2 58 (inc 57)) one2 one2 15 wOne2.S0 (limW 8) = true ∧
    lim0.all (covered ((57, inc 57) :: win2 58 (inc 57)) [] one2 one2) = true ∧
    edgeOk2 [] one2 preArgs 15 wOne2.S1 (limW 8) = true ∧
    lim0.all (covered [] [] one2 preArgs) = true := by
  heavy_decide


end

@[expose] public section

/-! ### The later edges (`SegWorkerOut`) -/

/-- `n_s = min(n, streams.len())`, as the walk computes it. -/
def nsS : Sym := .ite (.cmp .ult .W64 (.var 39) (.load 13 16 8)) (.var 39) (.load 13 16 8)

/-- `b - 2`, as `leaq -2(%x)` computes it from `b` (ghost 31). -/
def bm2 : Sym := .bin .add .W64 (.var 31) (.lit 18446744073709551614)

/-- `a - 2`, as the counts' path computes it from `a` (ghost 30). -/
def am2 : Sym := .bin .add .W64 (.lit 18446744073709551614) (.var 30)

/-- A `u32` of a word. -/
def lo32 (x : Sym) : Sym := .un (.bytes 0 4) .W64 x

/-- `start(b).fp` in `u32` arithmetic from the spilled `fp` (106) and `stride` (107). -/
def fpB : Sym := .bin .add .W32 (lo32 (.var 106)) (.bin .mul .W32 (lo32 (.var 107)) (lo32 bm2))

/-- The segment's `next`: `start(b).fp.max(LOW)` and `start(b).fp + stride`. -/
def next0S : Sym :=
  .un .trunc .W32 (.ite (.not (.cmp .ult .W32 fpB (.lit 65537))) fpB (.lit 65536))
def next1S : Sym := .bin .add .W32 (.load 9 88 4) fpB

/-- The segment's words past `Prediction::own`, `par_lo` `plo`. -/
def σSeg (plo : Sym) : List (Nat × Sym) :=
  [(128, nsS), (140, next0S), (141, next1S), (142, plo)]

/-- `par_lo`: `None` (`u32::MAX`) or `Some`'s value. -/
def ploNone : Sym := .lit 4294967295
def ploSome : Sym := .load 12 4 4

/-- The streams' copy's windows at stream `i`. -/
def cpWin (i : Sym) : List (Nat × Sym) :=
  [(144, .bin .add .W64 (.bin .add .W64 (.var 130) (.bin .add .W64 (.lit 24)
      (.bin .mul .W64 i (.lit 40)))) (.lit 18446744073709551592)),
    (145, .bin .add .W64 (.bin .add .W64 (.var 121) (.bin .add .W64 (.lit 24)
      (.bin .mul .W64 i (.lit 40)))) (.lit 18446744073709551592)),
    (146, .bin .add .W64 (.var 41) (.bin .mul .W64 i (.lit 8)))]

/-- `start(a).fp` and `next_free` in `u32` arithmetic. -/
def fpA : Sym := .bin .add .W32 (lo32 (.var 110)) (.bin .mul .W32 (lo32 (.var 111)) am2)
def nfA : Sym := .bin .add .W32 (lo32 (.var 108)) (.bin .mul .W32 (lo32 (.var 109)) am2)

/-- The run's ghosts at `walk::<Segment>`'s call, the counts' pointer `cp`, the pc `pc`. -/
def σRun (cp pc : Sym) : List (Nat × Sym) :=
  [(148, cp), (147, pc), (170, fpA), (171, nfA), (172, .load 9 84 4), (173, .load 9 80 4)]

/-- `n_c`, the counts' length. -/
def ncS : Sym := .load 14 16 8

/-- A leaf's edge from `A` to `B` under `σ`, its writes `lim`, the regions from `p` new. -/
def edgeL (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (S : SState)
    (lim : List (Nat × Nat × Nat)) : Bool :=
  edgeOk2 σ A B p S lim && (A.dirty ++ lim).all (covered σ [] A B)

/-- A call leaf's edge from `A` to `B` under `σ`, the results `res` and `resM`, the leaf's writes
`lim` and the callee's `clim`, the regions from `p` new. -/
def callL (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (S : SState) (res : List (Reg64 × Nat))
    (resM lim clim : List (Nat × Nat × Nat)) : Bool :=
  callOk2 σ res resM A B p S lim clim [] &&
    (A.dirty ++ lim ++ clim).all (covered σ (exOf res resM) A B)

/-- The return address a call leaf writes. -/
def retLim : List (Nat × Nat × Nat) := [(0, 0, 8)]

/-- The Keccak steps' `Vec` copied out (frame 1448). -/
def lanesLim : List (Nat × Nat × Nat) := [(0, 1448, 1472)]

end

public section

/-- **The streams' and the counts' edges**: the streams' `malloc` (`par_lo` `None` or `Some`), no
streams to `cntS`, the copy loop, the counts' `calloc` or none, to `walk::<Segment>`'s call. -/
theorem ok_streams :
    callL (σSeg ploNone ++ [(130, .load 13 8 8)]) postOwn mallocS 16 wPostOwn.S2 [(.rax, 121)] []
      lim0 [] = true ∧
    callL (σSeg ploSome ++ [(130, .load 13 8 8)]) postOwn mallocS 16 wPostOwn.S5 [(.rax, 121)] []
      lim0 [] = true ∧
    edgeL (σSeg ploNone ++ [(134, .lit 8)]) postOwn cntS 16 wPostOwn.S1 lim0 = true ∧
    edgeL (σSeg ploSome ++ [(134, .lit 8)]) postOwn cntS 16 wPostOwn.S4 lim0 = true ∧
    edgeL ((131, .lit 0) :: cpWin (.lit 0)) mallocS copyS 16 wMallocS.S1 lim0 = true ∧
    edgeOk2 ((131, inc 131) :: cpWin (inc 131)) copyS copyS 16 wCopyS.S0 (limOf copyS) = true ∧
    copyS.dirty.all (covered ((131, inc 131) :: cpWin (inc 131)) [] copyS copyS) = true ∧
    edgeOk2 [(134, .var 121)] copyS cntS 16 wCopyS.S1 (limOf copyS) = true ∧
    copyS.dirty.all (covered [(134, .var 121)] [] copyS cntS) = true ∧
    edgeL ((129, ncS) :: σRun (.lit 4) (.load 9 80 4)) cntS atW 16 wCntS.S0 lim0 = true ∧
    callL [(129, ncS), (147, .load 9 80 4)] cntS callocC 16 wCntS.S1 [(.rax, 133)] [] lim0 [] =
      true ∧
    edgeL (σRun (.var 133) (lo32 (.var 147))) callocC atW 16 wCallocC.S1 lim0 = true ∧
    callL [] atW postWalk 16 wAtW.S0 [] walkRes lim0 walkLim = true := by
  heavy_decide

/-- The calls' registers in the streams' phase: RSP the frame's base, the sizes. -/
theorem ok_streams_regs :
    wPostOwn.S2.reg .rsp = some (.ptr 0 0) ∧ wPostOwn.S5.reg .rsp = some (.ptr 0 0) ∧
    wPostOwn.S2.reg .rdi = some (.bin .add .W64 (.bin .mul .W64 nsS (.lit 8))
      (.bin .mul .W64 (.bin .mul .W64 nsS (.lit 8)) (.lit 4))) ∧
    wPostOwn.S5.reg .rdi = wPostOwn.S2.reg .rdi ∧
    wPostOwn.S0.reg .rsp = some (.ptr 0 8) ∧ wPostOwn.S3.reg .rsp = some (.ptr 0 8) ∧
    wMallocS.S0.reg .rsp = some (.ptr 0 8) ∧ wCallocC.S0.reg .rsp = some (.ptr 0 8) ∧
    wCntS.S1.reg .rsp = some (.ptr 0 0) ∧ wCntS.S1.reg .rdi = some (.bin .mul .W64 ncS (.lit 4)) ∧
    wCntS.S1.reg .rsi = some (.lit 1) ∧
    wAtW.S0.reg .rsp = some (.ptr 0 0) ∧ wAtW.S0.reg .rdi = some (.ptr 0 784) ∧
    wAtW.S0.reg .rsi = some (.var 37) ∧ wAtW.S0.reg .rdx = some (.ptr 0 224) ∧
    wAtW.S0.reg .rcx = some (.ptr 0 496) ∧ wAtW.S0.reg .r8 = some (.ptr 0 96) ∧
    wAtW.S0.reg .r9 = some (.ptr 0 888) := by
  heavy_decide

/-- **`walk::<Segment>`'s call writes only its return address** (frame `0` to `8`): the call
leaf's memory is `atW`'s past it. -/
theorem ok_atW_mem : writesWithin wAtW.S0 [(0, 0, 8)] = true := by
  heavy_decide

/-- **The output's edges**: the copies out, the drops, the error's frees, the cursors' frees, the
slot. -/
theorem ok_outs :
    edgeL [] postWalk errO 16 wPostWalk.S0 [] = true ∧
    edgeL [] postWalk errO 16 wPostWalk.S1 [] = true ∧
    callL [(163, .un (.zext .W8) .W32 (.load 0 488 1))] postWalk mc1 16 wPostWalk.S2 [] [] retLim
      (memcpyLim 459) = true ∧
    callL [] mc1 mc2 16 wMc1.S0 [] [] retLim (memcpyLim 464) = true ∧
    edgeL [] mc2 someO 16 wMc2.S0 lanesLim = true ∧
    callL [] mc2 dropOk 16 wMc2.S1 [] [] (retLim ++ lanesLim) [] = true ∧
    callL [(164, .load 0 888 8)] someO mc3 16 wSomeO.S0 [] [] retLim (memcpyLim 520) = true ∧
    edgeL [(165, .var 164)] mc3 fr1 16 wMc3.S0 [] = true ∧
    edgeL [(165, .var 164)] mc3 free2 16 wMc3.S0 [] = true ∧
    edgeL [(165, noneTag)] dropOk fr1 16 wDropOk.S0 [] = true ∧
    edgeL [(165, noneTag)] dropOk free2 16 wDropOk.S0 [] = true ∧
    callL [] errO mcE1 16 wErrO.S0 [] [] retLim (memcpyLim 483) = true ∧
    callL [] mcE1 mcE2 16 wMcE1.S0 [] [] retLim (memcpyLim 489) = true ∧
    callL [] mcE2 dropE 16 wMcE2.S0 [] [] (retLim ++ lanesLim) [] = true ∧
    edgeL [(165, noneTag)] dropE fr1 16 wDropE.S0 [] = true ∧
    edgeL [(165, noneTag)] dropE free2 16 wDropE.S0 [] = true ∧
    edgeL [] dropE fE1 16 wDropE.S1 [] = true ∧
    callL [] dropE fE1 16 wDropE.S2 [] [] retLim [] = true ∧
    edgeL [(165, noneTag)] fE1 fr1 16 wFE1.S0 [] = true ∧
    edgeL [(165, noneTag)] fE1 free2 16 wFE1.S0 [] = true ∧
    callL [] fE1 fE2 16 wFE1.S1 [] [] retLim [] = true ∧
    edgeL [(165, noneTag)] fE2 fr1 16 wFE2.S0 [] = true ∧
    edgeL [(165, noneTag)] fE2 free2 16 wFE2.S0 [] = true ∧
    callL [] fr1 free1 16 wFr1.S0 [] [] retLim [] = true ∧
    callL [] free1 free2 16 wFree1.S0 [] [] retLim [] = true ∧
    edgeL [(166, slotAddr)] free2 slot 16 wFree2.S0 [] = true ∧
    callL [] slot outW 17 wSlot.S0 [] [] (retLim ++ [(16, 0, 8)]) (memcpyLim 539) = true := by
  heavy_decide

/-- **The Keccak steps' `Vec` copied** (frame 96 to frame 1448) by the leaves of `mc2` and `mcE2`:
byte `i` of the 24 the newest write of a word of frame `96 + 8 (i / 8)`. -/
theorem ok_lanes :
    (∀ i < 24, findWrite 0 (1448 + i) wMc2.S0.mem = some (.load 0 (96 + 8 * (i / 8)) 8, i % 8)) ∧
    (∀ i < 24, findWrite 0 (1448 + i) wMc2.S1.mem = some (.load 0 (96 + 8 * (i / 8)) 8, i % 8)) ∧
    (∀ i < 24, findWrite 0 (1448 + i) wMcE2.S0.mem =
      some (.load 0 (96 + 8 * (i / 8)) 8, i % 8)) := by
  heavy_decide

/-- **Output `c`'s tag written** by `slot`'s leaf: the slot's first word the tag (ghost 165). -/
theorem ok_slotW : ∀ i < 8, findWrite 16 i wSlot.S0.mem = some (.var 165, i) := by
  heavy_decide

/-- The output's calls' registers: RSP the frame's base; `memcpy`'s and the drops' and `free`'s
arguments. -/
theorem ok_outs_regs :
    wPostWalk.S2.reg .rsp = some (.ptr 0 0) ∧ wPostWalk.S2.reg .rdi = some (.ptr 0 888) ∧
    wPostWalk.S2.reg .rsi = some (.ptr 0 496) ∧ wPostWalk.S2.reg .rdx = some (.lit 288) ∧
    wMc1.S0.reg .rsp = some (.ptr 0 0) ∧ wMc1.S0.reg .rdi = some (.ptr 0 1176) ∧
    wMc1.S0.reg .rsi = some (.ptr 0 224) ∧ wMc1.S0.reg .rdx = some (.lit 272) ∧
    wMc2.S1.reg .rsp = some (.ptr 0 0) ∧ wMc2.S1.reg .rdi = some (.ptr 0 888) ∧
    wSomeO.S0.reg .rsp = some (.ptr 0 0) ∧ wSomeO.S0.reg .rdi = some (.ptr 0 1472) ∧
    wSomeO.S0.reg .rsi = some (.ptr 0 896) ∧ wSomeO.S0.reg .rdx = some (.lit 576) ∧
    wErrO.S0.reg .rsp = some (.ptr 0 0) ∧ wErrO.S0.reg .rdi = some (.ptr 0 888) ∧
    wErrO.S0.reg .rsi = some (.ptr 0 496) ∧ wErrO.S0.reg .rdx = some (.lit 288) ∧
    wMcE1.S0.reg .rsp = some (.ptr 0 0) ∧ wMcE1.S0.reg .rdi = some (.ptr 0 1176) ∧
    wMcE1.S0.reg .rsi = some (.ptr 0 224) ∧ wMcE1.S0.reg .rdx = some (.lit 272) ∧
    wMcE2.S0.reg .rsp = some (.ptr 0 0) ∧ wMcE2.S0.reg .rdi = some (.ptr 0 888) ∧
    wDropE.S2.reg .rsp = some (.ptr 0 0) ∧ wDropE.S2.reg .rdi = some (.var 151) ∧
    wFE1.S1.reg .rsp = some (.ptr 0 0) ∧ wFE1.S1.reg .rdi = some (.var 155) ∧
    wFr1.S0.reg .rsp = some (.ptr 0 0) ∧ wFr1.S0.reg .rdi = some (.var 42) ∧
    wFree1.S0.reg .rsp = some (.ptr 0 0) ∧ wFree1.S0.reg .rdi = some (.var 41) ∧
    wSlot.S0.reg .rsp = some (.ptr 0 0) ∧
    wSlot.S0.reg .rdi = some (.bin .add .W64 (.lit 8) slotAddr) ∧
    wSlot.S0.reg .rsi = some (.ptr 0 1472) ∧ wSlot.S0.reg .rdx = some (.lit 576) := by
  heavy_decide


/-- **The streams' copy's leaves**, their writes bounded by the copy's window alone (region 17):
the next stream, or the end (`cntS`); the window's words, its name and its entries' slice from the
run's stream (region 16) and its `next` the cursor (region 18). -/
theorem ok_copyS :
    edgeOk2 ((131, inc 131) :: cpWin (inc 131)) copyS copyS 16 wCopyS.S0 (limW 40) = true ∧
    edgeOk2 [(134, .var 121)] copyS cntS 16 wCopyS.S1 (limW 40) = true ∧
    (∀ o ∈ [0, 8, 16, 24], ∀ i < 8, findWrite 17 (o + i) wCopyS.S0.mem = some (.load 16 o 8, i)) ∧
    (∀ i < 8, findWrite 17 (32 + i) wCopyS.S0.mem = some (.load 18 0 8, i)) ∧
    (∀ o ∈ [0, 8, 16, 24], ∀ i < 8, findWrite 17 (o + i) wCopyS.S1.mem = some (.load 16 o 8, i)) ∧
    (∀ i < 8, findWrite 17 (32 + i) wCopyS.S1.mem = some (.load 18 0 8, i)) := by
  heavy_decide

end

end ProverX64V3Clmul.Execute.SegRun.Worker
