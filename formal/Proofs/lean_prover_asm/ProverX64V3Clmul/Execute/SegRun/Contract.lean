module

public import ProverX64V3Clmul.Shim.Spec
public import ProverX64V3Clmul.Execute.SegRun.Repr
public import ProverX64V3Clmul.Pool.FinishCall.Cut
public import ProverX64V3Clmul.Pool.FinishCall.FixHead
public import ProverAsm.Model.Segments.SegMachine
public import Bridge.ProverX64V3Clmul.Code.Execute.PredictionOwn

/-!
# `segments::run` before `finish`: the contracts (x86-64)

`segments::run` (`Execute.SegmentsRun.code`, `segments.rs:192`) inlines `predict`,
`unseen_is_empty`, `dispatch`, `merge` and `finish`. The proof of its machine code splits at
`finish`'s first block (`.LSegmentsRun_567`, directive `3625`): `ProverX64V3Clmul.Pool.FinishCall`
proves the code from there on the cut's facts (`HeadPre`, `FixOuts`); the code before it
establishes them. This module states what each part of the code before the cut proves, and the
contracts of the callees that no other module states.

The code before the cut, by directive:

- `1`-`1902`: the walks to `Stop::First` and to the loop's iterations 1 to `FIRST` (calls of
  `walk::<Mem>`), iteration 1's frame, `predict` (its loop over the offsets, `F64::inv`), the
  qualification, the checks of the predicted starts (`Prediction::args`), `unseen_is_empty`
  (`Prediction::own`), `m.reserve(reach)` and `m.g.grow_to(reach)`.
- `1903`-`2005`: `dispatch`'s set-up: `par_lo` (`Prediction::own`), `m.page_ptrs()`, the g-power
  table taken (`GPow::new(0)`), the outputs' `Vec<Option<Out>>`.
- `2006`-`2130`: the pool's dispatch of the segment worker (`Runtime/Publish.lean`'s publication,
  `drain`, `Runtime/Join.lean`'s join), or the worker inline with fewer than two threads.
- `2131`-`2201`: the outputs collected in place into `Vec<Out>`: a `None` drops the rest and fails.
- `2241`-`3624`: `merge` of each output in serial order (`Mem::grow`, `Mem::link`, `Mem::spread`,
  `Mem::conflict`, the links' `reserve_rehash`): a failed check fails the dispatch; after the last,
  the cut.

The segment worker is the job's trampoline (`ExecuteRunShim`) and the closure it calls
(`ExecuteRunClosure0`, `map_collect`'s, which calls `walk::<Segment>`): for each segment `c` of its
range it puts the predicted arguments of the segment's first frame in place, builds the segment
and its run, walks, and writes output `c` (`SegDone`).

The representations (`MemAt`, `RunAt`, `PredAt`, `ArgsAt`, `OutAt`) are `Repr.lean`'s.
-/

namespace ProverX64V3Clmul.Execute.SegRun

open ProverX64V3Clmul.Shim (SpecOrAlloc)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters
open ProverAsm.Model.Execute (Cell Mem Run Plan WalkState ExecError GPowTable)
open ProverAsm.Model.Segments (Prediction Arg Segment Over SegOut SharedGPowTable segMachine segOut
  Walk RunSegs mergeAll low memCell inRange)
open ProverX64V3Clmul.Pool.FinishCall (FixOuts)
open ProverX64V3Clmul.Pool.FinishCall.Fix (HeadPre)

@[expose] public section

/-! ## `Prediction::own` -/

/-- Iteration `k`'s predicted frame in `u32` arithmetic (`segments.rs:86`, `j as u32 * stride`). -/
def fp32 {A : Type} (p : Prediction A) (k : Nat) : Nat := (p.at2.fp + (k - 2) * p.stride) % 2 ^ 32

/-- Iteration `k`'s predicted `next_free` in `u32` arithmetic. -/
def nf32 {A : Type} (p : Prediction A) (k : Nat) : Nat := (p.at2.nextFree + (k - 2) * p.dnf) % 2 ^ 32

/-- `Prediction::own(a, b)` (`segments.rs:116`): `start(a).fp.max(LOW)..start(b).fp.max(LOW)` and
the same of `next_free`, the four `u32` in order. -/
def own32 {A : Type} (p : Prediction A) (a b : Nat) : List Nat :=
  [max (fp32 p a) low, max (fp32 p b) low, max (nf32 p a) low, max (nf32 p b) low]

/-- **`own32` is the model's ownership** (`Prediction.Owns`, `segInit`'s `own`) where the predicted
frames and heaps of iterations `a` and `b` fit in a `u32`, as `reach < MAX_CELLS` and the reserved
frames give at a dispatch. -/
theorem own32_eq {A : Type} (p : Prediction A) (a b : Nat) (hfa : (p.start a).fp < 2 ^ 32)
    (hfb : (p.start b).fp < 2 ^ 32) (hna : (p.start a).nextFree < 2 ^ 32)
    (hnb : (p.start b).nextFree < 2 ^ 32) :
    own32 p a b = [max (p.start a).fp low, max (p.start b).fp low,
      max (p.start a).nextFree low, max (p.start b).nextFree low] := by
  simp only [own32, fp32, nf32, Prediction.start] at hfa hfb hna hnb ⊢
  rw [Nat.mod_eq_of_lt hfa, Nat.mod_eq_of_lt hfb, Nat.mod_eq_of_lt hna, Nat.mod_eq_of_lt hnb]

/-- `Prediction::own`'s frame: six pushes, 72 bytes of locals, the return slot of its calls. -/
def ownFrame : Nat := 128

/-- `Prediction::own`'s constant `.LCPI496_0`: `LOW`, the `u32` `65536`, read by `vpbroadcastd`. -/
def ownLowLabel : Label := ".LCPI496_0"

/-- `n` bytes at `a` that `Prediction::own` reads, for a call with `S` bytes of stack below its
frame: data memory, not wrapping, apart from the stack (`S + ownFrame` bytes below RSP and the
return address) and none of them the runtime's. -/
def OwnArea [Kraken.Labels] (S : Nat) (σ : RtState) (m : MachineData) (a : BitVec 64) (n : Nat) :
    Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧
    (∀ i < n, ¬ scratchRet m (S + ownFrame) (a + BitVec.ofNat 64 i)) ∧
    ∀ i < n, ¬ σ.own (a + BitVec.ofNat 64 i)

/-- **`Prediction::own`'s precondition**, the runtime at `σ`, the prediction `p` (its cursors'
`Vec`s `hc`, `hd`): the runtime's precondition with `S` bytes for the callees (`malloc`, `free`)
below the frame; the direction flag clear and RSP `8` modulo `16` (the System V ABI at a call; the
code spills to its locals by `vmovdqa`); RSI the prediction (`PredAt`) and RDI the result's 16
bytes, data memory that does not wrap, apart from the stack, the runtime's memory, its GOT slots
and the live blocks; the prediction's 96 bytes, the two cursor arrays and `LOW` (holding `65536`)
read-only areas (`OwnArea`) apart from the result; RDX `a` and RCX `b`, at least `2`; the cursors
fewer than `2 ^ 60`. -/
structure OwnPre [Kraken.Labels] {A : Type} (rt : Runtime) (S : Nat) (σ : RtState)
    (p : Prediction A) (hc hd : VecHdr) (m : MachineData) : Prop where
  rt : RtPre rt (S + ownFrame) σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  pred : PredAt m.dmem (reg m .rsi) hc hd p
  out : Mapped m.dmem (reg m .rdi) 16
  outNoWrap : NoWrap (reg m .rdi) 16
  outStack : Apart (reg m .rdi) 16 (rspOf m - BitVec.ofNat 64 (S + ownFrame)) (S + ownFrame + 8)
  outOwn : NotOwned σ [(reg m .rdi, 16)]
  outGot : GotApart (reg m .rdi) 16
  predArea : OwnArea S σ m (reg m .rsi) predBytes
  cursArea : OwnArea S σ m hc.ptr (8 * p.at2.cursors.length)
  dcurArea : OwnArea S σ m hd.ptr (8 * p.dcur.length)
  low : OwnArea S σ m (addrOf ownLowLabel) 4
  lowBytes : BytesAt m.dmem (addrOf ownLowLabel) [0, 0, 1, 0]
  outPred : Apart (reg m .rdi) 16 (reg m .rsi) predBytes
  outCurs : ∀ i < 8 * p.at2.cursors.length, ¬ InRange (reg m .rdi) 16 (hc.ptr + BitVec.ofNat 64 i)
  outDcur : ∀ i < 8 * p.dcur.length, ¬ InRange (reg m .rdi) 16 (hd.ptr + BitVec.ofNat 64 i)
  outLow : Apart (reg m .rdi) 16 (addrOf ownLowLabel) 4
  a2 : 2 ≤ (reg m .rdx).toNat
  b2 : 2 ≤ (reg m .rcx).toNat
  cursors : min p.at2.cursors.length p.dcur.length < 2 ^ 60

/-- **`Prediction::own`'s postcondition**: the runtime goes to `σ'` with the same live blocks
(the cursors' scratch `Vec`s are freed), memory changes only in the result's 16 bytes (`RtPost`),
which hold `own32 p a b` and which the runtime does not own (it owns only what it owned or what
was not data memory), the direction flag stays clear, and the hole is left alone (`HoleKept`). -/
def OwnPost [Kraken.Labels] {A : Type} (rt : Runtime) (S : Nat) (σ : RtState) (p : Prediction A)
    (m m' : MachineData) : Prop :=
  ∃ σ' : RtState, RtPost rt (S + ownFrame) σ σ' (InRange (reg m .rdi) 16) m m' ∧
    (∀ a, σ'.own a → σ.own a ∨ (m.dmem.get? a).isNone) ∧
    (∀ b, b ∈ σ'.live ↔ b ∈ σ.live) ∧
    (∀ i (hi : i < 4), WordAt m'.dmem (reg m .rdi + BitVec.ofNat 64 (4 * i)) 4
      ((own32 p (reg m .rdx).toNat (reg m .rcx).toNat)[i]'(by simp [own32]; omega))) ∧
    m'.df = false ∧ HoleKept m m'

/-- **The contract of `Prediction::own`**, given `malloc`'s and `free`'s: it stops only on an allocation failure
(`capacity_overflow` needs `2 ^ 60` cursors, which `OwnPre.cursors` excludes). -/
def OwnSpec [Host] {A : Type} (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (p : Prediction A) hc hd, SpecOrAlloc (Kraken.label! PredictionOwn.entryLabel)
    (OwnPre rt S σ p hc hd) (OwnPost rt S σ p)

/-! ## The segment worker -/

section Worker

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- The segment worker's job's vtable (`map_collect`'s closure in `dispatch`, `dyn Fn(usize, usize)`:
no drop, size `8`, align `8`, then `call_once` the shim `ExecuteRunShim` at `24`, `call_mut` and
`call` the closure `ExecuteRunClosure0` at `32` and `40`), which the dispatch writes to the job at
`520` (`.LBB485_283`) and whose `call` word the pool's `drain` calls (`ExecOnce.SegWorkerVtAt`). -/
def segWorkerVt : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.13"

/-- Output `c`'s address among the outputs at `base`. -/
def slot (base : BitVec 64) (c : Nat) : BitVec 64 := base + BitVec.ofNat 64 (outBytes * c)

/-- **Output `c` holds the segment's result `r`** (`Option<Out>`, whose `None` is the niche `-1` in
the run's first word): `none`, or an out `g` (`OutAt`). -/
def SlotAt (d : DataMem) (o : BitVec 64) : Option SegOut → Prop
  | none => WordAt d o 8 (2 ^ 64 - 1)
  | some g => ∃ x : OutHdrs, OutAt d o x g

/-- **Segment `c` ran** (`segments.rs:306-349`) in memory `d'`, from the run `s` at the first
segment's start, as the model's segment machine runs it: the walk of `segMachine plan` from its
start (`segInit`) to the stop of iteration `bs[c+1]` ends in `r`; output `c` holds `segOut r`; and
if the segment ran to its stop, every cell the segment owns (`Owns`), in the pages `pg`, holds the
cell of the walk's memory.

The worker's precondition (stated with its proof) allows the reads of `cpu::hints`' `TABLE`: a
segment's `g_log_below` reaches `bounded_dlog`, which reads `TABLE`'s `Once` word and, once built,
its table (`agent://CpuHints2`'s `TableBuilt`, `DlogSpec`; std's `Once::call` is `OnceCallSpec`). -/
def SegDone (plan : Plan) (s : WalkState T) (p : Prediction Arg) (bs : List Nat) (c : Nat)
    (base : BitVec 64) (pg : Nat → BitVec 64) (d' : DataMem) : Prop :=
  ∃ r, Walk (segMachine plan).interp (p.stop (bs.getD (c + 1) 0)) ((segMachine plan).init s p bs c)
      r ∧
    SlotAt d' (slot base c) ((segOut (segMachine plan) r).map (·.2)) ∧
    ∀ x g, segOut (segMachine plan) r = some (x, g) →
      ∀ k, p.Owns (bs.getD c 0) (bs.getD (c + 1) 0) k → CellAt d' (cellAddr pg k) (x.1.cells k)

end Worker

/-! ## The cut at `finish` -/

section Cut

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **Segment `g` after its merge** into memory `m` (`segments.rs:399-411`): each overlay cell's
`delta` is what memory's count is past the count the segment found, but in the next segment's
first frame (`held`), which the merge skips; its links taken into memory (`mem::take`, which
leaves `RawTable::NEW`). -/
def mergedSeg (m : Mem T) (g : SegOut) (last : Bool) : Segment :=
  let held := if last then (0, 0) else g.2.1.next
  { g.2.1 with
    overlay := fun c ↦ (g.2.1.overlay c).map fun o ↦
      if inRange held c then o else { o with delta := (memCell m c).count - o.init }
    links := fun _ ↦ [] }

/-- The memories the merges start from: `ms[0]` the shared memory after the segments, `ms[c+1]`
the memory after merging segment `c`. -/
def mergeMems (plan : Plan) (p : Prediction Arg) (bs : List Nat) (segs : Nat) :
    Nat → WalkState T → List SegOut → List (Mem T)
  | _, s, [] => [s.1]
  | c, s, g :: gs =>
    match (segMachine plan).merge s g p (bs.getD (c + 1) 0) (Nat.beq (c + 1) segs) with
    | some s' => s.1 :: mergeMems plan p bs segs (c + 1) s' gs
    | none => [s.1]

/-- **What the code before the cut establishes at the cut** (`.LSegmentsRun_567`, directive
`3625`), for the dispatch of the loop predicted by `p` with bounds `bs` from the run `s0` (after
`m.reserve(reach)` and `m.g.grow_to(reach)`), with run's frame at `R`:

- `head`, `outs`: `finish`'s cut facts (`ProverX64V3Clmul.Pool.FinishCall`): the frame's count `L`
  and base of the outputs and the thread's `IN_TASK` (`HeadPre`), and each output's fixups and
  overlay (`FixOuts`, whose `fx k` are the counts' addresses and the overlay's deltas);
- `segs`: the segments ran, all to their stops (`RunSegs` to `some (s', gs)`), `L` of them;
- `merged`: their merges in serial order succeeded (`mergeAll` to `some w`);
- `slots`: output `k` holds `gs[k]` with its overlay's deltas the merge's (`mergedSeg`);
- `mem`, `run`: `Mem` at `ma` and `Run` at `ra` hold the merged state's (`w`).

`FixOuts`'s `segs` field is then `slots`' `SegFixupsAt` reading: the obligation is that the
`SegFixupsAt` it names is of `mergedSeg`. -/
structure AtCut [Kraken.Labels] (plan : Plan) (s0 : WalkState T) (p : Prediction Arg)
    (bs : List Nat) (R it base ma ra : BitVec 64) (L Tn : Nat)
    (fx : Nat → List (BitVec 64 × Nat)) (segBytes : BitVec 64 → Prop) (d : DataMem) : Prop where
  head : HeadPre R it base L Tn d
  outs : FixOuts fx base L segBytes d
  model : ∃ (s' : WalkState T) (gs : List SegOut) (w : WalkState T),
    RunSegs (segMachine plan) p bs 0 s0 (some (s', gs)) ∧ gs.length = L ∧
    mergeAll (segMachine plan) p bs (bs.length - 1) 0 s' gs = some w ∧
    (∀ k g, gs[k]? = some g → ∃ x : OutHdrs, OutAt d (slot base k) x
      (g.1, mergedSeg ((mergeMems plan p bs (bs.length - 1) 0 s' gs).getD k s'.1) g
        (Nat.beq (k + 1) L), g.2.2)) ∧
    (∃ h pg ctrl t, MemAt d ma h pg ctrl t w.1) ∧
    (∃ hs es hc pcs, RunAt d ra hs es hc pcs w.2.1)

end Cut

end

end ProverX64V3Clmul.Execute.SegRun
