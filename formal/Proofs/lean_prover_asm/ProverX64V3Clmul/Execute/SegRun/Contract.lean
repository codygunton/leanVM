module

public import ProverX64V3Clmul.Execute.SegRun.Repr
public import ProverX64V3Clmul.Pool.FinishCall.Cut
public import ProverX64V3Clmul.Pool.FinishCall.FixHead
public import ProverAsm.Model.Segments.SegMachine

/-!
# `segments::run` before `finish`: what holds at `finish`'s first block (x86-64)

`segments::run` (`Execute.SegmentsRun.code`, `segments.rs:192`) inlines `finish`, whose first block is directive `3625`
(`.LSegmentsRun_567`). `AtCut` is what the code before it leaves there for the fixups' and the counts' passes: `HeadPre`, `FixOuts`, the
segments' runs and their merge. The representations (`MemAt`, `RunAt`, `OutAt`) are `Repr.lean`'s.
-/

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters
open ProverAsm.Model.Execute (Cell Mem Run Plan WalkState ExecError GPowTable)
open ProverAsm.Model.Segments (Prediction Arg Segment Over SegOut SharedGPowTable segMachine segOut
  Walk RunSegs mergeAll low memCell inRange)
open ProverX64V3Clmul.Pool.FinishCall (FixOuts)
open ProverX64V3Clmul.Pool.FinishCall.Fix (HeadPre)

@[expose] public section

/-! ## `Prediction::own` -/

/-- `Prediction::own`'s constant `.LCPI496_0`: `LOW`, the `u32` `65536`, read by `vpbroadcastd`. -/
def ownLowLabel : Label := ".LCPI496_0"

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
