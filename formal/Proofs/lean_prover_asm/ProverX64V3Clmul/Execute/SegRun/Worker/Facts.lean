module

public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Model.HashTable.Rehash
public import ProverAsm.Witness.X64.Tramp.Run.Kit
public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainSyms
public import ProverX64V3Clmul.Execute.WalkMem.RowsMove
public import ProverX64V3Clmul.Hints.Words

/-!
# The segment worker (x86-64): what each cut carries

The worker as a table of cuts (`Cfg.spec2`): `node j` the cut, `fact c j` its facts, `μ c j` the
measure each edge lowers. Every cut's heap part is `Call.H` (what the runtime may hand out, the page
pointers' `Vec`, the slots).

Inside segment `cc` (from its head to `outW`) every fact has `InSeg c g cc xb F d`: `lo ≤ cc < hi`,
the closures' ghosts (`Ghosts`), the direction flag clear, and `Mid`: the done segments as
`Between` has them, the runtime with the segment's own live blocks `xb` too, memory as at the entry
but in `Heapish`, the stack, and the writes of segments `lo` to `cc` (`SegW`), and segment `cc`'s
own cells holding `F`'s values.

The facts, by phase:

- the head (`Ph`, `Head.lean`);
- the cursors (`PredG`: `n`, the prediction's `u32` words; `LoopG`: the steps' and cursors'
  pointers; `WinG`: a loop's windows; `Filled`: a block holds iteration `k`'s first cursors):
  `Pa1`, `Pv1`, `Po1` for `start(a)`'s block, `Pa2`, `Pv2`, `Po2` for `start(b)`'s;
- `Prediction::args` (`Curs`: both blocks filled, or none; `SeedsAt`: the seeds' table):
  `PpA` before, `PpB` after;
- the `retain` loops (`Iter`: hashbrown's full-bucket iterator after `v` full buckets of the
  table `t0`; `BodyAt`: the table's control bytes and entries; `retainTo`; `retCells`): `Pg0` at
  the first group, `Prt`, its per-cut extras `RtCur`, `RtKey`, `RtCopy`, `RtErase`, `RtDel`,
  `RtMir`;
- `Prediction::own`: `PpO`;
- the streams, the counts, `walk::<Segment>`: `PmS`, `PcS`, `PcC`, `PpW`;
- the output: `Pout` at each cut of the output path, `PoutW` at `outW` (`Between` at `cc + 1`).

`μ`: `(hi - c) · 2 ^ 160` for the segments left, the phase `(60 - j) · 2 ^ 150` (one phase per
`retain` loop), and in a loop the entries left (`2 ^ 64 - i`) or, in a `retain` loop, the full
buckets left (`2 ^ 80` each), the step in the loop's cycle (`2 ^ 68` each) and the groups left.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)

open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)

open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable predArgs foldHash)

open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy ctrlLen bucketAt)

open ProverX64V3Clmul.Execute.SegRun

open ProverX64V3Clmul.Execute.SegRun.Args (SeedTableAt cellTableBlock)

@[expose] public section

variable {T : Type}

/-! ## The segment's values -/

namespace Call

end Call

/-! ## The cursors -/

section

variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels]

end

/-! ## The seeds -/

section

variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels]

end

/-! ## The `retain` loops -/

/-- Group `G`'s full buckets, as hashbrown's `match_full` bitmask: bit `j` for bucket `16 G + j`. -/
def fullBits (t : RawTable Nat Cell) (G : Nat) : Nat :=
  ((List.range 16).map fun j ↦
    if 16 * G + j ≤ t.mask ∧ t.Full (16 * G + j) then 2 ^ j else 0).sum

section

variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels]

end

/-! ## `Prediction::own` -/

section

variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels]

end

/-! ## The table of cuts -/

section

variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels]

end

end

@[expose] public section

variable {T : Type} [GPowTable T] [SharedGPowTable T] [Host]

end

end ProverX64V3Clmul.Execute.SegRun.Worker
