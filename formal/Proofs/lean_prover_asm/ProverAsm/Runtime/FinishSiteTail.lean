module

public import ProverAsm.Runtime.FixupsTable
public import ProverAsm.Runtime.Sites.Cpu

/-!
# `segments::finish`'s dispatches on the machine

`cpu::segments::finish` makes two dispatches, which the pinned prover inlines into `finish`:

- **the fixups** (`for_each_mut(outs, …)`, vtable `.Lanon.fa7bb112913a791c48da4d7d7df50f96.21`):
  the environment's word at `data` is `e`, and `e + 8` holds the chunk view of the `L` segments'
  outputs at `base` (584 bytes each), `w` to a chunk; task `t` runs the segments of its chunk
  `[w·t, min (w·(t + 1)) L)`. Segment `k` adds to each count its fixups name the delta its overlay
  holds, a `u32` read-modify-write (`segFix`): `fx k` is each fixup's count's address and the
  delta the overlay's hash table holds for its cell, which the invariant ties to the segment's
  bytes (`FixupsInv.segs`, `SegFixupsAt`: the fixups, the rows, and a table holding the overlay,
  where hashbrown's lookup finds each cell, `RawTable.find_of_mem`);
- **the count pass** (`chunks_mut(run.bytecode_count, 4096, …)`, vtable
  `.Lanon.fa7bb112913a791c48da4d7d7df50f96.22`): the environment's word at `data` is `e`, `e`
  points to the closure's reference to its reference to the `Vec` of the `K` segments' count arrays
  (`seg k`), and
  `e + 8` holds the chunk view of the run's `P` counts at `tot`, `4096` to a chunk; task `t` makes
  the counts of the pcs `j` of its chunk serial (`slotScan`): `(c, total) = (total, total + c)` over
  the segments in order, the `u32` sums wrapping, as `scanCounts` on the words (`slotNew`).

In both, each element (a segment, a pc's `K + 1` counts) writes and reads only its own words, the
elements' words are apart (`FixupsApart`, `CountsApart`), and the tasks are chunks of elements
(`rangeTask`, `chunkLo`, `chunkHi`): the claims are confined, race-free and commute
(`TaskRegions`).

`finishFixups_site`, `finishCounts_site`: under `DrainSpecRaceFree` and the trampoline's contract
(`JobSpec`), `drain` leaves each element's words as the element alone leaves them, and every other
byte as it was, outside the scratch stack and the counter. `finishCounts_site_model` and
`finishFixups_site_model`: those words are the model's of `ProverAsm.Runtime.Sites.Cpu`, on the
memory's values (`finishCounts_deterministic`, `finishFixups_deterministic`).
-/

namespace ProverAsm.Runtime
open NativeRustcX64
open Classical
@[expose] public section
/-- The vtable of the fixups' job (`.LBB485_567`'s publication writes it to the job). -/
def fixVt : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.21"
/-- The vtable of the count pass's job. -/
def cntVt : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.22"
/-- The jump table's targets, by the table's discriminant (`Xor`, `Mul`, `Set`, `Deref`, `Jump`,
`Keccak`): the arms of `Row::count` in the trampoline. -/
def fixupsArms : List Label :=
  [".LExecuteRunClosure02_19", ".LExecuteRunClosure02_25", ".LExecuteRunClosure02_29",
    ".LExecuteRunClosure02_36", ".LExecuteRunClosure02_40", ".LExecuteRunClosure02_44"]
end
end ProverAsm.Runtime
