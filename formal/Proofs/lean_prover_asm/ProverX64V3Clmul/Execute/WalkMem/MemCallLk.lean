module

public import ProverX64V3Clmul.Execute.SegWalk.Swap
public import ProverX64V3Clmul.Execute.WalkMem.MemCall

/-!
# `walk::<Mem>`'s handlers: the loop's state after a call on the `Mem` (x86-64)

A handler calls the `Mem`'s functions (`Mem::grow`, `Mem::spread`, `Mem::link`, `Mem::conflict`,
and the g-power table's `GPow::extend`, `GPow::log_miss`, `Index::insert`) by MemCallees' contracts
(`WalkMem/Callees.lean`): from `On.memCallPre`, a call returns in `MemCallPost`, the `Mem` in
memory as `MemHeld`. `Held.of_call` puts the loop's `Held` back together: the new `Mem` and its
blocks, the runtime's new state and `TABLE`, the rest of the loop's objects where memory agrees.

The argument is about the regions: the loop's regions are the others (`others`: the frame, the
result, the `Run`, the `Vec<Lanes>` and the other blocks) and the `Mem`'s (`memRegions`), up to
order (`regions_perm`). A new block of the `Mem`'s, or of `TABLE`'s, is fresh: each of its bytes
was the runtime's, unmapped or an old block's of the `Mem`'s (`apart_of_fresh`), so it is apart
from every region that had none of those (`Safe`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Execute.SegRun (runBytes walkResBytes)

open ProverX64V3Clmul.Hints (GPowHdr tableNew TableStep OffTable TableMem tableLabel tableBytes
  lookupLabels vtableLabel)

open ProverAsm.Model.Hints (GPow babyTable)

open ProverX64V3Clmul.Hints (inRange_off0)

public section

variable {d d' : DataMem}

/-- The walk's read-only data are not empty. -/
theorem roData_pos [Kraken.Labels] : ∀ q ∈ roData, 0 < q.2 := by
  intro q hq
  simp only [roData, keccakRoLabels_eq, jtSize, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (⟨t, ht, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨l, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
  · interval_cases t <;> simp
  all_goals simp

end

end ProverX64V3Clmul.Execute.WalkMem
