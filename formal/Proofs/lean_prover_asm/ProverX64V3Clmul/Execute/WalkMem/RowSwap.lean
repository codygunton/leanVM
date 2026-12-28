module

public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held
public import ProverX64V3Clmul.Execute.WalkMem.E2.Put
public import ProverX64V3Clmul.Execute.WalkMem.E5.Read
public import ProverX64V3Clmul.Execute.WalkMem.KeccakData
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.MemCall
public import ProverX64V3Clmul.Execute.WalkMem.RowPush
public import ProverX64V3Clmul.Execute.WalkMem.RowsAppend
public import ProverX64V3Clmul.Execute.WalkMem.StepTrans

/-!
# A push that changes the rows' blocks (x86-64)

`On.of_rows` (`RowHeld.lean`) puts the loop back together after a push in place: the rows' blocks
the same. A push into a new chunk (`RowChunk.lean`) changes them: the runtime hands out the new
chunk and perhaps moves the chunks' `Vec`. `On.of_rowBlocks` is the loop after such a run: the
blocks `Ob` (the old `Vec`'s) leave, the blocks `N` (the new `Vec`'s, the chunk) come, each an old
one or fresh (each byte the runtime's, unmapped or `Ob`'s), the others `KB` stay; memory changed
where the runtime owned it, where it was unmapped, in `Ob`, on the callees' stack, in the handler's
spills (`OpScratch`), in the `RowSet` and in `N` (`hW`). The argument is `Held.of_call`'s
(`MemCall.lean`) for the rows' blocks: a fresh block is apart from every region with none of
those bytes (`Safe`, `apart_of_fresh`).

The argument is one lemma, `On.of_swap`, for any object the run changes (the bytes `X` it writes
and the object's facts after the run as its data) and with the run also given back temporary
blocks `T` (`TempOff`: handed out after the op's entry, so apart from all `Held` reads); its
`Step` without temporary blocks is `Step.of_swap`. `On.of_rowBlocks` and `On.of_lanes`
(`E5/Pre/LanesHeld.lean`) are its instances, `On.of_free` (`TempBlocks.lean`) too.

- `On.heldReads_safe`: a byte `Held` reads is data memory, not the runtime's, off the callees'
  stack.
- `frame_mono_fresh`: a run's `Frame` with its writes counted among the runtime's or
  unmapped bytes.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open LeanVM.Semantics (KeccakState)

open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf)

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt not_isNone_of_isSome
  isNone_of_kept)

open ProverX64V3Clmul.Hints (TableMem inRange_off0 tableLabel tableBytes)

open ProverX64V3Clmul.Execute.SegRun (linkBucket)

open ProverX64V3Clmul.Runtime (inRange_iff)

open ProverAsm.Model.Hints (babyTable)

public section

section

variable [Host] {c : Ctx} {s : LS}

/-- The callees' stack below `R` does not wrap. -/
theorem On.stack_noWrap {L : Nat} {m : MachineData} (h : On c s L m) :
    NoWrap (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) ∧
      (c.R - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) := by
  obtain ⟨hS, hR⟩ := h.stackN
  have e := toNat_sub_of_le hS
  refine ⟨?_, e⟩
  unfold NoWrap; rw [e]; omega

end

end

end ProverX64V3Clmul.Execute.WalkMem
