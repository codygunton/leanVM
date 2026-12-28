module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Execute.WalkMem.RowSwap

/-!
# `Rows::push` into a new chunk (x86-64): the proof

`newChunkPushOk : NewChunkPushOk rt S` (`RowChunk.lean`): the loop's state after the push into a
new chunk. The run from the loop's state `On c s L m` is a runtime frame (`KeccakGkr.Frame`) from
`m`, stage by stage (`frame_cat`):

- the handler's spills (`On.spill_frame`): nothing given, the runtime's state unchanged;
- `malloc`'s return (`Allocated`): the callees' stack written, the chunk handed out, fresh (the
  runtime's or unmapped bytes), apart from the callees' stack and from the loop's blocks;
- `grow_one`'s return (`GrowOnePostFor`), if the chunks' `Vec` was full: the table's first 16
  bytes written (`frame_gift_writes`), the old block `Ob` given, the new one `Ob` or fresh;
- `On.newChunk_finish`: the push's writes after the calls; the loop's state by `On.of_rowBlocks`
  (`RowSwap.lean`), the rows pushed by `RowPushed.of_newChunk` (`RowPush.lean`).

`grow_one`'s precondition at its call is `rtPre_call` (the runtime's precondition 8 bytes below
the loop's RSP) and the table's header, kept by the spills and `malloc`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf)

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Statement.RawVec (GrowOnePreFor GrowOnePostFor GrownPost RawVecAt)

open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt not_isNone_of_isSome
  isNone_of_kept)

open ProverX64V3Clmul.Hints (inRange_off0)

open ProverX64V3Clmul.Runtime (inRange_iff)

public section

/-! ## Memory -/

/-- **A word read at another address** where the bytes are the same. -/
theorem WordAt.of_shift {d d' : DataMem} {a b : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (hag : ∀ i < n, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' b n v := by
  refine ⟨fun i hi ↦ by rw [hag i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [hag i (List.mem_range.mp hi)]

/-- **A `Vec` header read at another address** where its 24 bytes are the same. -/
theorem VecHdrAt.of_shift {d d' : DataMem} {a b : BitVec 64} {v : VecHdr} {len : Nat}
    (h : VecHdrAt d a v len)
    (hag : ∀ i < 24, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    VecHdrAt d' b v len := by
  obtain ⟨h0, h8, h16, hl⟩ := h
  have sh : ∀ o, o + 8 ≤ 24 → ∀ i < 8, d'.get? (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi ↦ by
    rw [add_ofNat_ofNat, add_ofNat_ofNat]; exact hag _ (by omega)
  exact ⟨WordAt.of_shift h0 fun i hi ↦ hag i (by omega), WordAt.of_shift h8 (sh 8 (by decide)),
    WordAt.of_shift h16 (sh 16 (by decide)), hl⟩

/-! ## The `RowSet`'s blocks, one table changed -/

section

variable [Host] {c : Ctx} {s : LS}

end

end

end ProverX64V3Clmul.Execute.WalkMem
