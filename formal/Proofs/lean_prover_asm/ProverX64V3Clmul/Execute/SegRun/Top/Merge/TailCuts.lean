module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EventCuts

/-!
# `merge`'s counts and run in `segments::run` (x86-64): the cuts

From `3480` (`.LSegmentsRun_544`) the merge makes the overlay's counts serial
(`segments.rs:429-436`, the model's `putCount`): for each overlay cell whose count an access
changed (`o.cell.count != o.init`) and not in `held`, `m.at(cell).count = o.cell.count + o.delta`
(`Mem::grow` past `used`; the page index past the pages is the panic `5091`, dead) and
`m.counts = max(m.counts, ..)`; then `m.counts = max(m.counts, seg.counts)`, the run's `fp`,
`next_free` and cursors set to the end's (`end.cursors` from `A`, at `128`, eight-byte entries into
the streams' `next`, at most the streams' count), `A` freed, and the next output (`3620`): `2241`
or, past the last, `finish` (`3625`).

The templates name registers by their atoms (`Merge.EventCuts`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (sc)

@[expose] public section

/-- `3480`: the overlay's first group (region 14, 16-aligned, read-only). -/
def cCounts0 : Cut2 :=
  sc 3480 [] (words := mw) (rs := [outR, (46, 16)]) (al := [outAl, (ovC, 14, 0)]) (ro := [14])
    (bnds := [alignFact 14 16])

/-- `3500` (`.LSegmentsRun_548`): the next group at R12 (region 14, 16-aligned, read-only). -/
def cCountGroup : Cut2 :=
  sc 3500 [] (words := mw) (rs := [outR, (46, 16)]) (al := [outAl, (.reg .r12, 14, 0)]) (ro := [14])
    (bnds := [alignFact 14 16])

/-- `3511`: the bucket, 48 bytes ending at `R15 + RAX` (read-only); a call from it (`Mem::grow`) returns to `3550`. -/
def cCountBucket : Cut2 :=
  sc 3511 [] (words := mw) (rs := [outR, (46, 48)]) (al := [outAl, (.bin .add .W64 (.reg .r15) (.reg .rax), 14, 48)])
    (ro := [14]) (ret := 3550) (bnds := evAligned)

/-- `3536`: the page slot at `RCX + 8 · RDI`. -/
def cCountPg : Cut2 := evPg 3536 .rcx

/-- `3539`: the cell at `RCX + RAX` (region 14); RDX the `Mem`. -/
def cCountCell : Cut2 :=
  sc 3539 [] (words := mw) (rs := [outR, (46, 32)])
    (al := [outAl, (.bin .add .W64 (.reg .rcx) (.reg .rax), 14, 0),
      (.bin .add .W64 (.reg .rax) (.reg .rcx), 14, 0), (.reg .rdx, 3, 0)]) (bnds := evAligned)

/-- `3584` (`.LSegmentsRun_560`): four cursors at a time: the streams' window (128 bytes from RDI)
and `A`'s (32 bytes at `A + 8 · RSI`, read-only). -/
def cCurs4 : Cut2 :=
  evT 3584 [15] [(128, [(.reg .rdi, 0)]), (32, [(.bin .add .W64 (fl 128 8) (x8 (.reg .rsi)), 0)])]

/-- `3607` (`.LSegmentsRun_563`): one cursor: the stream's `next` (8 bytes at RCX) and `A`'s entry
(at `RDX + 8 · RSI`, read-only). -/
def cCurs1 : Cut2 :=
  evT 3607 [15] [(8, [(.reg .rcx, 0)]), (8, [(.bin .add .W64 (.reg .rdx) (x8 (.reg .rsi)), 0)])]

/-- The tail's joins: `3496` (`.LSegmentsRun_547`, the group's mask tested), `3526`
(`.LSegmentsRun_553`) and `3550` (the cell's page next), `3551` (`.LSegmentsRun_556`, the counts'
maximum, the run's registers and cursors next), `3614` (`.LSegmentsRun_564`, `A` freed next),
`3620` (`.LSegmentsRun_566`, the next output): `evJ`. -/
def tailJoins : List Nat := [3496, 3526, 3550, 3551, 3614, 3620]

/-- The cuts of the tail. -/
def tailCuts : List Nat :=
  [2241, 3496, 3500, 3511, 3526, 3536, 3539, 3550, 3551, 3584, 3607, 3614, 3620, 3625, 5091]

/-! ## The failures' cleanup

The frees at `4332`, `4339`, `4364`, `4370` and `4794` are `Merge.FailWalks`'. -/

/-- `4781` (`.LSegmentsRun_526`): a conflict's error dropped (`drop_glue`), then `A`. -/
def sErrDrop : SState :=
  { initRo [] [2456] [(.rsp, .ptr 0 8)] [] [] with bounds := [alignFactAt 0 808 16] }

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
