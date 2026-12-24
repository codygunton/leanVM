module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EventCuts

/-!
# `merge`'s counts and run in `segments::run` (x86-64): the templates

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

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `3480`: the overlay's first group (16-aligned, read-only). -/
def sCounts0 : SState :=
  initRo [4] (seedRegions ++ [16]) [(.rsp, .ptr 0 8)] [] [alignFact 4 16]
    (seedAliases ++ [(ovCtrl, 4, 0)])

/-- `3496` (`.LSegmentsRun_547`): the group's mask tested. -/
def sCountNext : SState := evT [] []

/-- `3500` (`.LSegmentsRun_548`): the next group at R12 (16-aligned, read-only). -/
def sCountGroup : SState :=
  initRo [4] (seedRegions ++ [16]) [(.rsp, .ptr 0 8)] [] [alignFact 4 16]
    (seedAliases ++ [(.reg .r12, 4, 0)])

/-- `3511`: the bucket, 48 bytes ending at `R15 + RAX` (read-only). -/
def sCountBucket : SState :=
  evT [4] [(48, [(.bin .add .W64 (.reg .r15) (.reg .rax), 48)])]

/-- `3526` (`.LSegmentsRun_553`), `3550`: the cell's page next. -/
def sCountJoin : SState := evT [] []

/-- `3536`: the page slot at `RCX + 8 · RDI`. -/
def sCountPg : SState := sPg .rcx

/-- `3539`: the cell at `RCX + RAX`; RDX the `Mem`. -/
def sCountCell : SState :=
  { sCl .rcx .rax with aliases := (sCl .rcx .rax).aliases ++ [(.reg .rdx, 3, 0)] }

/-- The tail's slots: `free`'s. -/
def tailT (ro : List Nat) (ws : List (Nat × List (Sym × Int))) : SState :=
  gotAt (evT ro ws) (4 + ws.length) ["free"]

/-- `3551` (`.LSegmentsRun_556`): the counts' maximum, the run's registers and cursors next. -/
def sTail : SState := tailT [] []

/-- `3584` (`.LSegmentsRun_560`): four cursors at a time: the streams' window (128 bytes from RDI)
and `A`'s (32 bytes at `A + 8 · RSI`, read-only). -/
def sCurs4 : SState :=
  tailT [5] [(128, [(.reg .rdi, 0)]), (32, [(.bin .add .W64 (fl 128 8) (x8 (.reg .rsi)), 0)])]

/-- `3607` (`.LSegmentsRun_563`): one cursor: the stream's `next` (8 bytes at RCX) and `A`'s entry
(at `RDX + 8 · RSI`, read-only). -/
def sCurs1 : SState :=
  tailT [5] [(8, [(.reg .rcx, 0)]), (8, [(.bin .add .W64 (.reg .rdx) (x8 (.reg .rsi)), 0)])]

/-- `3614` (`.LSegmentsRun_564`): `A` freed next; `3620` (`.LSegmentsRun_566`): the next output. -/
def sTailEnd : SState := tailT [] []

/-- The cuts of the tail. -/
def tailCuts : List Nat :=
  [2241, 3496, 3500, 3511, 3526, 3536, 3539, 3550, 3551, 3584, 3607, 3614, 3620, 3625, 5091]

/-! ## The failures' cleanup -/

/-- `4364` (`.LSegmentsRun_519`): a conflict's or a spread's error (its block at `496`, if any;
the variant at `284`, a string at `504`, `512`) freed, then `A` (`4339`). -/
def sErrFree : SState := gotAt (initRo [] [2456] [(.rsp, .ptr 0 8)] [] []) 1 ["free"]

/-- `4370` (`.LSegmentsRun_521`): the error's block freed, its string next. -/
def sErrStr : SState := sErrFree

/-- `4794`, after the error's drop: `A` next. -/
def sErrDropped : SState := sErrFree

/-- `4781` (`.LSegmentsRun_526`): a conflict's error dropped (`drop_glue`), then `A`. -/
def sErrDrop : SState :=
  { initRo [] [2456] [(.rsp, .ptr 0 8)] [] [] with bounds := [alignFactAt 0 808 16] }

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
