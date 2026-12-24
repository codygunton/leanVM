module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts

/-!
# `merge`'s seeds check in `segments::run` (x86-64): the walks' templates

From `2462` (`.LSegmentsRun_350`) the merge checks each seed of output `j`'s segment against memory
(`seg.seeds.iter().any(|(&cell, seed)| m.cell(cell) != *seed)`, `segments.rs:374`): it scans the
seeds' `RawTable<(u32, Cell)>` (at `seg + 88`, output offset `376`) group by group, sixteen control
bytes at a time (`vpmovmskb`), and for each full bucket reads the cell from memory's pages (a cell at
or past `used` reads as `Cell::UNWRITTEN`, all zero; a page index past the pages is the panic
`5094`, which `used ≤ PAGE · pages` rules out) and compares its count, word and state. A difference
is the failure `4339`; the end of the scan is `2528`.

Region 3 is the `Mem` (`memBytes`, the frame's word at `8`). The scan's cuts:

- `2476` (`.LSegmentsRun_351`): the items left (RCX, ghost 30), the current group's mask (R10D,
  ghost 31), its buckets' end (RAX, ghost 32), the next group's control bytes (RDX, ghost 33,
  window region 4, 16 bytes);
- `2488` (`.LSegmentsRun_354`): bucket `tzcnt(mask)` of the group, its 40 bytes (region 4);
- `2499`: the cell below `used`, its page's slot (region 5, 8 bytes; the page index, ghost 34);
- `2502`: the page's pointer (ghost 35) and the cell's offset (ghost 36): the cell (region 6).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The regions of the seeds' check: the frame, the `Run`, output `j`, the `Mem`. -/
def seedRegions : List Nat := baseRegions ++ [768]

/-- The `Mem` at the frame's word `8`. -/
def seedAliases : List (Sym × Nat × Int) := baseAliases ++ [(fl 8 8, 3, 0)]

/-- The seeds' control bytes' pointer. -/
def seedCtrl : Sym := .load 2 376 8

/-- `2462`: the seeds' first group (region 4, 16 bytes, read-only). -/
def sSeeds0 : SState :=
  initRo [4] (seedRegions ++ [16]) headRegs [] [alignFact 4 16] (seedAliases ++ [(seedCtrl, 4, 0)])

/-- The scan's registers: `used`, the pages' pointer and count, the items left, the mask, the
buckets' end. -/
def scanRegs : List (Reg64 × Sym) :=
  [(.r8, .load 3 736 8), (.r9, .load 3 8 8), (.rsi, .load 3 16 8), (.rcx, .var 30),
    (.r10, .var 31), (.rax, .var 32)] ++ headRegs

/-- `2476`: the next group's control bytes (region 4, read-only). -/
def sScan : SState :=
  initRo [4] (seedRegions ++ [16]) ((.rdx, .var 33) :: scanRegs) [] [alignFact 4 16]
    (seedAliases ++ [(.var 33, 4, 0)])

/-- `-tzcnt(mask)`, RDI at `2490`. -/
def negTz : Sym := .un .neg .W64 (.un .ctz .W32 (.var 31))

/-- `5 · (-tzcnt(mask))`, R11. -/
def r11S : Sym := .bin .add .W64 negTz (.bin .mul .W64 negTz (.lit 4))

/-- The bucket's end: `-40 (tzcnt(mask))` from the buckets' end. -/
def bucketEnd : Sym := .bin .add .W64 (.var 32) (.bin .mul .W64 r11S (.lit 8))

/-- `2488`: bucket `tzcnt(mask)`'s 40 bytes (region 4, read-only), 40 below `bucketEnd`. -/
def sBucket : SState :=
  initRo [4] (seedRegions ++ [40]) ((.rdx, .var 33) :: scanRegs) [] []
    (seedAliases ++ [(bucketEnd, 4, 40)])

/-- `2499`: the cell's page slot (region 5, read-only), page index ghost 34. -/
def sPage : SState :=
  initRo [4, 5] (seedRegions ++ [40, 8])
    ((.rdi, .var 34) :: (.r11, r11S) :: (.rdx, .var 33) :: scanRegs) [] []
    (seedAliases ++ [(bucketEnd, 4, 40), (.bin .add .W64 (.load 3 8 8) (x8 (.var 34)), 5, 0)])

/-- `2502`: the cell (region 5, read-only) at the page (ghost 35) plus `32 ·` its index (ghost
36). -/
def sCell : SState :=
  initRo [4, 5] (seedRegions ++ [40, 32])
    ((.rdi, .var 35) :: (.r14, .var 36) :: (.r11, r11S) :: (.rdx, .var 33) :: scanRegs) [] []
    (seedAliases ++ [(bucketEnd, 4, 40), (.bin .add .W64 (.var 35) (.var 36), 5, 0)])

/-- The seeds' check's cuts; `2519` (`vmovmskpd`, which the symbolic executor does not step yet) is
one, its walk added with the executor's rule. -/
def seedCuts : List Nat := [2476, 2481, 2488, 2499, 2502, 2519, 2528, 4339, 5094]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
