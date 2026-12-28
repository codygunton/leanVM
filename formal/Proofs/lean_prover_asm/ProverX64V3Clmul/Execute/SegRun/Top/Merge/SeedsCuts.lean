module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts

/-!
# `merge`'s seeds check in `segments::run` (x86-64): the cuts

From `2462` (`.LSegmentsRun_350`) the merge checks each seed of output `j`'s segment against memory
(`seg.seeds.iter().any(|(&cell, seed)| m.cell(cell) != *seed)`, `segments.rs:374`): it scans the
seeds' `RawTable<(u32, Cell)>` (at `seg + 88`, output offset `376`) group by group, sixteen control
bytes at a time (`vpmovmskb`), and for each full bucket reads the cell from memory's pages (a cell at
or past `used` reads as `Cell::UNWRITTEN`, all zero; a page index past the pages is the panic
`5094`, which `used ≤ PAGE · pages` rules out) and compares its count, word and state. A difference
is the failure `4339`; the end of the scan is `2528`.

The `Mem` is `sc`'s region `3`. The scan's cuts (own ghosts from `80`):

- `2476` (`.LSegmentsRun_351`): the items left (RCX, ghost 80), the current group's mask (R10D,
  ghost 81), its buckets' end (RAX, ghost 82), the next group's control bytes' address (RDX, ghost
  83); no window, as past the last item there may be no next group;
- `2481` (`.LSegmentsRun_353`): the same, an item left and none in this group: the next group's 16
  control bytes (region 14, 16-aligned);
- `2488` (`.LSegmentsRun_354`): bucket `tzcnt(mask)` of the group, its 40 bytes (region 14);
- `2499`: the cell below `used`, its page's slot (region 15, 8 bytes; the page index, ghost 84);
- `2502`: the page's pointer (ghost 85) and the cell's offset (ghost 86): the cell (region 15).

`vmovmskpd` (`2519`) is stepped by the executor (lane A's `a-symops2`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (sc spillAligned)

@[expose] public section

/-- A cut whose window region `14` is 16-aligned (`vpcmpeqb`, `vmovdqa` on control bytes). -/
def aligned14 (c : Cut2) : Cut2 := { c with bounds := spillAligned ++ [alignFact 14 16] }

/-- The seeds' control bytes' pointer. -/
def seedCtrl : Sym := .load 13 376 8

/-- `2462`, past the head's checks: no window (`Merge.SeedsP`). -/
def cSeedsIn : Cut2 := sc 2462 [] (words := hw) (rs := [outR]) (al := [outAl])

/-- `2462`: the seeds' first group (region 14, 16 bytes, read-only: an empty table's is
hashbrown's static empty group). -/
def cSeeds0 : Cut2 :=
  aligned14 (sc 2462 [] (words := hw) (rs := [outR, (46, 16)]) (al := [outAl, (seedCtrl, 14, 0)])
    (ro := [14]))

/-- The scan's registers: `used`, the pages' pointer and count, the items left, the mask, the
buckets' end. -/
def scanRegs : List (Reg64 × Sym) :=
  [(.r8, .var 64), (.r9, .var 65), (.rsi, .var 66), (.rcx, .var 80),
    (.r10, .var 81), (.rax, .var 82)]

/-- `2476`: the next group's address in RDX, no window. -/
def cScan : Cut2 := sc 2476 ((.rdx, .var 83) :: scanRegs) (words := hw) (rs := [outR]) (al := [outAl])

/-- `2481`: the next group's control bytes (region 14, read-only). -/
def cGroup : Cut2 :=
  aligned14 (sc 2481 ((.rdx, .var 83) :: scanRegs) (words := hw) (rs := [outR, (46, 16)])
    (al := [outAl, (.var 83, 14, 0)]) (ro := [14]))

/-- `-tzcnt(mask)`, RDI at `2490`. -/
def negTz : Sym := .un .neg .W64 (.un .ctz .W32 (.var 81))

/-- `5 · (-tzcnt(mask))`, R11. -/
def r11S : Sym := .bin .add .W64 negTz (.bin .mul .W64 negTz (.lit 4))

/-- The bucket's end: `-40 (tzcnt(mask))` from the buckets' end. -/
def bucketEnd : Sym := .bin .add .W64 (.var 82) (.bin .mul .W64 r11S (.lit 8))

/-- `2488`: bucket `tzcnt(mask)`'s 40 bytes (region 14, read-only), 40 below `bucketEnd`. -/
def cBucket : Cut2 :=
  sc 2488 ((.rdx, .var 83) :: scanRegs) (words := hw) (rs := [outR, (46, 40)]) (al := [outAl, (bucketEnd, 14, 40)])
    (ro := [14])

/-- `2499`: the cell's page slot (region 15, read-only), page index ghost 84. -/
def cPage : Cut2 :=
  sc 2499 ((.rdi, .var 84) :: (.r11, r11S) :: (.rdx, .var 83) :: scanRegs)
    (words := hw) (rs := [outR, (46, 40), (47, 8)])
    (al := [outAl, (bucketEnd, 14, 40), (.bin .add .W64 (.var 65) (x8 (.var 84)), 15, 0)])
    (ro := [14, 15])

/-- `2502`: the cell (region 15, read-only) at the page (ghost 85) plus `32 ·` its index (ghost
86). -/
def cCell : Cut2 :=
  sc 2502 ((.rdi, .var 85) :: (.r14, .var 86) :: (.r11, r11S) :: (.rdx, .var 83) :: scanRegs)
    (words := hw) (rs := [outR, (46, 40), (47, 32)])
    (al := [outAl, (bucketEnd, 14, 40), (.bin .add .W64 (.var 85) (.var 86), 15, 0)])
    (ro := [14, 15])

/-- The seeds' check's cuts. -/
def seedCuts : List Nat := [2476, 2481, 2488, 2499, 2502, 2528, 4339, 5094]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
