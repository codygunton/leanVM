module

public import Elf.X64.Sym.Walk
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun

/-!
# `merge`'s head in `segments::run` (x86-64): the walks' templates

The merge of output `j` (`segments.rs:370`) starts at `.LSegmentsRun_319` (directive `2241`,
`SegRun.Top.MergeHead j`). Its head, up to the seeds' check (`2462`):

- `2241`: `b = bounds[j + 1]` (`bounds[segments]` past the end is the panic `4958`), then
  `end.cursors` (`Prediction::start(b)`) into a block `A` of `8 n` bytes (`__rust_alloc`, a
  null result is the stop `4967`), `n = min(at2.cursors.len(), dcur.len())`;
- `2275`, `2306`: `A[i] = at2.cursors[i] + (b - 2) dcur[i]`, eight entries at a time, then one;
- `2317`: `run.steps += r.steps`, past `MAX_STEPS` the failure `4339`; then `start_of(r).cursors`
  into a block `B` of `8 len` bytes, `len` the run's streams (a null result is the stop `5086`);
- `2363`, `2413`, `2430`: `B[i] = r.streams[i].next`, sixteen, four, then one at a time;
- `2437`: `start_of(r) != end`: the `u32` frame and `next_free`, the cursors' lengths and bytes
  (`bcmp`); a difference is the failure `4332` (`B` and `A` freed there);
- `2456`: `B` freed, then the seeds' check (`2462`).

Region 0 is `run`'s frame, 2456 bytes from `R - 8` (frame offset `o` is region offset `o + 8`, as
`Pool.FinishCall`'s `renv`); region 1 the `Run` (`288` bytes, the frame's word at `120`); region 2
output `j` (`outBytes`, the word at `176`). Each loop's cut adds windows over the arrays it reads
and the block it writes.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The frame's word at offset `o` (region offset `o + 8`). -/
def fl (o n : Nat) : Sym := .load 0 (o + 8) n

/-- The regions every cut of the head has: the frame, the `Run`, output `j`. -/
def baseRegions : List Nat := [2456, 288, 584]

/-- The `Run` and output `j` at the frame's words `120` and `176`. -/
def baseAliases : List (Sym × Nat × Int) := [(fl 120 8, 1, 0), (fl 176 8, 2, 0)]

/-- `j + 1`, the frame's word at `240` once the head stored it. -/
def j1 : Sym := .bin .add .W64 (fl 240 8) (.lit 1)

/-- `&bounds[j + 1]`. -/
def boundAddr : Sym := .bin .add .W64 (fl 112 8) (.bin .mul .W64 j1 (.lit 8))

/-- `2241`: the frame, the `Run`, output `j`, and `bounds[j + 1]`'s window (region 3,
read-only). -/
def sHead : SState :=
  initRo [3] (baseRegions ++ [8]) [(.rsp, .ptr 0 8)] [] [] (baseAliases ++ [(boundAddr, 3, 0)])

/-- `b - 2`, R15 past `2241` (`b` stored at `168`). -/
def b2 : Sym := .bin .add .W64 (fl 168 8) (.lit 18446744073709551614)

/-- The head's registers past `2241`. -/
def headRegs : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r15, b2)]

/-- `2259`, after `__rust_alloc(8 n, 8)`: RAX `A` (ghost 20) or null. -/
def sAllocA : SState :=
  initRo [] baseRegions ((.rax, .var 20) :: (.r14, .lit 8) :: headRegs) [] [] baseAliases

/-- `b - 2`'s high half. -/
def b2hi : Sym := .bin .shr .W64 b2 (.lit 32)

/-- The window's address in the array at the frame's word `o`, byte offset `x`. -/
def winAt (o : Nat) (x : Sym) : Sym := .bin .add .W64 (fl o 8) x

/-- `2275`: `A`'s entries from byte offset `x` (ghost 21), eight at a time; windows over `dcur`
(region 3, its pointer at `256`), `at2.cursors` (region 4, at `480`) and `A` (region 5, at
`128`), 64 bytes each. -/
def sVecA : SState :=
  { initRo [3, 4] (baseRegions ++ [64, 64, 64]) ((.rax, .var 21) :: headRegs) [] []
      (baseAliases ++ [(winAt 256 (.var 21), 3, 0), (winAt 480 (.var 21), 4, 0),
        (winAt 128 (.var 21), 5, 0)]) with
    vregs := [(.mm0, [b2, b2, b2, b2]), (.mm1, [b2hi, b2hi, b2hi, b2hi])] }

/-- Entry `i`'s byte offset, `8 i`. -/
def x8 (i : Sym) : Sym := .bin .mul .W64 i (.lit 8)

/-- `2306`: `A`'s entry `i` (ghost 22); 8-byte windows. -/
def sOneA : SState :=
  initRo [3, 4] (baseRegions ++ [8, 8, 8]) ((.rax, .var 22) :: headRegs) [] []
    (baseAliases ++ [(winAt 256 (x8 (.var 22)), 3, 0), (winAt 480 (x8 (.var 22)), 4, 0),
      (winAt 128 (x8 (.var 22)), 5, 0)])

/-- `2317`: `end.cursors` in `A` (or none), `run.steps` next. -/
def sSteps : SState := initRo [] baseRegions headRegs [] [] baseAliases

/-- The run's streams' count, `r.streams.len()`. -/
def lenS : Sym := .load 2 16 8

/-- The streams' count as a ghost (24), where output `j` is not a region. -/
def lenS' : Sym := .var 24

/-- The run's streams' pointer. -/
def strS : Sym := .load 2 8 8

/-- The registers past `start_of(r)`'s allocation: the streams' count (R14) and pointer (RBX),
`8 len` (RBP), the run's `fp` (R13). -/
def startRegs : List (Reg64 × Sym) :=
  [(.r14, lenS), (.rbx, strS), (.rbp, .bin .mul .W64 lenS (.lit 8)), (.r13, .load 2 276 4)] ++
    headRegs

/-- `2339`, after `__rust_alloc(8 len, 8)`: RAX `B` (ghost 23) or null. -/
def sAllocB : SState := initRo [] baseRegions ((.rax, .var 23) :: startRegs) [] [] baseAliases

/-- `B`'s pointer, R12 past `2339`. -/
def bS : Sym := .var 23

/-- `2363`: `B`'s entries from `i` (ghost 24), sixteen at a time: RDX (ghost 25) `632` past the
streams' window (region 3, 640 bytes), `B`'s window (region 4, 128 bytes) at `B + 8 i`; RAX the
loop's end, RCX the rest. -/
def sVecB16 : SState :=
  initRo [3] (baseRegions ++ [640, 128])
    ((.r12, bS) :: (.rsi, .var 24) :: (.rdx, .var 25) :: (.rax, .var 26) :: (.rcx, .var 27) ::
      startRegs) [] [] (baseAliases ++ [(.var 25, 3, 632), (.bin .add .W64 bS (x8 (.var 24)), 4, 0)])

/-- `2413`: four at a time from `i` (ghost 24, RCX): RDX (ghost 25) `152` past the streams' window
(160 bytes), `B`'s window (32 bytes); RAX the loop's end. -/
def sVecB4 : SState :=
  initRo [3] (baseRegions ++ [160, 32])
    ((.r12, bS) :: (.rcx, .var 24) :: (.rdx, .var 25) :: (.rax, .var 26) :: startRegs) [] []
    (baseAliases ++ [(.var 25, 3, 152), (.bin .add .W64 bS (x8 (.var 24)), 4, 0)])

/-- `2430`: one at a time from `i` (ghost 24, RAX): RCX (ghost 25) `32` past stream `i` (40
bytes), `B`'s entry (8 bytes). -/
def sOneB : SState :=
  initRo [3] (baseRegions ++ [40, 8])
    ((.r12, bS) :: (.rax, .var 24) :: (.rcx, .var 25) :: startRegs) [] []
    (baseAliases ++ [(.var 25, 3, 32), (.bin .add .W64 bS (x8 (.var 24)), 4, 0)])

/-- The GOT slots of `syms` as label regions from region `r` on (8 bytes each, read-only),
each holding its symbol. -/
def gotAt (S : SState) (r : Nat) (syms : List Label) : SState :=
  { S with
    regions := S.regions ++ syms.map fun _ ↦ 8
    labels := S.labels ++ syms.mapIdx fun i l ↦ (gotLabel l, r + i)
    known := S.known ++ syms.mapIdx fun i l ↦ ⟨r + i, 0, 8, .label l⟩
    roRegions := S.roRegions ++ (List.range syms.length).map (r + ·) }

/-- `2437`: `start_of(r)`'s cursors in `B` (ghost 23, or `8` with no streams); `bcmp`'s and
`free`'s GOT slots (regions 3, 4). -/
def sCmp : SState :=
  gotAt (initRo [] baseRegions ((.r12, bS) :: startRegs) [] [] baseAliases) 3 ["bcmp", "free"]

/-- `2456`, after `bcmp(B, A, 8 n)`. -/
def sBcmp : SState :=
  gotAt (initRo [] baseRegions ((.r12, bS) :: startRegs) [] [] baseAliases) 3 ["bcmp", "free"]

/-- `4332` (`.LSegmentsRun_689`): a failed check with `B` (R12, `len` in R14) and `A` (at `128`,
`n` at `224`) live: both freed, then `MergeFail` (`4345`). Only the frame and `free`'s slot. -/
def sFailB : SState :=
  gotAt (initRo [] [2456] [(.rsp, .ptr 0 8), (.r12, bS), (.r14, lenS')] [] []) 1 ["free"]

/-- `4339` (`.LSegmentsRun_692`): a failed check with `A` live. -/
def sFailA : SState := gotAt (initRo [] [2456] [(.rsp, .ptr 0 8)] [] []) 1 ["free"]

/-- `2462`: the seeds' check next. -/
def sSeeds : SState := initRo [] baseRegions headRegs [] [] baseAliases

/-- The cuts of the head's walks: its own, the failures `4332` and `4339`, the panic `4958`, the
stops `4967` and `5086`. -/
def headCuts : List Nat :=
  [2241, 2259, 2275, 2306, 2317, 2339, 2363, 2413, 2430, 2437, 2456, 2462, 4332, 4339, 4345, 4958,
    4967, 5086]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
