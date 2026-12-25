module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Base

/-!
# `merge`'s head in `segments::run` (x86-64): the cuts

The merge of output `j` (`segments.rs:370`) starts at `.LSegmentsRun_319` (directive `2241`,
`SegRun.Top.MergeHead j`). Its head, up to the seeds' check (`2462`):

- `2241`: `b = bounds[j + 1]` (past the end, `j = L`, the panic `4958`), then `end.cursors`
  (`Prediction::start(b)`) into a block `A` of `8 n` bytes (`__rust_alloc`, a null result is the
  stop `4967`), `n = min(at2.cursors.len(), dcur.len())`;
- `2275`, `2306`: `A[i] = at2.cursors[i] + (b - 2) dcur[i]`, eight entries at a time, then one;
- `2317`: `run.steps += r.steps`, past `MAX_STEPS` the failure `4339`; then `start_of(r).cursors`
  into a block `B` of `8 len` bytes, `len` the run's streams (a null result is the stop `5086`);
- `2363`, `2413`, `2430`: `B[i] = r.streams[i].next`, sixteen, four, then one at a time;
- `2437`: `start_of(r) != end`: the `u32` frame and `next_free`, the cursors' lengths and bytes
  (`bcmp`); a difference is the failure `4332` (`B` and `A` freed there);
- `2456`: `B` freed, then the seeds' check (`2462`).

The templates are `Serial.Base`'s `sc` (the frame region `0`, the result, the plan, the `Mem`
(region `3`), the `Run` (region `4`), the steps' `Vec`, the GOT slots and constants). Each merge
cut adds output `j` (region `13`, `outBytes`, its address the frame's word `176`, ghost `45`) and
its own windows from region `14` (ghosts `46` on). Frame offset `o` is region offset `o + 8`
(`fl`). The cuts' own ghosts are from `70` on.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (sc)

@[expose] public section

/-- The frame's word at offset `o` (region offset `o + 8`). -/
def fl (o n : Nat) : Sym := .load 0 (o + 8) n

/-- Output `j`'s region (`584` bytes, ghost `45`), at the frame's word `176`. -/
def outR : Nat × Nat := (45, 584)

/-- Output `j`'s alias: region `13` at the frame's word `176`. -/
def outAl : Sym × Nat × Int := (fl 176 8, 13, 0)

/-- Output `j`'s words the first half reads (region `13`): the streams' pointer and count, the
run's `fp`, the overlay's control bytes and mask (ghosts `51` to `55`). -/
def outW : List Write :=
  [⟨13, 8, 8, .var 51⟩, ⟨13, 16, 8, .var 52⟩, ⟨13, 276, 4, .var 53⟩, ⟨13, 408, 8, .var 54⟩,
    ⟨13, 416, 8, .var 55⟩]

/-- The `Mem`'s words the first half reads (region `3`): the pages' pointer and count, `used`
(ghosts `65`, `66`, `64`). -/
def memW : List Write := [⟨3, 8, 8, .var 65⟩, ⟨3, 16, 8, .var 66⟩, ⟨3, 736, 8, .var 64⟩]

/-- The merge cuts' words: output `j`'s and the `Mem`'s. -/
def mw : List Write := outW ++ memW

/-- Also `b = bounds[j + 1]`, the frame's word `168` (ghost `50`), from `2259` to `2528`. -/
def hw : List Write := mw ++ [⟨0, 176, 8, .var 50⟩]

/-- `j + 1`, the frame's word at `240` plus one. -/
def j1 : Sym := .bin .add .W64 (fl 240 8) (.lit 1)

/-- `&bounds[j + 1]`. -/
def boundAddr : Sym := .bin .add .W64 (fl 112 8) (.bin .mul .W64 j1 (.lit 8))

/-- `2241`: output `j` and `bounds[j + 1]`'s window (region 14, read-only). -/
def cHead : Cut2 :=
  sc 2241 [] (words := mw) (rs := [outR, (46, 8)]) (al := [outAl, (boundAddr, 14, 0)]) (ro := [14]) (ret := 2259)

/-- `b - 2`, R15 past `2241` (`b`, ghost `50`, stored at `168`). -/
def b2 : Sym := .bin .add .W64 (.var 50) (.lit 18446744073709551614)

/-- The head's registers past `2241`. -/
def headRegs : List (Reg64 × Sym) := [(.r15, b2)]

/-- `2259`, after `__rust_alloc(8 n, 8)`: RAX `A` (ghost 70) or null. -/
def cAllocA : Cut2 :=
  sc 2259 ((.rax, .var 70) :: (.r14, .lit 8) :: headRegs) (words := hw) (rs := [outR]) (al := [outAl])

/-- `b - 2`'s high half. -/
def b2hi : Sym := .bin .shr .W64 b2 (.lit 32)

/-- The window's address in the array at the frame's word `o`, byte offset `x`. -/
def winAt (o : Nat) (x : Sym) : Sym := .bin .add .W64 (fl o 8) x

/-- `2275`: `A`'s entries from byte offset `x` (ghost 71), eight at a time; windows over `dcur`
(region 14, its pointer at `256`), `at2.cursors` (region 15, at `480`) and `A` (region 16, at
`128`), 64 bytes each. -/
def cVecA : Cut2 :=
  sc 2275 ((.rax, .var 71) :: headRegs) (words := hw) (rs := [outR, (46, 64), (47, 64), (48, 64)])
    (al := [outAl, (winAt 256 (.var 71), 14, 0), (winAt 480 (.var 71), 15, 0),
      (winAt 128 (.var 71), 16, 0)]) (ro := [14, 15])
    (vregs := [(.mm0, [b2, b2, b2, b2]), (.mm1, [b2hi, b2hi, b2hi, b2hi])])

/-- A word's low 32 bits. -/
def lo32 (x : Sym) : Sym := .bin .and .W64 x (.lit 4294967295)

/-- **`wVecA`'s store at byte `o` of `A`'s window**: `at2.cursors[i] + dcur[i] (b - 2)` from the
windows over `at2.cursors` (region 15) and `dcur` (region 14), the product from its 32-bit halves
(`vpmuludq`). -/
def laneA (o : Nat) : Sym :=
  .bin .add .W64
    (.bin .add .W64 (.bin .mul .W64 (lo32 (.load 14 o 8)) (lo32 b2))
      (.bin .shl .W64
        (.bin .add .W64 (.bin .mul .W64 (lo32 (.load 14 o 8)) (lo32 b2hi))
          (.bin .mul .W64 (lo32 (.bin .shr .W64 (.load 14 o 8) (.lit 32))) (lo32 b2)))
        (.lit 32)))
    (.load 15 o 8)

/-- **`wOneA`'s store**: `at2.cursors[i] + dcur[i] (b - 2)`. -/
def oneA : Sym := .bin .add .W64 (.load 15 0 8) (.bin .mul .W64 (.load 14 0 8) b2)

/-- Entry `i`'s byte offset, `8 i`. -/
def x8 (i : Sym) : Sym := .bin .mul .W64 i (.lit 8)

/-- `2306`: `A`'s entry `i` (ghost 72); 8-byte windows. -/
def cOneA : Cut2 :=
  sc 2306 ((.rax, .var 72) :: headRegs) (words := hw) (rs := [outR, (46, 8), (47, 8), (48, 8)])
    (al := [outAl, (winAt 256 (x8 (.var 72)), 14, 0), (winAt 480 (x8 (.var 72)), 15, 0),
      (winAt 128 (x8 (.var 72)), 16, 0)]) (ro := [14, 15])

/-- `2317`: `end.cursors` in `A` (or none), `run.steps` next. -/
def cSteps : Cut2 := sc 2317 headRegs (words := hw) (rs := [outR]) (al := [outAl]) (ret := 2339)

/-- The run's streams' count, `r.streams.len()`. -/
def lenS : Sym := .var 52

/-- The run's streams' pointer. -/
def strS : Sym := .var 51

/-- The registers past `start_of(r)`'s allocation: the streams' count (R14) and pointer (RBX),
`8 len` (RBP), the run's `fp` (R13). -/
def startRegs : List (Reg64 × Sym) :=
  [(.r14, lenS), (.rbx, strS), (.rbp, .bin .mul .W64 lenS (.lit 8)), (.r13, .un (.bytes 0 4) .W64 (.var 53))] ++
    headRegs

/-- `2339`, after `__rust_alloc(8 len, 8)`: RAX `B` (ghost 73) or null. -/
def cAllocB : Cut2 := sc 2339 ((.rax, .var 73) :: startRegs) (words := hw) (rs := [outR]) (al := [outAl])

/-- `B`'s pointer, R12 past `2339`. -/
def bS : Sym := .var 73

/-- `2363`: `B`'s entries from `i` (ghost 74), sixteen at a time: RDX (ghost 75) `632` past the
streams' window (region 14, 640 bytes), `B`'s window (region 15, 128 bytes) at `B + 8 i`; RAX the
loop's end (76), RCX the rest (77). -/
def cVecB16 : Cut2 :=
  sc 2363 ((.r12, bS) :: (.rsi, .var 74) :: (.rdx, .var 75) :: (.rax, .var 76) :: (.rcx, .var 77) ::
      startRegs) (words := hw) (rs := [outR, (46, 640), (47, 128)])
    (al := [outAl, (.var 75, 14, 632), (.bin .add .W64 bS (x8 (.var 74)), 15, 0)]) (ro := [14])

/-- `2413`: four at a time from `i` (ghost 74, RCX): RDX (ghost 75) `152` past the streams' window
(160 bytes), `B`'s window (32 bytes); RAX the loop's end (76). -/
def cVecB4 : Cut2 :=
  sc 2413 ((.r12, bS) :: (.rcx, .var 74) :: (.rdx, .var 75) :: (.rax, .var 76) :: startRegs)
    (words := hw) (rs := [outR, (46, 160), (47, 32)])
    (al := [outAl, (.var 75, 14, 152), (.bin .add .W64 bS (x8 (.var 74)), 15, 0)]) (ro := [14])

/-- `2430`: one at a time from `i` (ghost 74, RAX): RCX (ghost 75) `32` past stream `i` (40
bytes), `B`'s entry (8 bytes). -/
def cOneB : Cut2 :=
  sc 2430 ((.r12, bS) :: (.rax, .var 74) :: (.rcx, .var 75) :: startRegs)
    (words := hw) (rs := [outR, (46, 40), (47, 8)])
    (al := [outAl, (.var 75, 14, 32), (.bin .add .W64 bS (x8 (.var 74)), 15, 0)]) (ro := [14])

/-- `2437`: `start_of(r)`'s cursors in `B` (ghost 73, or `8` with no streams); `bcmp` next. RBX (the
streams' pointer) is not loaded without streams. -/
def cCmp : Cut2 := sc 2437 ((.r12, bS) :: startRegs.filter (·.1 != .rbx)) (words := hw) (rs := [outR]) (al := [outAl]) (ret := 2456)

/-- `2456`, after `bcmp(B, A, 8 n)`: `free(B)` next. R15 is `bcmp`'s. -/
def cBcmp : Cut2 := sc 2456 ((.r12, bS) :: startRegs.filter fun q ↦ q.1 != .rbx && q.1 != .r15) (words := hw) (rs := [outR]) (al := [outAl]) (ret := 2462)

/-- `4339` (`.LBB485_692`, `Merge.FailA`): a failed check, `end`'s block still live. -/
def cFailA : Cut2 := sc 4339 [] (words := mw) (rs := [outR]) (al := [outAl])

/-- `4332` (`.LBB485_689`, `Merge.FailB`): a failed check, `start_of(r)`'s block (R12, its length
in R14) and `end`'s still live. -/
def cFailB : Cut2 := sc 4332 [(.r12, bS), (.r14, lenS)] (words := hw) (rs := [outR]) (al := [outAl])

/-! ### Legacy: the `initRo` templates' pieces, for the merge's second half until it moves to `sc`

The first templates (SegRunMerge's) were `initRo` states: region `0` the frame, `1` the `Run`, `2`
output `j`, `3` the `Mem`, and the GOT slots as label regions from region `r` (`gotAt`). -/

/-- The regions every legacy cut has: the frame, the `Run`, output `j`. -/
def baseRegions : List Nat := [2456, 288, 584]

/-- The `Run` and output `j` at the frame's words `120` and `176`. -/
def baseAliases : List (Sym × Nat × Int) := [(fl 120 8, 1, 0), (fl 176 8, 2, 0)]

/-- The GOT slots of `syms` as label regions from region `r` (8 bytes each, read-only), each
holding its symbol. -/
def gotAt (S : SState) (r : Nat) (syms : List Label) : SState :=
  { S with
    regions := S.regions ++ syms.map fun _ ↦ 8
    labels := S.labels ++ syms.mapIdx fun i l ↦ (gotLabel l, r + i)
    known := S.known ++ syms.mapIdx fun i l ↦ ⟨r + i, 0, 8, .label l⟩
    roRegions := S.roRegions ++ (List.range syms.length).map (r + ·) }

/-- The legacy regions from the seeds on: also the `Mem`. -/
def seedRegions : List Nat := baseRegions ++ [768]

/-- The `Mem` at the frame's word `8`. -/
def seedAliases : List (Sym × Nat × Int) := baseAliases ++ [(fl 8 8, 3, 0)]

/-- The legacy overlay's control bytes (output `j` as region `2`). -/
def ovCtrl : Sym := .load 2 408 8

/-- **A stop's call from the frame**: the state at a stop directive (`4967`), region `0` the frame
(`2456` bytes from `R - 8`), RSP `R`. -/
def stopFr : SState := init [2456] [(.rsp, .ptr 0 8)]

/-- The cuts of the head's walks: its own, the failures `4332` and `4339`, the panic `4958`, the
stops `4967` and `5086`. -/
def headCuts : List Nat :=
  [2241, 2259, 2275, 2306, 2317, 2339, 2363, 2413, 2430, 2437, 2456, 2462, 4332, 4339, 4345, 4958,
    4967, 5086]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
