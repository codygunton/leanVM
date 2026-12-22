module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64): the cuts

`RHint::BitDecompose { value, bits, nbits }` (`execute.rs`): `nbits ≤ 192` (else a panic), the
value's cell `k = fp + value` (`ExecError::new` of `OutOfMemory` past `MAX_CELLS`), its word read
by an inlined `Segment::observe` (own cell in its page, else `Segment::over`; an `unwritten` event
or the segment giving up), the bits' base (`heap_base` for a heap destination, `OutOfMemory` past
`MAX_CELLS`), then the loop `put(base + j, bit j)` for `j < nbits`, `Segment::put` inlined. Directives
of `ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `467` (`.LBB520_68`): the entry, from the hint loop's jump table;
- `481`: after `ExecError::new` (the value's cell past `MAX_CELLS`), to the error exit `9593`;
- `9593` (`.LBB520_1550`): the error exit, the error at `192(%rsp)`;
- `497`: the value's cell is own (in `own.1`): its page's pointer (`pgt[k >> 16]`);
- `250` (`.LBB520_30`): the hint loop's next hint.

Region 0 is the frame below the loop's RSP `R` (a callee's return slot, then the 2792 bytes of
locals and pushes), region 1 the segment (R10, `0(%rsp)`), region 2 the hint (RDI, `32(%rsp)`);
at `497` region 3 the page pointer's slot in the page table.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The walk's frame below the loop's RSP: the return slot, 2744 bytes of locals, six pushes. -/
abbrev frameBytes : Nat := 2800

/-- The regions: the frame (ghost 17), the segment (20), the hint (21). -/
def rs : List (Nat × Nat) := [(17, frameBytes + 8), (20, 272), (21, 24)]

/-- The loop's locals the handler reads (`HintLocals`), offsets in region 0 (`8` past RSP): the
segment (`0(%rsp)`), the hint (`32`), `fp` (`64`), the constant `27` (`96`), the program (`128`),
the pc (`136`), the cache's address (`496`). -/
def frameWords : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 40, 8, .ptr 2 0⟩, ⟨0, 72, 8, .var 30⟩, ⟨0, 104, 8, .lit 27⟩,
    ⟨0, 112, 8, .lit 0⟩, ⟨0, 136, 8, .var 31⟩, ⟨0, 144, 4, .var 32⟩, ⟨0, 504, 8, .ptr 1 192⟩]

/-- The hint's fields: the value's offset (`4`), `nbits` (`8`), the bits' tag (`12`) and offset
(`16`). -/
def hintWords : List Write :=
  [⟨2, 4, 4, .var 33⟩, ⟨2, 8, 4, .var 34⟩, ⟨2, 12, 4, .var 35⟩, ⟨2, 16, 4, .var 36⟩]

/-- The segment's words the handler reads: the page table's pointer (`72`) and length (`80`), the
own ranges (`224` to `236`), the next frame (`240`, `244`). -/
def segWords : List Write :=
  [⟨1, 72, 8, .var 37⟩, ⟨1, 80, 8, .var 38⟩, ⟨1, 224, 4, .var 39⟩, ⟨1, 228, 4, .var 40⟩,
    ⟨1, 232, 4, .var 41⟩, ⟨1, 236, 4, .var 42⟩, ⟨1, 240, 4, .var 43⟩, ⟨1, 244, 4, .var 44⟩]

/-- The register the handler keeps from its entry: R15, `free`'s GOT entry (`PutEach.kept`). The
other callee-saved ones are the handler's scratch. -/
def savedRegs : List (Reg64 × Sym) := [(.r15, .var Reg64.r15.idx)]

/-- Where the handler writes: a callee's return slot (`R - 8`), its frame's scratch, the
segment. -/
def dirtyRs : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 32, 48), (0, 56, 72), (0, 200, 304), (0, 536, 624), (0, 856, 920),
    (0, 1152, 1160), (1, 0, 272)]

/-- The cell `k = fp + value` as the code computes it: `fp` plus the hint's `u32`. -/
def kSum : Sym := .bin .add .W64 (.un (.bytes 0 4) .W64 (.var 33)) (.var 30)

/-- `k` as a `u32`. -/
def k32 : Sym := .un .trunc .W32 (.bin .add .W64 (.var 30) (.un (.bytes 0 4) .W64 (.var 33)))

/-- `k`'s page, `k >> 16`. -/
def kPage : Sym := .bin .shr .W32 k32 (.lit 16)

/-- The page pointer's slot `pgt + 8 (k >> 16)` as the code forms it. -/
def pgAlias : Sym := mkAdd64 (mkAdd64 (.var 37) (mkBin .mul .W64 kPage (.lit 8))) (.lit 0)

/-- A cut of the handler at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (ret : Nat := 0) : Cut2 where
  i := i
  rs := r
  regs := regs ++ savedRegs
  words := ws
  aliases := al
  bounds := [alignFactAt 0 56 16, alignFactAt 0 200 16]
  ro := [2, 3]
  dirty := dirtyRs
  ret := ret

/-- `.LBB520_68`, the handler's entry: RDI the hint, R10 the segment. -/
def entry : Cut2 :=
  mkCut 467 rs [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0), (.r10, .ptr 1 0)]
    (frameWords ++ hintWords ++ segWords)

/-- The value's cell is own (in `own.1`): RAX its page, RBX `k`, RCX `k` as a `u32`, RDX the page
table, RDI the segment; region 3 the page pointer's slot. -/
def pgOwn : Cut2 :=
  mkCut 497 (rs ++ [(46, 8)])
    [(.rsp, .ptr 0 8), (.rax, kPage), (.rbx, .bin .add .W64 (.var 30) (.un (.bytes 0 4) .W64 (.var 33))),
      (.rcx, k32), (.rdx, .var 37), (.rdi, .ptr 1 0)]
    (frameWords ++ hintWords ++ segWords) [(pgAlias, 3, 0)]

/-- The page pointer's slot, region 3's ghost at the edge to `pgOwn`. -/
def σPg : List (Nat × Sym) := [(46, pgAlias)]

/-- `k`'s offset in its page, `32 (k mod 2^16)`, as the code forms it. -/
def kOff : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 k32) (.lit 5)

/-- The own cell's address, the page pointer `pg` plus `kOff`. -/
def cellAlias (pg : Sym) : Sym := mkAdd64 (mkAdd64 pg (mkBin .mul .W64 kOff (.lit 1))) (.lit 0)

/-- The own cell's read: RAX the page pointer (ghost 48, the slot's word), RCX `kOff`; region 4 the
cell's 32 bytes. -/
def cellOwn : Cut2 :=
  mkCut 500 (rs ++ [(46, 8), (47, 32)])
    [(.rsp, .ptr 0 8), (.rax, .var 48), (.rbx, .bin .add .W64 (.var 30) (.un (.bytes 0 4) .W64 (.var 33))),
      (.rcx, kOff), (.rdi, .ptr 1 0)]
    (frameWords ++ hintWords ++ segWords) [(pgAlias, 3, 0), (cellAlias (.var 48), 4, 0)]

/-- The cell, region 4's ghost, and the page pointer (ghost 48) at the edge to `cellOwn`. -/
def σCell : List (Nat × Sym) := [(47, cellAlias (.load 3 0 8)), (48, .load 3 0 8)]

/-- The value's word as the observe left it in the frame: its lanes at `48(%rsp)`, `56(%rsp)` and
`24(%rsp)` (ghosts 50 to 52). -/
def valWords : List Write := [⟨0, 56, 8, .var 50⟩, ⟨0, 64, 8, .var 51⟩, ⟨0, 32, 8, .var 52⟩]

/-- `.LBB520_500`, after the value's observe: the bits' base next. -/
def afterObs : Cut2 :=
  mkCut 2894 rs [(.rsp, .ptr 0 8)] (frameWords ++ hintWords ++ segWords ++ valWords)

/-- The value's lanes, from the own cell (region 4), at the edge to `afterObs`. -/
def σObsOwn : List (Nat × Sym) := [(50, .load 4 0 8), (51, .load 4 8 8), (52, .load 4 16 8)]

/-- The words at the entry: the frame's, the hint's, the segment's. -/
def words : List Write := frameWords ++ hintWords ++ segWords

/-- After `ExecError::new`: the error's site capacity (ghost 45) at `192(%rsp)`. -/
def afterErr : Cut2 := mkCut 481 rs [(.rsp, .ptr 0 8)] (words ++ [⟨0, 200, 8, .var 45⟩])

/-- The handler's exit to the error exit `.LBB520_1550`, the error at `192(%rsp)`. -/
def exitErr : Cut2 := mkCut 9593 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 45⟩])

/-- The jumps of the handler's paths (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(469, 10587), (473, 485), (484, 9593), (488, 1495), (490, 1495), (494, 9665), (505, 1849),
    (506, 2894), (1502, 1821), (1506, 1831), (1825, 9665), (1838, 2874), (1840, 2894),
    (1842, 1849), (1845, 2877), (1848, 2877), (1852, 2894), (2876, 2894), (2881, 2885),
    (2899, 2919), (2902, 9678), (2912, 10145), (2915, 9678), (2918, 2924), (2923, 9678),
    (2928, 250), (2932, 2953), (2948, 3045), (2952, 250), (2961, 10600), (2978, 2984),
    (2980, 2984), (2982, 2994), (2993, 3006), (2999, 9665), (3004, 3010), (3013, 3025),
    (3015, 3021), (3017, 3021), (3019, 3040), (3024, 2949), (3031, 2946), (3035, 2934),
    (3039, 2934), (3044, 2949), (3051, 2949), (9671, 10713), (9680, 10151), (10165, 9580),
    (10591, 10596), (10599, 10713), (10606, 10713)]

/-- The cuts of the walk from the entry: the exits, the value's cell own (`497`, in `own.1`) or not
(`1495`). -/
def entryCuts : List Nat := [250, 9580, 9593, 497, 1495]

/-- The cuts of the walk after `ExecError::new`: also `485`, where the error's niche test would
fall through. -/
def errCuts : List Nat := [250, 9580, 9593, 485]

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose
