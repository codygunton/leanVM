module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Field.Inv.Ops

/-!
# `walk::<Segment>`'s `FrameAddress` handler (x86-64): the cuts

`RHint::FrameAddress { offset }` (`execute.rs:1015`): `m.g_note(at(fp, offset)?)`, with
`Segment::g_note` (`segments.rs:704`) inlined: the cell `k = fp + offset`, an error past
`MAX_CELLS`; if the shared table covers `k`, the cache insert of `g^k` (`strides[k / 64]` times
`first[k % 64]`, the product inlined), else `abandoned`. Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `269` (`.LBB520_32`): the entry, from the hint loop's jump table; `k` and its check;
- `281`: after `ExecError::new`, the error at `192(%rsp)`; its `Ok` niche test (never `-1`) goes to
  `9716` (`.LBB520_1567`), the error exit;
- `286` (`.LBB520_36`): the table's cover test, then `abandoned` (`.LBB520_238`, `1430`) or
  `292`: the product and the call of the cache's `insert` (returning to `309`);
- `250` (`.LBB520_30`): the hint loop's next hint.

Region 0 is the frame below the loop's RSP `R` (a callee's return slot, then the 2792 bytes of
locals and pushes; its `8` is `R`: `At2`'s frame of `walk::<Segment>`'s entry, 2800 bytes), region
1 the segment (R10, `0(%rsp)`), region 2 the hint (RDI), region 3 the g-power table (`184` of the
segment), region 4 the product's 16-byte lookup `.LCPI520_0` (`G_SPILL`'s); at `292` (`cov`),
the cover test passed, region 5 the stride `strides[k / 64]` and region 6 `first[k % 64]`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FrameAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The walk's frame below the loop's RSP: the return slot, 2744 bytes of locals, six pushes. -/
abbrev frameBytes : Nat := 2800

/-- The cell `k = fp + offset` as the code computes it, `u32`: `fp` (ghost 30, `64(%rsp)`) plus the
hint's offset (ghost 33, `4(%rdi)`). -/
def kSym : Sym := .un .trunc .W32 (.bin .add .W64 (.var 30) (.un (.bytes 0 4) .W64 (.var 33)))

/-- `k / 64`. -/
def kHi : Sym := .bin .shr .W32 kSym (.lit 6)

/-- `k % 64`. -/
def kLo : Sym := .bin .and .W32 kSym (.lit 63)

/-- The lookup's label. -/
def spillLabel : Label := ".LCPI520_0"

/-- The regions: the frame (ghost 17), the segment (20), the hint (21), the g-power table (22), the
lookup (23). -/
def rs : List (Nat × Nat) := [(17, frameBytes + 8), (20, 272), (21, 8), (22, 648), (23, 16)]

/-- At the product, also the stride (ghost 24) and the first power (ghost 25), in the table's
blocks once the cover test passed. -/
def covRs : List (Nat × Nat) := rs ++ [(24, 8), (25, 8)]

/-- The loop's locals the handler reads (`HintLocals`): the segment (`0(%rsp)`), `fp` (`64`), the
constant `27` (`96`, the product's reduction), the program (`128`) and the pc (`136`), the cache's
address (`496`). -/
def frameWords : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 72, 8, .var 30⟩, ⟨0, 104, 8, .lit 27⟩, ⟨0, 112, 8, .lit 0⟩,
    ⟨0, 136, 8, .var 31⟩, ⟨0, 144, 4, .var 32⟩, ⟨0, 504, 8, .ptr 1 192⟩]

/-- The read-only words: the hint's offset; the table's strides' count and pointer (`16`, `8`); the
lookup's words. -/
def roWords : List Write :=
  [⟨2, 4, 4, .var 33⟩, ⟨3, 16, 8, .var 34⟩, ⟨3, 8, 8, .var 35⟩,
    ⟨4, 0, 8, .lit ProverX64V3Clmul.Field.Inv.spillLo⟩,
    ⟨4, 8, 8, .lit ProverX64V3Clmul.Field.Inv.spillHi⟩]

/-- The words up to the cache's insert: the frame's, the segment's g-power table (`184`), the
read-only ones. -/
def words : List Write := frameWords ++ ⟨1, 184, 8, .ptr 3 0⟩ :: roWords

/-- The callee-saved registers, kept from the handler's entry (ghosts `0` to `15`). -/
def savedRegs : List (Reg64 × Sym) :=
  [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].map fun r ↦ (r, .var r.idx)

/-- Where the handler writes: a callee's return slot (`R - 8`), the error at `192(%rsp)`, the
fault's tag at `528(%rsp)`, the segment. -/
def dirtyRs : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 200, 304), (0, 536, 540), (1, 0, 272)]

/-- The stride's and the first power's addresses as the code forms them. -/
def covAliases : List (Sym × Nat × Int) :=
  [(mkAdd64 (mkAdd64 (.var 35) (mkBin .mul .W64 kHi (.lit 8))) (.lit 0), 5, 0),
    (mkAdd64 (mkAdd64 (.ptr 3 0) (mkBin .mul .W64 kLo (.lit 8))) (.lit 136), 6, 0)]

/-- The directives the jumps of the handler's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) := [(273, 286), (284, 9716), (291, 1430), (309, 250), (1432, 250)]

/-- The handler's exits: the hint loop's next hint, the error exit. -/
def exits : List Nat := [250, 9716]

/-- The cuts of the walk from the entry: the exits and the product. -/
def entryCuts : List Nat := [250, 9716, 292]

/-- The cuts of the walk after `ExecError::new`: also the cover test, where the error's niche
test would fall through. -/
def errCuts : List Nat := [250, 9716, 286]

/-- A cut of the handler at `i`: the regions `r`, the registers `regs`, the words `ws`, the
aliases `al`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (ret : Nat := 0) : Cut2 where
  i := i
  rs := r
  regs := regs ++ savedRegs
  words := ws
  aliases := al
  bounds := [alignFact 4 16]
  labels := [(spillLabel, 4)]
  ro := [2, 3, 4, 5, 6]
  dirty := dirtyRs
  ret := ret

/-- `.LBB520_32`, the handler's entry: RDI the hint, R10 the segment; the call of
`ExecError::new` returns to `281`. -/
def entry : Cut2 :=
  mkCut 269 rs [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0), (.r10, .ptr 1 0)] words (ret := 281)

/-- The product, the table covering `k`: RAX `fp + offset`, RCX the table, RSI `k / 64`, R10 the
segment; the call of `insert` returns to `309`. -/
def cov : Cut2 :=
  mkCut 292 covRs
    [(.rsp, .ptr 0 8), (.rax, .bin .add .W64 (.var 30) (.un (.bytes 0 4) .W64 (.var 33))),
      (.rcx, .ptr 3 0), (.rsi, kHi), (.r10, .ptr 1 0)] words covAliases 309

/-- After `ExecError::new`: the error's site capacity (ghost 40) at `192(%rsp)`. -/
def afterErr : Cut2 := mkCut 281 rs [(.rsp, .ptr 0 8)] (words ++ [⟨0, 200, 8, .var 40⟩])

/-- After the cache's `insert`, which may have written the whole segment. -/
def afterIns : Cut2 := mkCut 309 rs [(.rsp, .ptr 0 8)] (frameWords ++ roWords)

/-- The handler's exit to the hint loop's next hint. -/
def exitNext : Cut2 := mkCut 250 rs [(.rsp, .ptr 0 8)] frameWords

/-- The handler's exit to the error exit, the error at `192(%rsp)`. -/
def exitErr : Cut2 := mkCut 9716 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩])

/-- The stride's and the first power's addresses, the new regions' ghosts at the cover test's
edge. -/
def σCov : List (Nat × Sym) := covAliases.mapIdx fun j q ↦ (24 + j, q.1)

end

end ProverX64V3Clmul.Execute.SegWalk.FrameAddress
