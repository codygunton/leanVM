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
- `286` (`.LBB520_36`): the table's cover test, the product, the call of the cache's `insert`
  (returning to `309`), or `abandoned` (`.LBB520_238`, `1430`);
- `250` (`.LBB520_30`): the hint loop's next hint.

Region 0 is the frame below the loop's RSP `R` (a callee's return slot, then the 2792 bytes of
locals and pushes; its `8` is `R`), region 1 the segment (R10, `0(%rsp)`), region 2 the hint
(RDI), region 3 the g-power table (`184` of the segment), region 4 the stride `strides[k / 64]`,
region 5 `first[k % 64]`, region 6 the product's 16-byte lookup `.LCPI520_0` (`G_SPILL`'s).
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
stride (23), the first power (24), the lookup (25). -/
def rs : List (Nat × Nat) :=
  [(17, frameBytes + 8), (20, 272), (21, 8), (22, 648), (23, 8), (24, 8), (25, 16)]

/-- The loop's locals the handler reads: the segment (`0(%rsp)`), `fp` (`64`), the constant `27`
(`96`, the product's reduction), the program (`128`) and the pc (`136`), the cache's address
(`496`); the segment's g-power table (`184`); the hint's offset; the table's strides' count and
pointer (`16`, `8`), the stride and the first power; the lookup's words. -/
def words : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 72, 8, .var 30⟩, ⟨0, 104, 8, .lit 27⟩, ⟨0, 112, 8, .lit 0⟩,
    ⟨0, 136, 8, .var 31⟩, ⟨0, 144, 4, .var 32⟩, ⟨0, 504, 8, .ptr 1 192⟩, ⟨1, 184, 8, .ptr 3 0⟩,
    ⟨2, 4, 4, .var 33⟩, ⟨3, 16, 8, .var 34⟩, ⟨3, 8, 8, .var 35⟩, ⟨4, 0, 8, .var 36⟩,
    ⟨5, 0, 8, .var 37⟩, ⟨6, 0, 8, .lit ProverX64V3Clmul.Field.Inv.spillLo⟩,
    ⟨6, 8, 8, .lit ProverX64V3Clmul.Field.Inv.spillHi⟩]

/-- The stride's and the first power's addresses as the code forms them. -/
def aliases : List (Sym × Nat × Int) :=
  [(mkAdd64 (mkAdd64 (.var 35) (mkBin .mul .W64 kHi (.lit 8))) (.lit 0), 4, 0),
    (mkAdd64 (mkAdd64 (.ptr 3 0) (mkBin .mul .W64 kLo (.lit 8))) (.lit 136), 5, 0)]

/-- The directives the jumps of the handler's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) := [(273, 286), (284, 9716), (291, 1430), (309, 250), (1432, 250)]

/-- The handler's cuts: the hint loop's next hint, the error exit. -/
def cuts : List Nat := [250, 9716]

/-- The cuts of the walk after `ExecError::new`: also the cover test, where the error's niche
test would fall through. -/
def errCuts : List Nat := [250, 9716, 286]

/-- `.LBB520_32`, the handler's entry: RDI the hint, R10 the segment. -/
def entry : Cut2 where
  i := 269
  rs := rs
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0), (.r10, .ptr 1 0)]
  words := words
  aliases := aliases
  bounds := [alignFact 6 16]
  labels := [(spillLabel, 6)]
  ro := [2, 3, 4, 5, 6]
  dirty := [(0, 0, frameBytes)]

/-- After `ExecError::new`: the error's site capacity (ghost 40) at `192(%rsp)`, the word at
`200` (ghost 41). -/
def afterErr : Cut2 where
  i := 281
  rs := rs
  regs := [(.rsp, .ptr 0 8)]
  words := words ++ [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 4, .var 41⟩]
  aliases := aliases
  bounds := [alignFact 6 16]
  labels := [(spillLabel, 6)]
  ro := [2, 3, 4, 5, 6]
  dirty := [(0, 0, frameBytes)]

/-- After the cache's `insert`. -/
def afterIns : Cut2 where
  i := 309
  rs := rs
  regs := [(.rsp, .ptr 0 8)]
  words := words
  aliases := aliases
  bounds := [alignFact 6 16]
  labels := [(spillLabel, 6)]
  ro := [2, 3, 4, 5, 6]
  dirty := [(0, 0, frameBytes)]

end

end ProverX64V3Clmul.Execute.SegWalk.FrameAddress
