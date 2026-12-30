module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Field.Inv.Ops

/-!
# `walk::<Segment>`'s allocation path (x86-64): the cuts

The four `Alloc*` hints share the allocation (`execute.rs:1078-1088`) from `.LBB520_579`
(directive 4242), entered with the pointer's offset `ptr` at `48(%rsp)` and the size in R12D:
the cell `fp + ptr`, its check; `next_free + size`, its check; `g_grow(next_free')` (the
abandoned flag `|=` the cover test), `g_note(next_free)` (the cache's insert of `g^next_free`),
`ensure(next_free' - 1)` (`used`), `g_pow(next_free)`, and `put(cell, g^next_free)`, inlined:
`ensure(cell)`, `store` through `slot` (an own page cell, or `over`'s overlay cell), the event of a
put on a cell not its own (`grow_one` of the events' `Vec`), `spread` from a linked cell. Then
`next_free` back to `524(%rsp)` and the hint loop's next hint. Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `4242` (`entry`): `fp + ptr < MAX_CELLS`, else `ExecError::new` (back at `4254`,
  `afterErr1`), the error exit `9593` (`.LBB520_1550`);
- `4258` (`chk2`): `next_free + size ≤ MAX_CELLS`, else `ExecError::new` (`.LBB520_1553`, back at `9654`,
  `afterErr2`), then `9580` (`.LBB520_1586`), where the error goes to the result;
- `g_grow`, then the cover test of `next_free`: covered, `4277` (`cov1`, the product of the
  stride and the first power) and the cache's insert (back at `4292`, `afterIns`), the `ensure`
  of `used`; or `abandoned` and the `ensure`; both to `4302` (`join1`, `.LBB520_587`);
- `g_pow`: the cover test again, `4307` (`cov2`, the product) or `1`; to `4328` (`join2`,
  `.LBB520_591`) with the word `g^next_free` (ghost 27);
- from `join2`, `put(cell, g^next_free)` is a `PutKit` copy with its own cuts (`Alloc.Put`), then
  `next_free'` to `524(%rsp)` and the hint loop's next hint (250).

Region 0 is the frame from a callee's return slot (`R - 8`, 2808 bytes), region 1 the segment,
region 2 the g-power table (`184` of the segment), region 3 the product's lookup `.LCPI520_0`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Alloc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame below the loop's RSP from a callee's return slot. -/
abbrev frameBytes : Nat := 2808

/-- The lookup's label. -/
def spillLabel : Label := ".LCPI520_0"

/-- The regions: the frame (ghost 17), the segment (20), the g-power table (22), the lookup (23). -/
def rs : List (Nat × Nat) := [(17, frameBytes), (20, 272), (22, 648), (23, 16)]

/-- The loop's locals the path reads: the segment (`0(%rsp)`), the pc (`12`, `u32`), the offset
`ptr` (`48`, `u32`), `fp` (`64`), the program (`88`), the constant `27` (`96`), the program and the
pc again (`128`, `136`), the cache's address (`496`). -/
def frameWords : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 20, 4, .var 39⟩, ⟨0, 56, 4, .var 33⟩, ⟨0, 72, 8, .var 30⟩,
    ⟨0, 96, 8, .var 38⟩, ⟨0, 104, 8, .lit 27⟩, ⟨0, 112, 8, .lit 0⟩, ⟨0, 136, 8, .var 31⟩,
    ⟨0, 144, 4, .var 32⟩, ⟨0, 504, 8, .ptr 1 192⟩]

/-- `next_free` (`524(%rsp)`, `u32`). -/
def nfW : Write := ⟨0, 532, 4, .var 37⟩

/-- The segment's page table and its length (`72`, `80`). -/
def pgW : List Write := [⟨1, 72, 8, .var 44⟩, ⟨1, 80, 8, .var 45⟩]

/-- The read-only words: the table's strides' pointer and count (`8`, `16`), the lookup. -/
def roWords : List Write :=
  [⟨2, 16, 8, .var 34⟩, ⟨2, 8, 8, .var 35⟩, ⟨3, 0, 8, .lit ProverX64V3Clmul.Field.Inv.spillLo⟩,
    ⟨3, 8, 8, .lit ProverX64V3Clmul.Field.Inv.spillHi⟩]

/-- The words every cut up to the cell keeps: the frame's, `next_free`, the segment's g-power
table (`184`) and page table, the read-only ones. -/
def words : List Write := frameWords ++ nfW :: ⟨1, 184, 8, .ptr 2 0⟩ :: roWords ++ pgW

/-- `next_free`, zero-extended. -/
def nfS : Sym := .un (.bytes 0 4) .W64 (.var 37)

/-- `next_free + size` (`next_free'`), the size R12D at the entry (ghost 36). -/
def nf'S : Sym := .bin .add .W64 nfS (.un .trunc .W32 (.var 36))

/-- The pointer's cell `fp + ptr`. -/
def cellS : Sym := .bin .add .W64 (.var 30) (.un (.bytes 0 4) .W64 (.var 33))

/-- `next_free / 64` and `next_free % 64`. -/
def hiS : Sym := .bin .shr .W32 nfS (.lit 6)
def loS : Sym := .bin .and .W32 nfS (.lit 63)

/-- The tests: `next_free' ≤ MAX_CELLS` (`next_free' < 2^28 + 1`), `next_free < next_free'` (`u32`),
`g_note`'s and `g_pow`'s cover test of `next_free`, `g_grow`'s of `next_free'`. -/
def regionS : SBool := .cmp .ult .W64 nf'S (.lit 268435457)
def nfLtS : SBool := .cmp .ult .W32 nfS nf'S
def covS : SBool := .cmp .ult .W64 hiS (.var 34)
def growS : SBool := .cmp .ult .W64 (.bin .shr .W64 nf'S (.lit 6)) (.var 34)

/-- `ensure`'s new `used` (`cmpq; cmovaq`): `next_free'` over `used` (`248` of the segment). -/
def usedS : Sym :=
  .ite ((SBool.cmp .ult .W64 nf'S (.load 1 248 8)).not.and
      (SBool.cmp .eq .W64 nf'S (.load 1 248 8)).not) nf'S (.load 1 248 8)

/-- `g_grow`'s abandoned flag (`setae; orb`): the flag or'd with the cover test's failure. -/
def flagS : Sym :=
  .bin .or .W8 (.load 1 264 1)
    (.bin .merge .W8 (.bin .shr .W64 nf'S (.lit 6)) (.ite growS.not (.lit 1) (.lit 0)))

/-- The stride's address, `strides + 8 (next_free / 64)`, and the first power's,
`g + 136 + 8 (next_free % 64)`. -/
def strideS : Sym := .bin .add .W64 (.var 35) (.bin .mul .W64 hiS (.lit 8))
def firstS : Sym := .bin .add .W64 (.bin .add .W64 (.ptr 2 0) (.bin .mul .W64 loS (.lit 8))) (.lit 136)

/-- `next_free'` at `1092(%rsp)`, from `join1` on. -/
def nf'W : Write := ⟨0, 1100, 4, .un .trunc .W32 nf'S⟩

/-- What the path and the four handlers before it write in the frame (offsets from `R - 8`): a
callee's return slot, `24` to `52`, the error at `192`, `next_free` and the fault at `524` to
`576`, `848` to `864`, `next_free'` at `1092`, `1536` to `1584`; and the segment. -/
def baseDirty : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 32, 60), (0, 200, 304), (0, 532, 584), (0, 856, 872), (0, 1100, 1104),
    (0, 1544, 1592), (1, 0, 272)]

/-- A cut of the path at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (ret : Nat := 0) (born : List Nat := [])
    (ro : List Nat := [2, 3]) (dirtyX : List (Nat × Nat × Nat) := []) : Cut2 where
  i := i
  rs := r
  regs := regs ++ [(.r15, .var Reg64.r15.idx)]
  words := ws
  aliases := al
  bounds := [alignFact 3 16]
  labels := [(spillLabel, 3)]
  ro := ro
  dirty := baseDirty ++ dirtyX
  ret := ret
  born := born

/-- RSP, the cell in RBX. -/
def base : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, cellS)]

/-- RBP up to `join2` (ghost 47): its low byte becomes the cell's ownership. -/
def bp : Reg64 × Sym := (.rbp, .var 47)

/-- The stride's and the first power's addresses as the code forms them, regions 4 and 5. -/
def covAl : List (Sym × Nat × Int) :=
  [(mkAdd64 (mkAdd64 (.var 35) (mkBin .mul .W64 hiS (.lit 8))) (.lit 0), 4, 0),
    (mkAdd64 (mkAdd64 (.ptr 2 0) (mkBin .mul .W64 loS (.lit 8))) (.lit 136), 5, 0)]

/-- At the products, also the stride (ghost 24) and the first power (25). -/
def covRs : List (Nat × Nat) := rs ++ [(24, 8), (25, 8)]

/-- The new regions' ghosts at an edge to a product. -/
def σCov : List (Nat × Sym) := covAl.mapIdx fun j q ↦ (24 + j, q.1)

/-- `.LBB520_76`, `Alloc`'s entry (507): RDI the hint (region 1, its 12 bytes read); the offset
`ptr` to `48(%rsp)`, the size to R12D, then the path. -/
def start : Cut2 where
  i := 507
  rs := [(17, frameBytes), (21, 12)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)]
  words := []
  ro := [1]

/-- `.LBB520_579`, the path's entry: the size in R12; `ExecError::new` of the cell returns at
`4254`. -/
def entry : Cut2 := mkCut 4242 rs [(.rsp, .ptr 0 8), (.r12, .var 36), bp] words (ret := 4254)

/-- Directive 4258, the cell below `MAX_CELLS` (in RBX): the region's check; `ExecError::new` of the region
returns at `9654`. -/
def chk2 : Cut2 := mkCut 4258 rs (base ++ [(.r12, .var 36), bp]) words (ret := 9654)


/-- The first product, `next_free` covered: the cache's insert returns to `4292`. -/
def cov1 : Cut2 :=
  mkCut 4277 covRs (base ++ [bp, (.rax, .ptr 2 0), (.rcx, loS), (.rdx, .ptr 1 0), (.r12, nf'S),
    (.r13, hiS), (.r14, nfS)]) words covAl 4292 (ro := [2, 3, 4, 5])

/-- After the cache's insert. -/
def afterIns : Cut2 := mkCut 4292 rs (base ++ [bp, (.r12, nf'S), (.r13, hiS), (.r14, nfS)]) words

/-- `.LBB520_587`, after `g_note` and `ensure`. -/
def join1 : Cut2 :=
  mkCut 4302 rs (base ++ [bp, (.r12, nf'S), (.r13, hiS), (.r14, nfS)]) (words ++ [nf'W])

/-- The second product, `g_pow`'s. -/
def cov2 : Cut2 :=
  mkCut 4307 covRs (base ++ [bp, (.rax, .ptr 2 0), (.rdi, .ptr 1 0), (.r13, hiS), (.r14, loS)])
    (words ++ [nf'W]) covAl (ro := [2, 3, 4, 5])

/-- `.LBB520_591`: the word `g^next_free` (ghost 27). -/
def join2 : Cut2 := mkCut 4328 rs (base ++ [bp, (.rdi, .ptr 1 0), (.r14, .var 27)]) (words ++ [nf'W])

/-- `ExecError::new`'s result words at `192(%rsp)`: the error's site capacity (ghost 40), the
next word (ghost 42). -/
def errWords : List Write := [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 8, .var 42⟩]

/-- After `ExecError::new`. -/
def afterErr1 : Cut2 := mkCut 4254 rs [(.rsp, .ptr 0 8)] (words ++ errWords)
def afterErr2 : Cut2 := mkCut 9654 rs [(.rsp, .ptr 0 8)] (words ++ errWords)

/-- The error exits: `.LBB520_1550` (the cell past `MAX_CELLS`; the error's first 12 bytes in RAX
and EBX) and `.LBB520_1586` (the region). -/
def exitErr1 : Cut2 :=
  mkCut 9593 rs [(.rsp, .ptr 0 8), (.rax, .var 40), (.rbx, .un (.bytes 0 4) .W64 (.var 42))]
    (frameWords ++ nfW :: errWords)
def exitErr2 : Cut2 := mkCut 9580 rs [(.rsp, .ptr 0 8)] (frameWords ++ nfW :: errWords)

/-- The jumps the path's walks meet (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(246, 4441), (511, 4242), (4246, 4258), (4257, 9593), (4263, 9644), (4274, 4319), (4294, 4301), (4305, 4325),
    (4318, 4328), (4323, 4295), (4324, 4301), (4340, 4345), (4342, 4345), (4344, 4355),
    (4354, 4366), (4360, 9665), (4365, 4370), (4373, 4384), (4375, 4380), (4377, 4380),
    (4379, 4399), (4383, 247), (4390, 244), (4394, 232), (4398, 232), (4403, 247), (4447, 247),
    (9654, 9580)]

end

end ProverX64V3Clmul.Execute.SegWalk.Alloc
