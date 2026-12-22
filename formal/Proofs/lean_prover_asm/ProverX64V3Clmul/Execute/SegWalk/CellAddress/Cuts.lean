module

public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Cuts

/-!
# `walk::<Segment>`'s `CellAddress` handler (x86-64): the cuts

`RHint::CellAddress { ptr, cell }` (`execute.rs:1018`): the cell `c = fp + cell` (an error past
`MAX_CELLS`), `m.g_grow(c)` and `m.g_pow(c)` (`Segment::g_grow`, `g_pow`, `segments.rs:712`,
`716`, inlined: the segment gives up when the shared table does not cover `c`, and the power is
then `1`; else `strides[c / 64]` times `first[c % 64]`, the product inlined), then
`m.put(at(fp, ptr)?, g^c)` (`Segment`'s `Machine::put`, `segments.rs:651`, inlined: `ensure`, the
slot, own in its page or else `over`'s, the store, the event `Put` if not own, `spread` if the
cell was linked). Directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `803` (`.LBB520_132`): the entry, from the hint loop's jump table; `c` and its check;
- `815`: after `ExecError::new` (`c` past `MAX_CELLS`); its `Ok` niche test goes to `9716`
  (`.LBB520_1567`), the error exit, else falls into `820`;
- `829`: the table covers `c`: the stride and the first power, their product;
- `1436` (`.LBB520_240`): the power in R14; the cell `p = fp + ptr` and its check;
- `1449`: after `ExecError::new` (`p` past `MAX_CELLS`); the error exit `9593` (`.LBB520_1550`),
  with the error's first 12 bytes in RAX and EBX; else falls into `1453`;
- `1535`: `p` own, its page `p >> 16` in the page table: the page's pointer;
- `1890` (`.LBB520_338`): the slot's 32 bytes at RAX (own in its page, or `over`'s bucket);
- `1907` (`.LBB520_342`): the event `Put` into the events' `Vec`, at its length R13;
- `1927`: after `spread`;
- `250` (`.LBB520_30`): the hint loop's next hint.

Region 0 is the frame below the loop's RSP `R`, region 1 the segment, region 2 the hint, region 3
the g-power table, region 4 the product's lookup (as `FrameAddress`'s). Region 5 is, at `829`, the
stride (region 6 the first power); at `1535` the page's pointer in the page table; at `1890` the
slot; at `1907` the event's 32 bytes. The slot and the event are born regions: the callees' outer
memory (a segment's own cell, or a block of the segment's), written whole.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CellAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open FrameAddress (frameBytes spillLabel)

@[expose] public section

/-- The hint's bytes the handler reads: the tag, `ptr` at `4`, `cell` at `8`. -/
abbrev hintRead : Nat := 12

/-- The regions: the frame (ghost 17), the segment (20), the hint (21), the g-power table (22), the
lookup (23). -/
def rs : List (Nat × Nat) := [(17, frameBytes + 8), (20, 272), (21, hintRead), (22, 648), (23, 16)]

/-- The loop's locals the handler reads: `FrameAddress`'s, and the hint's address (`32`). -/
def frameWords : List Write := FrameAddress.frameWords ++ [⟨0, 40, 8, .ptr 2 0⟩]

/-- The read-only words: the hint's `cell` (ghost 33) and `ptr` (ghost 36); the table's strides'
count and pointer; the lookup's words. -/
def roWords : List Write :=
  [⟨2, 8, 4, .var 33⟩, ⟨2, 4, 4, .var 36⟩, ⟨3, 16, 8, .var 34⟩, ⟨3, 8, 8, .var 35⟩,
    ⟨4, 0, 8, .lit ProverX64V3Clmul.Field.Inv.spillLo⟩,
    ⟨4, 8, 8, .lit ProverX64V3Clmul.Field.Inv.spillHi⟩]

/-- The page table's pointer (`72` of the segment, ghost 43) and length (`80`, ghost 46). -/
def pageWords : List Write := [⟨1, 72, 8, .var 43⟩, ⟨1, 80, 8, .var 46⟩]

/-- The words up to the power: the frame's, the segment's g-power table (`184`) and page table,
the read-only ones. -/
def words : List Write := frameWords ++ ⟨1, 184, 8, .ptr 3 0⟩ :: pageWords ++ roWords

/-- The words of the put: the frame's and the read-only ones. -/
def putWords : List Write := frameWords ++ roWords

/-- The word `g^c` at `192(%rsp)` (`spread`'s argument): the power and two zero limbs. -/
def vWords : List Write := [⟨0, 200, 8, .var 41⟩, ⟨0, 208, 8, .lit 0⟩, ⟨0, 216, 8, .lit 0⟩]

/-- The error's first 16 bytes at `192(%rsp)` (ghosts 40, 42). -/
def errWords : List Write := [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 8, .var 42⟩]

/-- The callee-saved registers the handler has not written yet (ghosts `0` to `15`). -/
def savedOf (rs : List Reg64) : List (Reg64 × Sym) := rs.map fun r ↦ (r, .var r.idx)

/-- Before the power: all six. -/
def saved0 : List (Reg64 × Sym) := savedOf [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- From the power on: RBX, RBP, R12, R13, R15 (R14 holds the power). -/
def saved1 : List (Reg64 × Sym) := savedOf [.rbx, .rbp, .r12, .r13, .r15]

/-- From the cell `p` on: RBP, R12, R13, R15. -/
def saved2 : List (Reg64 × Sym) := savedOf [.rbp, .r12, .r13, .r15]

/-- Where the handler writes: a callee's return slot (`R - 8`), the error and the word `g^c` at
`192(%rsp)`, the fault's tag at `528(%rsp)`, the segment. -/
def dirtyRs : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 200, 304), (0, 536, 540), (1, 0, 272)]

/-- A cut over a born region 5 (the slot or the event), written whole. -/
def slotDirty : List (Nat × Nat × Nat) := dirtyRs ++ [(5, 0, 32)]

/-- The cell `c = fp + cell`, `u32`. -/
def cSym : Sym := .un .trunc .W32 (.bin .add .W64 (.var 30) (.un (.bytes 0 4) .W64 (.var 33)))

/-- `c / 64`. -/
def cHi : Sym := .bin .shr .W32 cSym (.lit 6)

/-- `c % 64`. -/
def cLo : Sym := .bin .and .W32 cSym (.lit 63)

/-- The cell `p = fp + ptr`, 64 bits, as the code adds it. -/
def pSym : Sym := .bin .add .W64 (.var 30) (.un (.bytes 0 4) .W64 (.var 36))

/-- `p`'s low 32 bits. -/
def pLo : Sym := .un .trunc .W32 pSym

/-- The stride's and the first power's addresses as the code forms them. -/
def covAliases : List (Sym × Nat × Int) :=
  [(mkAdd64 (mkAdd64 (.var 35) (mkBin .mul .W64 cHi (.lit 8))) (.lit 0), 5, 0),
    (mkAdd64 (mkAdd64 (.ptr 3 0) (mkBin .mul .W64 cLo (.lit 8))) (.lit 136), 6, 0)]

/-- The page table's slot of `p`'s page (`p >> 16`, ghost 45), region 5. -/
def pageAliases : List (Sym × Nat × Int) :=
  [(mkAdd64 (mkAdd64 (.var 43) (mkBin .mul .W64 (.var 45) (.lit 8))) (.lit 0), 5, 0)]

/-- The event's slot at the length R13 (ghost 47) from the events' pointer, region 5. -/
def pushAliases : List (Sym × Nat × Int) :=
  [(mkAdd64 (.load 1 8 8) (mkBin .shl .W64 (.var 47) (.lit 5)), 5, 0)]

/-- The directives the jumps of the handler's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(807, 820), (818, 9716), (828, 1433), (842, 1436), (1441, 1453), (1452, 9593), (1466, 1519),
    (1468, 1519), (1470, 1529), (1528, 1886), (1534, 9665), (1539, 1890), (1893, 1936),
    (1899, 1919), (1903, 1907), (1921, 250), (1927, 250), (1938, 2198), (1940, 2198),
    (1942, 2198), (1946, 250), (2201, 250), (9720, 9608)]

/-- A cut of the handler at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (ro : List Nat := [2, 3, 4]) (born : List Nat := [])
    (dirty : List (Nat × Nat × Nat) := dirtyRs) : Cut2 where
  i := i
  rs := r
  regs := regs
  words := ws
  aliases := al
  bounds := [alignFact 4 16]
  labels := [(spillLabel, 4)]
  ro := ro
  born := born
  dirty := dirty

/-- `.LBB520_132`, the handler's entry: RDI the hint, R10 the segment. -/
def entry : Cut2 :=
  mkCut 803 rs ([(.rsp, .ptr 0 8), (.rdi, .ptr 2 0), (.r10, .ptr 1 0)] ++ saved0) words

/-- After `ExecError::new` for `c`: the error's first 16 bytes. -/
def afterErr : Cut2 := mkCut 815 rs ([(.rsp, .ptr 0 8)] ++ saved0) (words ++ errWords)

/-- The product, the table covering `c`: RAX `c`, RCX the table, RDX `c / 64`, R10 the segment;
the stride (region 5, ghost 24) and the first power (region 6, ghost 25). -/
def cov : Cut2 :=
  mkCut 829 (rs ++ [(24, 8), (25, 8)])
    ([(.rsp, .ptr 0 8), (.rax, .bin .add .W64 (.var 30) (.un (.bytes 0 4) .W64 (.var 33))),
      (.rcx, .ptr 3 0), (.rdx, cHi), (.r10, .ptr 1 0)] ++ saved0) words covAliases
    (ro := [2, 3, 4, 5, 6])

/-- `.LBB520_240`: the power in R14 (ghost 41). -/
def pw : Cut2 :=
  mkCut 1436 rs ([(.rsp, .ptr 0 8), (.r14, .var 41)] ++ saved1) (frameWords ++ pageWords ++ roWords)

/-- After `ExecError::new` for `p`: the error's first 16 bytes. -/
def afterErr2 : Cut2 :=
  mkCut 1449 rs ([(.rsp, .ptr 0 8), (.rbx, pSym), (.r14, .var 41)] ++ saved2)
    (frameWords ++ pageWords ++ roWords ++ errWords)

/-- `p` own, its page in the table: RAX `p`, RCX its page (ghost 45), RDX the segment, RBP's low
byte the event flag (ghost 44); the page table's slot (region 5, ghost 26). -/
def page : Cut2 :=
  mkCut 1535 (rs ++ [(26, 8)])
    [(.rsp, .ptr 0 8), (.rax, pLo), (.rbx, pSym), (.rcx, .var 45), (.rdx, .ptr 1 0),
      (.rbp, .var 44), (.r14, .var 41), (.r15, .var 15)]
    (frameWords ++ pageWords ++ roWords ++ vWords) pageAliases (ro := [2, 3, 4, 5])

/-- `.LBB520_338`: the slot's 32 bytes (region 5, ghost 27) at RAX. -/
def slot : Cut2 :=
  mkCut 1890 (rs ++ [(27, 32)])
    [(.rsp, .ptr 0 8), (.rax, .ptr 5 0), (.rbx, pSym), (.rbp, .var 44), (.r14, .var 41),
      (.r15, .var 15)] (putWords ++ vWords) (born := [5]) (dirty := slotDirty)

/-- `.LBB520_342`: the event `Put` (region 5, ghost 28) into the events' `Vec` at its length R13
(ghost 47); R12 the state byte (ghost 48). -/
def push : Cut2 :=
  mkCut 1907 (rs ++ [(28, 32)])
    [(.rsp, .ptr 0 8), (.rbx, pSym), (.r12, .var 48), (.r13, .var 47), (.r14, .var 41),
      (.r15, .var 15)] (putWords ++ vWords) pushAliases (born := [5])
    (dirty := slotDirty)

/-- After `spread`. -/
def afterSpread : Cut2 := mkCut 1927 rs [(.rsp, .ptr 0 8), (.r15, .var 15)] putWords

/-- The handler's exit to the hint loop's next hint. -/
def exitNext : Cut2 := mkCut 250 rs [(.rsp, .ptr 0 8), (.r15, .var 15)] frameWords

/-- The error exit `9716`: the error at `192(%rsp)`, its first 12 bytes in RCX and EAX. -/
def exitErr : Cut2 :=
  mkCut 9716 rs [(.rsp, .ptr 0 8), (.rcx, .var 40), (.rax, .un (.bytes 0 4) .W64 (.var 42)),
    (.r15, .var 15)] (frameWords ++ errWords)

/-- The error exit `9593`: the error at `192(%rsp)`, its first 12 bytes in RAX and EBX. -/
def exitErr2 : Cut2 :=
  mkCut 9593 rs [(.rsp, .ptr 0 8), (.rax, .var 40), (.rbx, .un (.bytes 0 4) .W64 (.var 42)),
    (.r15, .var 15)] (frameWords ++ errWords)

/-- The cuts of the walks. -/
def cuts : List Nat := [250, 9716, 9593, 829, 1436, 1535, 1890, 1907]

end

end ProverX64V3Clmul.Execute.SegWalk.CellAddress
