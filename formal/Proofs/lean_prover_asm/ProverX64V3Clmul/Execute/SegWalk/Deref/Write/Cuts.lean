module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Field.Inv.Ops

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: the cuts before the put

The write runs from `.LBB520_1053` (directive 6503) to the bumps' entry `.LBB520_1395` (8317).
Its entry `ent` dispatches on the mode byte at `144(%rsp)`: `Pc` (`k = pc + 2`, RBP) and `Fp`
(`k = fp`, `64(%rsp)`) are one code each, `g_note(k)` then `g_pow(k)` inlined, then `put(a2, g^k)`
(`Write/PcPut`, `Write/FpPut`); `Cell` goes to `.LBB520_1063` (6574, `Write/Cell`). Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

| cut | directive | what |
|---|---|---|
| `ent` | 6503 | the dispatch; `a3` to `24(%rsp)`; `k`'s stride against the strides' count |
| `pcCov`, `fpCov` | 6517, 6549 | `k` covered: `g^k`, the cache's `insert` (returning at 6534, 6565) |
| `pcIns`, `fpIns` | 6534, 6565 | after the insert: the cover test again |
| `pcPow`, `fpPow` | 6649, 6685 | `k` covered: `g^k` into R13 |
| `pcOut`, `fpOut` | 6662, 6699 | `g^k` (or `1`, the segment given up) in R13: `put`'s entry |

`k` not covered sets the flag `abandoned` (`264` of the segment) twice and puts `1`; the second
cover test's other branch (to `pcPow`, `fpPow` from the entry, to the abandon from the insert) is
never taken, its conditions contradicting.

Region 0 is the frame below the loop's RSP `R` (ghost 17), region 1 the segment (ghost 20), region
2 the g-power table (`184` of the segment, ghost 50), region 3 the product's lookup `.LCPI520_0`
(ghost 51); at the products region 4 the stride `strides[k / 64]` (ghost 59) and region 5
`first[k % 64]` (ghost 60). Ghosts: `a2`'s 8 bytes at `32(%rsp)` (`63`, the cell its low 32 bits), `pc + 2` (`52`, RBP),
`fp` (`53`, `64(%rsp)` and the `u32` at `124`), the mode byte (`55`), `a3` (`56`, `48(%rsp)`), the
strides' count and pointer (`57`, `58`), `g^k`'s lane (`61`, R13 at `pcOut`, `fpOut`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The lookup's label. -/
def spillLabel : Label := ".LCPI520_0"

/-- The frame (ghost 17), the segment (20), the g-power table (50), the lookup (51). -/
def rsW : List (Nat × Nat) := [(17, 2808), (20, 272), (50, 648), (51, 16)]

/-- At a product, also the stride (ghost 59) and the first power (ghost 60). -/
def rsCov : List (Nat × Nat) := rsW ++ [(59, 8), (60, 8)]

/-- The frame's words the write reads: the segment (`0(%rsp)`), the mode byte (`144`), `a3`
(`48`), `a2`'s 8 bytes (`32`), the field's reduction constant (`96`, `104`), the cache's address
(`496`), `fp` (`64`, and the `u32` at `124`). -/
def frameWords : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 152, 1, .var 55⟩, ⟨0, 56, 8, .var 56⟩, ⟨0, 40, 8, .var 63⟩,
    ⟨0, 104, 8, .lit 27⟩, ⟨0, 112, 8, .lit 0⟩, ⟨0, 504, 8, .ptr 1 192⟩, ⟨0, 72, 8, .var 53⟩,
    ⟨0, 132, 4, .var 53⟩]

/-- The read-only words: the segment's g-power table (`184`), the strides' count and pointer
(`16`, `8` of the table), the lookup's words. -/
def roWords : List Write :=
  [⟨1, 184, 8, .ptr 2 0⟩, ⟨2, 16, 8, .var 57⟩, ⟨2, 8, 8, .var 58⟩,
    ⟨3, 0, 8, .lit ProverX64V3Clmul.Field.Inv.spillLo⟩,
    ⟨3, 8, 8, .lit ProverX64V3Clmul.Field.Inv.spillHi⟩]

/-- `a3`'s copy at `24(%rsp)`, from the dispatch on. -/
def a3Word : Write := ⟨0, 32, 8, .un (.bytes 0 4) .W64 (.var 56)⟩

/-- Where the write writes before the put: a callee's return slot (`R - 8`), `24(%rsp)`, the
segment. -/
def dirtyW : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 32, 40), (1, 0, 272)]

/-- The lookup's alignment (region 3), which the product's `vmovdqa` needs. -/
def lkBound : List (Sym × Nat) := [alignFact 3 16]

/-- A cut of the write before the put at `i`; its bounds the lookup's alignment, or none
(`bd := []`) where no product follows before the next cut. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (ret : Nat := 0) (bd : List (Sym × Nat) := lkBound) :
    Cut2 where
  i := i
  rs := r
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  bounds := bd
  labels := [(spillLabel, 3)]
  ro := [2, 3, 4, 5]
  dirty := dirtyW
  ret := ret

/-- `Pc`'s `k / 64`, `k % 64` (RBP's `pc + 2`). -/
def kHiPc : Sym := .bin .shr .W64 (.var 52) (.lit 6)
def kLoPc : Sym := .bin .and .W32 (.un .trunc .W32 (.var 52)) (.lit 63)
/-- `Pc`'s `k % 64` after the insert (`andl $63, %ebp`). -/
def kLoPc' : Sym := .bin .and .W32 (.var 52) (.lit 63)

/-- `Fp`'s `k / 64`, `k % 64` (`fp`'s word). -/
def kHiFp : Sym := .bin .shr .W32 (.un .trunc .W32 (.var 53)) (.lit 6)
def kLoFp : Sym := .bin .and .W32 (.var 53) (.lit 63)

/-- The stride's and the first power's addresses, from `k / 64` and `k % 64`, the g-power table
at `gt`. -/
def covAliases (kHi kLo : Sym) (gt : Sym := .ptr 2 0) : List (Sym × Nat × Int) :=
  [(.bin .add .W64 (.var 58) (.bin .mul .W64 kHi (.lit 8)), 4, 0),
    (.bin .add .W64 (.bin .add .W64 gt (.bin .mul .W64 kLo (.lit 8))) (.lit 136), 5, 0)]

/-- The stride's and the first power's ghosts at the cover test's edge. -/
def σCov (kHi kLo : Sym) (gt : Sym := .ptr 2 0) : List (Nat × Sym) :=
  (covAliases kHi kLo gt).mapIdx fun j q ↦ (59 + j, q.1)

/-- `.LBB520_1053`, the write's entry: RBP `pc + 2`. -/
def ent : Cut2 := mkCut 6503 rsW [(.rsp, .ptr 0 8), (.rbp, .var 52)] (frameWords ++ roWords)

/-- The words from the dispatch on. -/
def words : List Write := a3Word :: frameWords ++ roWords

/-- The strides' count and pointer, the lookup's words. -/
def roWords' : List Write := roWords.tail

/-- After the insert, which may have written the whole segment: the g-power table's pointer at
`184` of the segment the call's memory result (ghost 62), an alias of region 2. -/
def insWords : List Write := a3Word :: frameWords ++ ⟨1, 184, 8, .var 62⟩ :: roWords'

/-- Region 2 is the g-power table the segment points to (ghost 62, `184` of the segment). -/
def insAlias : List (Sym × Nat × Int) := [(.var 62, 2, 0)]

/-- Directive 6517, `Pc`'s `k` covered: R14 `k / 64`, RAX the table; the insert returns at
6534. -/
def pcCov : Cut2 :=
  mkCut 6517 rsCov [(.rsp, .ptr 0 8), (.rbp, .var 52), (.r14, kHiPc), (.rax, .ptr 2 0)] words
    (covAliases kHiPc kLoPc) 6534

/-- Directive 6534, after `Pc`'s insert: R14 `k / 64`. -/
def pcIns : Cut2 :=
  mkCut 6534 rsW [(.rsp, .ptr 0 8), (.rbp, .var 52), (.r14, kHiPc)] insWords insAlias (bd := [])

/-- `.LBB520_1079`, `Pc`'s product after the insert: RAX the table (ghost 62). -/
def pcPow : Cut2 :=
  mkCut 6649 rsCov [(.rsp, .ptr 0 8), (.rbp, .var 52), (.r14, kHiPc), (.rax, .var 62),
    (.rdi, .ptr 1 0)] (a3Word :: frameWords ++ roWords') (covAliases kHiPc kLoPc' (.var 62) ++ insAlias)

/-- `.LBB520_1080`, `put`'s entry: R13 `g^k`'s lane (ghost 61), RDI the segment. -/
def pcOut : Cut2 :=
  mkCut 6662 rsW [(.rsp, .ptr 0 8), (.r13, .var 61), (.rdi, .ptr 1 0)] (a3Word :: frameWords)
    (bd := [])

/-- Directive 6549, `Fp`'s `k` covered: R14 `k / 64`, RAX the table; the insert returns at
6565. -/
def fpCov : Cut2 :=
  mkCut 6549 rsCov [(.rsp, .ptr 0 8), (.r14, kHiFp), (.rax, .ptr 2 0), (.rcx, .var 53)] words
    (covAliases kHiFp kLoFp) 6565

/-- Directive 6565, after `Fp`'s insert: R14 `k / 64`. -/
def fpIns : Cut2 :=
  mkCut 6565 rsW [(.rsp, .ptr 0 8), (.r14, kHiFp)] insWords insAlias (bd := [])

/-- `.LBB520_1084`, `Fp`'s product after the insert: RAX the table (ghost 62), RSI `a2`'s 8
bytes. -/
def fpPow : Cut2 :=
  mkCut 6685 rsCov [(.rsp, .ptr 0 8), (.r14, kHiFp), (.rax, .var 62), (.rdi, .ptr 1 0),
    (.rsi, .var 63)]
    (a3Word :: frameWords ++ roWords') (covAliases kHiFp kLoFp (.var 62) ++ insAlias)

/-- `.LBB520_1085`, `put`'s entry: R13 `g^k`'s lane (ghost 61), RDI the segment, RSI `a2`'s 8
bytes. -/
def fpOut : Cut2 :=
  mkCut 6699 rsW [(.rsp, .ptr 0 8), (.r13, .var 61), (.rdi, .ptr 1 0), (.rsi, .var 63)]
    (a3Word :: frameWords)
    (bd := [])

/-- `.LBB520_1063`, `Cell`'s entry: RDI the segment, R9 `a3` (from `48(%rsp)`). -/
def cellEnt : Cut2 :=
  mkCut 6574 rsW [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.r9, .un (.bytes 0 4) .W64 (.var 56))] words
    (bd := [])

/-- The directives the jumps of the write's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(6509, 6542), (6511, 6574), (6516, 6645), (6537, 6649), (6541, 6662), (6548, 6680), (6569,
    6685), (6573, 6699), (6584, 6589), (6586, 6600), (6588, 6600), (6595, 6622), (6597, 6600),
    (6599, 6622), (6603, 6607), (6629, 6634), (6631, 6992), (6633, 6992), (6637, 9665), (6644,
    6999), (6648, 6538), (6675, 6716), (6677, 6716), (6679, 6726), (6684, 6570), (6711, 6736),
    (6713, 6736), (6715, 6746), (6725, 7025), (6730, 9665), (6735, 7028), (6745, 7067), (6750,
    9665), (6755, 7070), (7007, 7010), (7009, 7015), (7012, 7121), (7014, 7121), (7019, 9665),
    (7024, 7126), (7031, 7074), (7037, 7058), (7041, 7045), (7060, 8317), (7066, 8317), (7073,
    7085), (7076, 7081), (7078, 7081), (7080, 7814), (7084, 8317), (7091, 7112), (7095, 7099),
    (7114, 8317), (7120, 8317), (7132, 7150), (7145, 7170), (7147, 7170), (7149, 7180), (7152,
    7194), (7165, 7555), (7167, 7555), (7169, 7565), (7179, 7576), (7184, 9665), (7192, 7583),
    (7193, 8265), (7199, 8315), (7564, 8257), (7569, 9665), (7575, 8261), (7582, 8265), (7591,
    7613), (7594, 7598), (7617, 8312), (7818, 8317), (8264, 8278), (8267, 8274), (8270, 8274),
    (8273, 8315), (8277, 8315), (8286, 8308), (8289, 8293), (8314, 9561), (9565, 8315), (9671,
    10713)]

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
