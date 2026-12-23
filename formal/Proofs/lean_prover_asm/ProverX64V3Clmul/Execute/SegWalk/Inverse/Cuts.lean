module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Cuts

/-!
# `walk::<Segment>`'s `Inverse` handler (x86-64): the cuts

`RHint::Inverse { value, dst }` (`execute.rs:1241`): the cell `a = fp + value` (`OutOfMemory` past
`MAX_CELLS`, through `ExecError::new` to 9593), its word by an inlined `Segment::observe`
(`GetKit`), the cell `p = fp + dst` (the same error), the word's inverse (`F192::inv` inlined:
`m = φ(k) · φ²(k)`, the norm's `c0`, `F64::inv` of it, `t = m · n⁻¹`; zero for a zero word),
then `put(p, t)` inlined (a `PutKit` copy) to the next hint (250). Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`.

Three pieces, each over its own context:

- the observe and `p` (`GetKit`'s convention; the cuts after a call on the segment state only the
  frame's words, `PutKit.PCtx` over the handler's context): region 0
  the frame from `R - 8` (ghost 17), region 1 the segment (ghost 20); the handler's own ghosts
  the hint (`50`, also region 2 at the entry and `pD`), `fp` (`55`), the program (`56`), the pc
  (`57`), the next segment's first frame (`58`, `59`), the hint's `value` (`60`) and `dst` (`61`);
  the word read in `24`, `25`, `26` (R13, R14, R12); `p` in `49` at `vIn`;

  | cut | directive | what |
  |---|---|---|
  | `entry` | 310 (`.LBB520_38`) | RDI the hint (region 2), R10 the segment; `ExecError::new` returns at 322 |
  | `afterErr1` | 322 | its result at `192(%rsp)`; on to 9593 |
  | `own1` | 326 (`.LBB520_41`) | EBX the cell `a`; `over` returns at 1363 |
  | `pgO` | 338 | the first range's own cell: its page's slot (region 2, ghost 21) |
  | `cellO` | 341 | its cell (region 2, ghost 22, born): RAX the page (ghost 48) |
  | `pg2` | 1603 | the second range's own cell: its page's slot |
  | `overR` | 1363 | back from `Segment::over`: RAX its cell |
  | `cell` | 1604 (`.LBB520_268`) | the slot's cell; BPL the not-own flag (ghost 34) |
  | `ev` | 1985 (`.LBB520_358`) | the event `Unwritten(a)`; `grow_one<Event>` returns at 1993 |
  | `evR` | 1993 (`.LBB520_360`) | the events' `Vec` with room: RBP the length (ghost 38) |
  | `evS` | 1998 | the new event's 32 bytes (region 2, ghost 23, born) |
  | `obs` | 2002 (`.LBB520_361`) | the observe done |
  | `pD` | 2004 | the hint again (region 2, read-only); `ExecError::new` returns at 2015 |
  | `afterErr2` | 2015 | its result; on to 9593 |
  | `vIn` | 2019 (`.LBB520_364`) | the piece's end: EBX `p` (ghost 49) |
  | `exitErr` | 9593 (`.LBB520_1550`) | the error at `192(%rsp)`, its first 12 bytes in RAX and EBX |

- the inverse (`Arith.Back.Inv`'s cuts and ghosts, its code with `k` in R13, R14, R12: the frame
  and the lookup `.LCPI520_1`, region 1, ghost 62), `p` in RBX (ghost 39);

  | cut | directive | what |
  |---|---|---|
  | `V0` | 2019 | `k` in R13, R14, R12 (13, 23, 14); zero to `VP` |
  | `A1`, `B1` | 2056, 2067 | `m`'s product, unreduced and its `y^0`, `y^1` limbs reduced |
  | `VN` | 2077 | `m`: XMM7 (lanes 0, 1), RSI (lane 2): 44, 45, 46 |
  | `A2` | 2093 | the norm's `y^0` coefficient in XMM0; `m` at `48(%rsp)`, `32(%rsp)` |
  | `VF` | 2106 | after `F64::inv` (2105): RAX its result (ghost 47) |
  | `A3` | 2112 | `t`'s `y^0`, `y^1` coefficients unreduced |
  | `B3` | 2124 | those reduced (37, 38), its `y^2` coefficient unreduced (35, 36) |
  | `VP` | 2147 (`.LBB520_368`) | `t` (or zero) in R13, R8, R14 (51, 52, 53), at `48(%rsp)` and `192` |

- the put (`PutKit`'s convention over the context at 2147): `start` 2147, `ens` 2155 (the own
  test writes `32(%rsp)` with `t`'s lane 1, `nlim`), `pgSlot` 2181, `cell` 2187 (`.LBB520_375`),
  `stored` 2207, `grow` 2216 (`.LBB520_383`, `grow_one` returns there), `evSlot` 2221, `linked`
  2228 (`.LBB520_384`; `spread` returns at 2236, `afterSpread`), `exit` 250 (`.LBB520_30`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Inverse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Field.Powers (tableLanes)

@[expose] public section

/-! ## The observe and `p` -/

/-- The frame (ghost 17) and the segment (ghost 20). -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- With the hint's first 12 bytes (ghost 50). -/
def rsH : List (Nat × Nat) := rs ++ [(50, 12)]

/-- The loop's locals: the segment (`0(%rsp)`), the hint (`32`), `fp` (`64`), the program
(`128`) and the pc (`136`). -/
def frameWords : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 40, 8, .var 50⟩, ⟨0, 72, 8, .var 55⟩, ⟨0, 136, 8, .var 56⟩,
    ⟨0, 144, 4, .var 57⟩]

/-- The segment's words the observe reads: the own ranges, the page table, the next segment's
first frame. -/
def segWords : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩, ⟨1, 240, 4, .var 58⟩, ⟨1, 244, 4, .var 59⟩]

/-- The hint's fields: `value` (`4`, ghost 60), `dst` (`8`, ghost 61). -/
def hintWords : List Write := [⟨2, 4, 4, .var 60⟩, ⟨2, 8, 4, .var 61⟩]

/-- Where the piece writes: a callee's return slot, the error at `192`, the fault at `528`, the
segment. -/
def dirtyRs : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 200, 304), (0, 536, 540), (1, 0, 272)]

/-- The slot's cell's bytes, dirty (`over` may have entered it). -/
def cellDirty : List (Nat × Nat × Nat) := dirtyRs ++ [(2, 0, 32)]

/-- A cut of the observe's piece at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := dirtyRs) : Cut2 where
  i := i
  rs := r
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  dirty := dirty
  born := born
  ro := ro
  ret := ret

/-- The words of the observe's cuts before the slot's cell. -/
def words : List Write := frameWords ++ segWords

/-- `.LBB520_38`, the handler's entry (`ObsKit.EntryShape`): RDI the hint, R10 the segment; the
loop's locals and their other copies (`ObsKit.frameWords`); `ExecError::new` returns at 322. -/
def entry : Cut2 :=
  mkCut 310 rsH [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0), (.r10, .ptr 1 0)]
    (ObsKit.frameWords ++ ObsKit.segWords ++ hintWords) (ro := [2]) (ret := 322)

/-- `ExecError::new`'s result at `192(%rsp)` (`ErrStep.errRes`): its word (ghost 40), the next
(ghost 42). -/
def errAt : List Write := [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 8, .var 42⟩]

/-- After `ExecError::new` of `OutOfMemory` for `a`. -/
def afterErr1 : Cut2 := mkCut 322 rs [(.rsp, .ptr 0 8)] (frameWords ++ errAt)

/-- `.LBB520_41`, the own test: EBX the cell `a` (ghost 33); `over` returns at 1363. -/
def own1 : Cut2 := mkCut 326 rs [(.rsp, .ptr 0 8), (.rbx, .var 33)] words (ret := 1363)

/-- The page table's slot's address, `pgt + 8 (t >> 16)` (`PutKit.pg_leaf`'s). -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 338, the first range's own cell: its page's slot (region 2, ghost 21); RAX the
page's index, RDX the page table, ECX `a`. -/
def pgO : Cut2 :=
  mkCut 338 (rs ++ [(21, 8)])
    [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rbx, .var 33), (.rax, .var 37), (.rdx, .var 45),
      (.rcx, .un .trunc .W32 (.var 33))] words [(slotSym, 2, 0)] (ro := [2])

/-- The cell's offset in its page, `32 (a % 2^16)`, as the code forms it from ECX. -/
def offS : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 (.un .trunc .W32 (.var 33))) (.lit 5)

/-- The first range's own cell's address, the page's pointer (ghost 48) and its offset. -/
def cellOSym : Sym := mkAdd64 (mkAdd64 (.var 48) (mkBin .mul .W64 offS (.lit 1))) (.lit 0)

/-- Directive 341, the first range's own cell (region 2, ghost 22, born): RAX the page's pointer,
RCX the cell's offset. -/
def cellO : Cut2 :=
  mkCut 341 (rs ++ [(22, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rax, .var 48), (.rcx, offS)] words [(cellOSym, 2, 0)]
    (born := [2]) (dirty := cellDirty)

/-- Directive 1603, the second range's own cell: its page's slot (region 2, ghost 21); RAX the
cell's offset, RCX the page's index, RDX the page table, BPL the not-own flag (ghost 34). -/
def pg2 : Cut2 :=
  mkCut 1603 (rs ++ [(21, 8)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 34), (.rax, .var 36), (.rcx, .var 37),
      (.rdx, .var 45)] words [(mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8)), 2, 0)]
    (ro := [2])

/-- Directive 1363, back from `Segment::over`: RAX its cell (region 2, ghost 22, born). -/
def overR : Cut2 :=
  mkCut 1363 (rs ++ [(22, 32)]) [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 34),
    (.rax, .ptr 2 0)] frameWords (born := [2]) (dirty := cellDirty)

/-- `.LBB520_268`, the slot's cell (region 2, ghost 22, at RAX, born). -/
def cell : Cut2 :=
  mkCut 1604 (rs ++ [(22, 32)]) [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 34),
    (.rax, .ptr 2 0)] frameWords (born := [2]) (dirty := cellDirty)

/-- The word read: its lanes in R13, R14, R12 (ghosts 24, 25, 26). -/
def wordR : List (Reg64 × Sym) := [(.r13, .var 24), (.r14, .var 25), (.r12, .var 26)]

/-- `.LBB520_358`, the event `Unwritten(a)`; `grow_one<Event>` returns at 1993. -/
def ev : Cut2 :=
  mkCut 1985 rs ([(.rsp, .ptr 0 8), (.rbx, .var 33)] ++ wordR) frameWords (ret := 1993)

/-- `.LBB520_360`, the events' `Vec` with room: RBP the length (ghost 38). -/
def evR : Cut2 :=
  mkCut 1993 rs ([(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 38)] ++ wordR) frameWords

/-- The new event's address, the events' pointer (ghost 39) and `32 len`. -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 1998, the new event's 32 bytes (region 2, ghost 23, born): RAX the events' pointer,
RCX `32 len`, RDX the segment. -/
def evS : Cut2 :=
  mkCut 1998 (rs ++ [(23, 32)])
    ([(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 38), (.rax, .var 39),
      (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)] ++ wordR) frameWords
    [(evSym, 2, 0)] (born := [2])

/-- `.LBB520_361`, the observe done: the word in R13, R14, R12. -/
def obs : Cut2 := mkCut 2002 rs ([(.rsp, .ptr 0 8)] ++ wordR) frameWords

/-- Directive 2004, the hint again (region 2, ghost 50, read-only, at RAX); `ExecError::new`
returns at 2015. -/
def pD : Cut2 :=
  mkCut 2004 rsH ([(.rsp, .ptr 0 8), (.rax, .ptr 2 0)] ++ wordR) frameWords [(.var 50, 2, 0)]
    (ro := [2]) (ret := 2015)

/-- After `ExecError::new` of `OutOfMemory` for `p`. -/
def afterErr2 : Cut2 := mkCut 2015 rs [(.rsp, .ptr 0 8)] (frameWords ++ errAt)

/-- `.LBB520_364`, the piece's end: RBX `p` (ghost 49), the word. -/
def vIn : Cut2 := mkCut 2019 rs ([(.rsp, .ptr 0 8), (.rbx, .var 49)] ++ wordR) frameWords

/-- The error exit `.LBB520_1550` (9593): the error at `192(%rsp)`, its first 12 bytes in RAX
and EBX. -/
def exitErr : Cut2 :=
  mkCut 9593 rs [(.rsp, .ptr 0 8), (.rax, .var 40), (.rbx, .un (.bytes 0 4) .W64 (.var 42))]
    (frameWords ++ errAt)

/-- The jumps of the observe's paths (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(314, 326), (325, 9593), (329, 1352), (331, 1352), (335, 9665), (345, 1621), (346, 2002),
    (1359, 1594), (1363, 1604), (1598, 9665), (1610, 1982), (1612, 2002), (1614, 1621),
    (1617, 1985), (1620, 1985), (1624, 2002), (1984, 2002), (1989, 1993), (2007, 2019),
    (2018, 9593)]

/-! ## The inverse -/

/-- Where the inverse writes: a callee's return slot, `32(%rsp)` to `64`, `192` to `216`. -/
def dirtyV : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 40, 72), (0, 200, 224)]

/-- A cut of the inverse at `i` (`Arith.Back.Inv`'s convention: region 0 the frame, ghost 17,
region 1 the lookup `.LCPI520_1`, ghost 62): RSP the frame's `8`, RBX `p` (ghost 39), then
`regs`; the segment at `0(%rsp)` (ghost 20); the frame's 16-byte stores 16-aligned, the lookup
aligned and read-only. -/
def mkV (i : Nat) (regs : List (Reg64 × Sym)) (vr : List (RegMm × List Sym)) (ws : List Write)
    (ret : Nat := 0) : Cut2 where
  i := i
  rs := Arith.Back.Inv.rsF
  regs := (.rsp, .ptr 0 8) :: (.rbx, .var 39) :: regs ++ [(.r15, .var 15)]
  vregs := vr
  words := ⟨0, 8, 8, .var 20⟩ :: ws ++ Arith.Back.Inv.lkW
  bounds := [alignFactAt 0 40 16, alignFactAt 0 56 16, alignFactAt 0 200 16, alignFact 1 16]
  labels := [(Arith.Back.Inv.spill1Label, 1)]
  ro := [1]
  dirty := dirtyV
  ret := ret

/-- `k`'s lanes 1 and 2 in R14, R12 (ghosts 23, 14). -/
def kR : List (Reg64 × Sym) := [(.r14, .var 23), (.r12, .var 14)]

/-- `.LBB520_364`: `k`'s lanes in R13, R14, R12 (ghosts 13, 23, 14). -/
def V0 : Cut2 := mkV 2019 ((.r13, .var 13) :: kR) [] []

/-- `m`'s unreduced product: XMM2 the low qwords, XMM3 the high, XMM1 `y^2`'s; XMM0 `k`'s lane 0. -/
def A1 : Cut2 := mkV 2056 kR ((.mm0, [.var 13]) :: Arith.Back.Inv.unred .mm2 .mm3 .mm1) []

/-- `m`'s `y^0`, `y^1` limbs reduced (XMM7); `y^2`'s high nibble (XMM2), the lookup (XMM6). -/
def B1 : Cut2 :=
  mkV 2067 kR
    [(.mm0, [.var 13]), (.mm7, [.var 37, .var 38]),
      (.mm2, [ProverX64V3Clmul.Field.Powers.maskB, ProverX64V3Clmul.Field.Powers.maskB]),
      (.mm1, [.var 35, .var 36]), (.mm6, tableLanes)] []

/-- `m`: XMM7 (lanes 0, 1), RSI (lane 2). -/
def VN : Cut2 :=
  mkV 2077 (kR ++ [(.rsi, .var 46)])
    [(.mm0, [.var 13]), (.mm7, [.var 44, .var 45]), (.mm6, tableLanes)] []

/-- `m` at `48(%rsp)` (lanes 0, 1) and `32(%rsp)` (lane 2, then zero). -/
def mW : List Write :=
  [⟨0, 56, 8, .var 44⟩, ⟨0, 64, 8, .var 45⟩, ⟨0, 40, 8, .var 46⟩, ⟨0, 48, 8, .lit 0⟩]

/-- The norm's `y^0` coefficient, unreduced (XMM0); `m` stored; `F64::inv` returns to 2106. -/
def A2 : Cut2 := mkV 2093 [] [(.mm0, [.var 31, .var 33]), (.mm6, tableLanes)] mW (ret := 2106)

/-- After `F64::inv`: RAX its result (ghost 47). -/
def VF : Cut2 := mkV 2106 [(.rax, .var 47)] [] mW

/-- `t`'s unreduced `y^0`, `y^1` coefficients: XMM3 the low qwords, XMM1 the high; XMM0 the
inverse. -/
def A3 : Cut2 :=
  mkV 2112 [] [(.mm3, [.var 31, .var 32]), (.mm1, [.var 33, .var 34]), (.mm0, [.var 47])] mW

/-- `t`'s `y^0`, `y^1` limbs reduced (XMM2, R13, R8), its `y^2` coefficient unreduced (XMM0); the
lookup (XMM4). -/
def B3 : Cut2 :=
  mkV 2124 [(.r13, .var 37), (.r8, .var 38)]
    [(.mm2, [.var 37, .var 38]), (.mm0, [.var 35, .var 36]), (.mm4, tableLanes)] []

/-- `t` at `48(%rsp)` (lanes 0, 1) and `192(%rsp)`: ghosts 51, 52, 53. -/
def tW : List Write :=
  [⟨0, 56, 8, .var 51⟩, ⟨0, 64, 8, .var 52⟩, ⟨0, 200, 8, .var 51⟩, ⟨0, 208, 8, .var 52⟩,
    ⟨0, 216, 8, .var 53⟩]

/-- `.LBB520_368`, the put's entry: `t` in R13, R8, R14. -/
def VP : Cut2 := mkV 2147 [(.r13, .var 51), (.r8, .var 52), (.r14, .var 53)] [] tW

/-- The inverse's jumps. -/
def jtV : List (Nat × Nat) := [(2023, 2139), (2138, 2147)]

/-! ## The put -/

/-- The segment's words `put` reads before its slot: the own ranges, the page table. -/
def segWordsP : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩]

/-- The word `put` writes: lanes 0, 1 at `48(%rsp)`, all three at `192(%rsp)`. -/
def valWords : List Write :=
  [⟨0, 56, 8, .var 30⟩, ⟨0, 64, 8, .var 31⟩, ⟨0, 200, 8, .var 30⟩, ⟨0, 208, 8, .var 31⟩,
    ⟨0, 216, 8, .var 32⟩]

/-- Lane 1 at `32(%rsp)`, from the own test on. -/
def lane1W : Write := ⟨0, 40, 8, .var 31⟩

/-- Where the put writes: a callee's return slot, `32(%rsp)`, the segment. -/
def dirtyP : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 40, 48), (1, 0, 272)]

/-- The own test's frame write: lane 1 at `32(%rsp)`. -/
def nlim : List (Nat × Nat × Nat) := [(0, 40, 48)]

/-- A cut of the put at `i`: the word at `48(%rsp)` 16-aligned (`vmovdqa`). -/
def mkP (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := dirtyP) : Cut2 where
  i := i
  rs := r
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  bounds := [alignFactAt 0 56 16]
  dirty := dirty
  born := born
  ro := ro
  ret := ret

/-- The segment's word at `0(%rsp)`. -/
def segW0 : List Write := [⟨0, 8, 8, .ptr 1 0⟩]

/-- `.LBB520_368`, the put's entry: RBX `p` (ghost 33), the word in R13, R8, R14 (30, 31, 32). -/
def start : Cut2 :=
  mkP 2147 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r13, .var 30), (.r8, .var 31), (.r14, .var 32)]
    (segW0 ++ valWords ++ ⟨1, 248, 8, .var 44⟩ :: segWordsP)

/-- `ensure`'s `used`, ghost 47. -/
def usedW : Write := ⟨1, 248, 8, .var 47⟩

/-- Directive 2155, after `ensure(p)`: RAX `p` as a `u32`, RDI the segment; `over` returns at
2187. -/
def ens : Cut2 :=
  mkP 2155 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r13, .var 30), (.r8, .var 31), (.r14, .var 32),
      (.rax, .un .trunc .W32 (.var 33)), (.rdi, .ptr 1 0)]
    (segW0 ++ valWords ++ usedW :: segWordsP) (ret := 2187)

/-- The registers the store keeps: `p`, the word's lanes 0 and 2, the not-own flag (RBP, ghost
34). -/
def keptRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r13, .var 30), (.r14, .var 32), (.rbp, .var 34)]

/-- The words after the own test: lane 1 also at `32(%rsp)`. -/
def valWords1 : List Write := valWords ++ [lane1W]

/-- Directive 2181, the page's slot (region 2, ghost 21) new: RDX the page table, RCX the page's
index (ghost 37), RAX the cell's offset in its page (ghost 36). -/
def pgSlot : Cut2 :=
  mkP 2181 (rs ++ [(21, 8)]) (keptRegs ++ [(.rax, .var 36), (.rdx, .var 45), (.rcx, .var 37)])
    (segW0 ++ valWords1 ++ usedW :: segWordsP) [(slotSym, 2, 0)] (ro := [2])

/-- `.LBB520_375`, the slot's cell (region 2, ghost 22, at RAX) new, born, dirty. -/
def cellP : Cut2 :=
  mkP 2187 (rs ++ [(22, 32)]) (keptRegs ++ [(.rax, .ptr 2 0)]) (segW0 ++ valWords1) (born := [2])
    (dirty := dirtyP ++ [(2, 0, 32)])

/-- Directive 2207, the cell stored: R12 its old state (ghost 48); `grow_one` returns at 2216. -/
def stored : Cut2 :=
  mkP 2207 rs (keptRegs ++ [(.r12, .var 48)]) (segW0 ++ valWords1) (ret := 2216)

/-- `.LBB520_383`, the events' `Vec` with room: R13 the length (ghost 38). -/
def grow : Cut2 :=
  mkP 2216 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 32), (.r12, .var 48),
    (.r13, .var 38)] (segW0 ++ valWords1)

/-- Directive 2221, the new event's 32 bytes (region 2, ghost 23) new, born: RAX the events'
pointer, RCX `32 len`, RDX the segment. -/
def evSlot : Cut2 :=
  mkP 2221 (rs ++ [(23, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 32), (.r12, .var 48), (.r13, .var 38),
      (.rax, .var 39), (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)]
    (segW0 ++ valWords1) [(evSym, 2, 0)] (born := [2])

/-- `.LBB520_384`, the old state's test; `spread` returns at 2236. -/
def linked : Cut2 :=
  mkP 2228 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r12, .var 48)] (segW0 ++ valWords1)
    (ret := 2236)

/-- After `spread`. -/
def afterSpread : Cut2 := mkP 2236 rs [(.rsp, .ptr 0 8)] segW0

/-- `.LBB520_30`, `put` done: the hint loop's next hint. -/
def exit : Cut2 := mkP 250 rs [(.rsp, .ptr 0 8)] segW0

/-- The put's jumps (`jumpTable code`'s entries). -/
def jtP : List (Nat × Nat) :=
  [(2157, 2162), (2159, 2162), (2161, 2172), (2171, 2183), (2177, 9665), (2182, 2187),
    (2190, 2202), (2192, 2198), (2195, 2198), (2197, 250), (2201, 250), (2208, 2228), (2212, 2216),
    (2230, 250), (2236, 250)]

end

end ProverX64V3Clmul.Execute.SegWalk.Inverse
