module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Field.Inv.Ops

/-!
# `walk::<Segment>`'s `AllocFrames` handler (x86-64): the cuts

From the handler's entry `.LBB520_125` (directive 760) to `g_log_below`'s copy
(`GLog.allocFrames`, 2433), from its join (2539) to the allocation path (4242), and to the
handler's error exits. The handler reads the hint (`ptr` to `48(%rsp)`, `size` in EBX, `end`,
`start_inverse` in R14, `tail` to `24(%rsp)`), the cell `t = fp + end` in R12 (`OutOfMemory` past
`MAX_CELLS`, through `ExecError::new` to 9660), its word by an inlined `Segment::observe`
(`GetKit`; segment in RDI, the not-own flag in R13B) into `32(%rsp)` (lanes 0 and 1, 16-aligned)
and RBP (lane 2), then `in_k` (`NotInK` through `ExecError::new` to 10190), the span
`x · start_inverse` (`vpclmulqdq` with `96(%rsp)` and `.LCPI520_0`: `NotAGPower(0)` if `0`,
through `ExecError::new` to 9807), the copy (key R12), after its join the size
`size · e + tail` (`OutOfMemory` past 32 bits, through `ExecError::new` to 9580) in R12D, or the
copy's miss 9694 (`NotAGPower`, to 9580). Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

| cut | directive | what |
|---|---|---|
| `entry` | 760 | RDI the hint (region 2) |
| `afterErr1` | 778 | after `ExecError::new` of `OutOfMemory` (result at `192(%rsp)`) |
| `own1` | 782 | `.LBB520_128`: R12 the cell `t`, the first own range's test |
| `pgO` | 794 | the first range's own cell: its page's slot (region 2, ghost 21) |
| `cellO` | 797 | its cell (region 2, ghost 22, born); RAX the page's pointer (ghost 48) |
| `pg2` | 1738 | the second range's own cell: its page's slot |
| `overR` | 1429 | back from `Segment::over`: RAX its cell |
| `cell` | 1739 | `.LBB520_299`, the slot's cell (region 2, born); R13B the not-own flag |
| `ev` | 2399 | `.LBB520_417`, the event `Unwritten(t)`; `grow_one<Event>` returns to 2407 |
| `evR` | 2407 | `.LBB520_419`, the events' `Vec` with room: R13 the length (ghost 38) |
| `evS` | 2412 | the new event's 32 bytes (region 2, ghost 23, born) |
| `obs` | 2416 | `.LBB520_420`, the observe done: the word at `32(%rsp)` and RBP (ghosts 24 to 26) |
| `prod` | 2416 | the same directive, a new piece: the span's product, `.LCPI520_0` (region 2); `NotInK` (`.LBB520_1571`)'s `ExecError::new` returns at 9764 |
| `glog` | 2433 | `g_log_below`'s copy: R12 the key (ghost 27) |
| `afterErr2` | 9764 | after it, to 10190 |
| `zero` | 9795 | `.LBB520_1574`, `NotAGPower(0)`; `ExecError::new` returns at 9807, the exit |
| `miss` | 9694 | `.LBB520_1563`, the copy's miss; `ExecError::new` returns at 9706 |
| `afterErr3` | 9706 | after it, to 9580 |
| `join` | 2539 | `.LBB520_441`, the copy's join: EBP the logarithm (ghost 62) |
| `oom` | 9572 | `.LBB520_442`, `OutOfMemory`; `ExecError::new` returns at 9580, the exit |

The bounds panic is `.LBB520_898` (9665). `GetKit`'s convention as `AllocDyn.Cuts`', the frame
range the observe writes `32(%rsp)`'s 16 bytes (`os = [40]`, 16-aligned); the handler's own ghosts
(from `50`): the hint `q` (`50`), `size` (`51`), `ptr` (`52`), `start_inverse`'s lane (`53`),
`tail` (`54`), `fp` (`55`), the program (`56`), the pc (`57`), the next segment's first frame
(`58`, `59`), the logarithm (`62`); `end` (`49`), the page's pointer on the first range's path
(`48`), the key (`27`); after an `ExecError::new`, its result's words (`40`, `42`,
`ErrStep.errRes`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocFrames

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20): `PutKit.rs`. -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- With the hint's first 16 bytes (ghost 50) as region 2. -/
def rsH : List (Nat × Nat) := rs ++ [(50, 16)]

/-- The loop's locals: the segment (`0(%rsp)`), `fp` (`64`), the program (`128`, `88`), the pc
(`136`, `12`), the constant `27` (`96`, `HintLocals.c27`). -/
def frameWords : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 72, 8, .var 55⟩, ⟨0, 136, 8, .var 56⟩, ⟨0, 144, 4, .var 57⟩,
    ⟨0, 96, 8, .var 56⟩, ⟨0, 20, 4, .var 57⟩, ⟨0, 104, 8, .lit 27⟩, ⟨0, 112, 8, .lit 0⟩]

/-- `ptr` at `48(%rsp)`, from the entry on. -/
def ptrW : Write := ⟨0, 56, 4, .un (.bytes 0 4) .W64 (.var 52)⟩

/-- The hint's fields: `ptr` (`4`), `size` (`8`), `end` (`12`), `tail` (`16`), `start_inverse`
(`24`). -/
def hintWords : List Write :=
  [⟨2, 4, 4, .var 52⟩, ⟨2, 8, 4, .var 51⟩, ⟨2, 12, 4, .var 49⟩, ⟨2, 16, 4, .var 54⟩,
    ⟨2, 24, 8, .var 53⟩]

/-- `tail` at `24(%rsp)`. -/
def tailW : Write := ⟨0, 32, 4, .un (.bytes 0 4) .W64 (.var 54)⟩

/-- The word read: lanes 0 and 1 at `32(%rsp)`. -/
def laneWs : List Write := [⟨0, 40, 8, .var 24⟩, ⟨0, 48, 8, .var 25⟩]

/-- The lookup's label. -/
def spillLabel : Label := ".LCPI520_0"

/-- The segment's words the observe reads: the own ranges, the page table, the next segment's
first frame. -/
def segWords : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩, ⟨1, 240, 4, .var 58⟩, ⟨1, 244, 4, .var 59⟩]

/-- Where the handler writes before 4242: a callee's return slot, `tail` at `24`, the word at `32`,
`ptr` at `48`, the error at `192`, the fault at `528`, the segment. -/
def dirtyRs : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 32, 36), (0, 40, 56), (0, 56, 60), (0, 200, 304), (0, 536, 640), (1, 0, 272)]

/-- A born region's dirty range: all of it. -/
def bornDirty (r : List (Nat × Nat)) (j : Nat) : Nat × Nat × Nat := (j, 0, ((r[j]?).map (·.2)).getD 0)

/-- A cut at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0)
    (bd : List (Sym × Nat) := []) (lb : List (Label × Nat) := []) : Cut2 where
  i := i
  rs := r
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  bounds := [alignFactAt 0 40 16] ++ bd
  labels := lb
  dirty := dirtyRs ++ born.map (bornDirty r)
  born := born
  ro := ro
  ret := ret

/-- The words of the observe's cuts up to the slot's cell: the frame's, `ptr`, the segment's. -/
def words : List Write := frameWords ++ ptrW :: tailW :: segWords

/-- The words of the cuts after a call on the segment: the frame's, `ptr`, `tail`. -/
def wordsF : List Write := frameWords ++ [ptrW, tailW]

/-- What the handler keeps in registers: `size` in RBX, `start_inverse`'s lane in R14. -/
def keepR : List (Reg64 × Sym) := [(.rbx, .un (.bytes 0 4) .W64 (.var 51)), (.r14, .var 53)]

/-- `.LBB520_125`, the handler's entry: RDI the hint; `ExecError::new` of `OutOfMemory` returns
at 778. -/
def entry : Cut2 :=
  mkCut 760 (rs ++ [(50, 32)]) [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0)]
    (frameWords ++ segWords ++ hintWords) (ro := [2]) (ret := 778)

/-- `ExecError::new`'s result at `192(%rsp)` (`ErrStep.errRes`): its word (ghost 40), the next
(ghost 42). -/
def errAt : List Write := [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 8, .var 42⟩]

/-- After `ExecError::new` of `OutOfMemory`. -/
def afterErr1 : Cut2 := mkCut 778 rs [(.rsp, .ptr 0 8)] (frameWords ++ errAt)

/-- `.LBB520_128`: R12 the cell `t`. -/
def own1 : Cut2 := mkCut 782 rs ([(.rsp, .ptr 0 8), (.r12, .var 33)] ++ keepR) words (ret := 1429)

/-- The page table's slot's address, `pgt + 8 (t >> 16)` (`PutKit.pg_leaf`'s). -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 794, the first range's own cell: its page's slot (region 2, ghost 21); RAX the
page's index, RDX the page table, ECX `t`. -/
def pgO : Cut2 :=
  mkCut 794 (rs ++ [(21, 8)])
    ([(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.r12, .var 33), (.rax, .var 37), (.rdx, .var 45),
      (.rcx, .un .trunc .W32 (.var 33))] ++ keepR) words [(slotSym, 2, 0)] (ro := [2])

/-- The cell's offset in its page, `32 (t % 2^16)`, as the code forms it from ECX. -/
def offS : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 (.un .trunc .W32 (.var 33))) (.lit 5)

/-- The first range's own cell's address, the page's pointer (ghost 48) and its offset. -/
def cellOSym : Sym := mkAdd64 (mkAdd64 (.var 48) (mkBin .mul .W64 offS (.lit 1))) (.lit 0)

/-- Directive 797, the first range's own cell (region 2, ghost 22, born): RAX the page's pointer,
RCX the cell's offset in its page (`offS`). -/
def cellO : Cut2 :=
  mkCut 797 (rs ++ [(22, 32)])
    ([(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.r12, .var 33), (.rax, .var 48), (.rcx, offS)] ++ keepR)
    words [(cellOSym, 2, 0)] (born := [2])

/-- Directive 1738, the second range's own cell: its page's slot (region 2, ghost 21); RAX the
cell's offset in its page, RCX the page's index, RDX the page table, R13B the not-own flag. -/
def pg2 : Cut2 :=
  mkCut 1738 (rs ++ [(21, 8)])
    ([(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.r12, .var 33), (.r13, .var 34), (.rax, .var 36),
      (.rcx, .var 37), (.rdx, .var 45)] ++ keepR) words [(slotSym, 2, 0)] (ro := [2])

/-- Directive 1429, back from `Segment::over`: RAX its cell (region 2, ghost 22, born). -/
def overR : Cut2 :=
  mkCut 1429 (rs ++ [(22, 32)])
    ([(.rsp, .ptr 0 8), (.r12, .var 33), (.r13, .var 34), (.rax, .ptr 2 0)] ++ keepR)
    wordsF (born := [2])

/-- `.LBB520_299`, the slot's cell (region 2, ghost 22, at RAX, born); R13B the not-own flag. -/
def cell : Cut2 :=
  mkCut 1739 (rs ++ [(22, 32)])
    ([(.rsp, .ptr 0 8), (.r12, .var 33), (.r13, .var 34), (.rax, .ptr 2 0)] ++ keepR)
    words (born := [2])

/-- The word read past the slot's cell: lanes 0 and 1 at `32(%rsp)`, lane 2 in RBP. -/
def wordR : List (Reg64 × Sym) := [(.rbp, .var 26)]

/-- `.LBB520_417`, the event `Unwritten(t)`; `grow_one<Event>` returns to 2407. -/
def ev : Cut2 :=
  mkCut 2399 rs ([(.rsp, .ptr 0 8), (.r12, .var 33)] ++ wordR ++ keepR) (wordsF ++ laneWs)
    (ret := 2407)

/-- `.LBB520_419`, the events' `Vec` with room: R13 the length (ghost 38). -/
def evR : Cut2 :=
  mkCut 2407 rs ([(.rsp, .ptr 0 8), (.r12, .var 33), (.r13, .var 38)] ++ wordR ++ keepR)
    (wordsF ++ laneWs)

/-- The new event's address, the events' pointer (ghost 39) and `32 len`
(`PutKit.evSlot_leaf`'s). -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 2412, the new event's 32 bytes (region 2, ghost 23, born): RAX the events' pointer,
RCX `32 len`, RDX the segment. -/
def evS : Cut2 :=
  mkCut 2412 (rs ++ [(23, 32)])
    ([(.rsp, .ptr 0 8), (.r12, .var 33), (.r13, .var 38), (.rax, .var 39),
      (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)] ++ wordR ++ keepR)
    (wordsF ++ laneWs) [(evSym, 2, 0)] (born := [2])

/-- `.LBB520_420`, the observe done: the word at `32(%rsp)` and RBP. -/
def obs : Cut2 := mkCut 2416 rs ([(.rsp, .ptr 0 8)] ++ wordR ++ keepR) (wordsF ++ laneWs)

/-- `.LBB520_420` again, a new piece's entry (a label region cannot join at an edge, and `obs` is
`GetKit`'s, over the frame and the segment only): the span's product, `.LCPI520_0` (region 2,
16-aligned); `NotInK`'s `ExecError::new` (`.LBB520_1571`) returns at 9764. -/
def prod : Cut2 :=
  mkCut 2416 (rs ++ [(23, 16)]) ([(.rsp, .ptr 0 8)] ++ wordR ++ keepR) (wordsF ++ laneWs)
    (ro := [2]) (ret := 9764) (bd := [alignFact 2 16]) (lb := [(spillLabel, 2)])

/-- Directive 2433, `g_log_below`'s copy (`GLog.allocFrames`): R12 the key (ghost 27). -/
def glog : Cut2 := mkCut 2433 rs ([(.rsp, .ptr 0 8), (.r12, .var 27)] ++ keepR) wordsF

/-- After `ExecError::new` of `NotInK`. -/
def afterErr2 : Cut2 := mkCut 9764 rs [(.rsp, .ptr 0 8)] (frameWords ++ errAt)

/-- `.LBB520_1574`, `NotAGPower(0)`; `ExecError::new` returns at 9807, the exit. -/
def zero : Cut2 := mkCut 9795 rs [(.rsp, .ptr 0 8)] frameWords (ret := 9807)

/-- `.LBB520_1563`, the copy's miss: R12 the key; `ExecError::new` returns at 9706. -/
def miss : Cut2 := mkCut 9694 rs [(.rsp, .ptr 0 8), (.r12, .var 27)] frameWords (ret := 9706)

/-- After `ExecError::new` of `NotAGPower` at the miss. -/
def afterErr3 : Cut2 := mkCut 9706 rs [(.rsp, .ptr 0 8)] (frameWords ++ errAt)

/-- `.LBB520_441`, the copy's join: EBP the logarithm (ghost 62). -/
def join : Cut2 := mkCut 2539 rs ([(.rsp, .ptr 0 8), (.rbp, .var 62)] ++ keepR) wordsF

/-- `.LBB520_442`, `OutOfMemory` past 32 bits; `ExecError::new` returns at 9580, the exit. -/
def oom : Cut2 := mkCut 9572 rs [(.rsp, .ptr 0 8)] frameWords (ret := 9580)

/-- The error exits: `.LBB520_1555` (9660, the error's first 12 bytes in RAX and R12D),
`.LBB520_1611` (10190), `.LBB520_1575` (9807), `.LBB520_1586` (9580). -/
def exit9660 : Cut2 :=
  mkCut 9660 rs [(.rsp, .ptr 0 8), (.rax, .var 40), (.r12, .un (.bytes 0 4) .W64 (.var 42))]
    (frameWords ++ errAt)
def exit10190 : Cut2 := mkCut 10190 rs [(.rsp, .ptr 0 8)] (frameWords ++ errAt)
def exit9807 : Cut2 := mkCut 9807 rs [(.rsp, .ptr 0 8)] (frameWords ++ errAt)
def exit9580 : Cut2 := mkCut 9580 rs [(.rsp, .ptr 0 8)] (frameWords ++ errAt)

/-- The allocation path's entry (4242): R12D the size, from the leaf. -/
def exitPath : Cut2 := mkCut 4242 rs [(.rsp, .ptr 0 8)] wordsF

/-- The bounds panic. -/
def panicI : Nat := 9665

/-- The jumps of the handler's paths (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(770, 782), (781, 9660), (785, 1418), (787, 1418), (791, 9665), (801, 1756), (802, 2416),
    (1425, 1729), (1429, 1739), (1733, 9665), (1745, 2396), (1747, 2416), (1749, 1756),
    (1752, 2399), (1755, 2399), (1759, 2416), (2398, 2416), (2403, 2407), (2421, 9750),
    (2432, 9795), (2532, 2539), (2533, 9694), (2538, 9694), (2547, 9572), (2548, 4242),
    (9706, 9580), (9764, 10190)]

end

end ProverX64V3Clmul.Execute.SegWalk.AllocFrames
