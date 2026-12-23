module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Cuts

/-!
# `walk::<Segment>`'s `AllocArm` handler (x86-64): the cuts

From the handler's entry `.LBB520_52` (directive 384) to `g_log_below`'s copy (`GLog.allocArm`,
2282), from its join (2388) to the allocation path (4242), and to the handler's error exits. The
handler reads the hint (`ptr` to `48(%rsp)`, `sel`), the cell `t = fp + sel` in R12
(`OutOfMemory` past `MAX_CELLS`, through `ExecError::new` to 9660), its word by an inlined
`Segment::observe` (`GetKit`) into RBX, R14, R13, then `in_k` (`NotInK` through `ExecError::new`
to 10190); after the copy, the logarithm `e` in EBP, `sizes[e]` from the hint's slice into R12D
(`NotAGPower` past its length, through `ExecError::new` at 9862, the error then copied to the
result: the exit cut 9874 after the call), or the copy's miss 9681 (`NotAGPower`, to 9580).
Directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code`:

| cut | directive | what |
|---|---|---|
| `entry` | 384 | RDI the hint (region 2), R10 the segment |
| `afterErr1` | 398 | after `ExecError::new` of `OutOfMemory` (result at `192(%rsp)`) |
| `own1` | 403 | `.LBB520_56`: R12 the cell `t`, the first own range's test |
| `pgO` | 414 | the first range's own cell: its page's slot (region 2, ghost 21) |
| `cellO` | 417 | its cell (region 2, ghost 22, born); RAX the page's pointer (ghost 48) |
| `pg2` | 1664 | the second range's own cell: its page's slot |
| `overR` | 1388 | back from `Segment::over`: RAX its cell |
| `cell` | 1665 | `.LBB520_284`, the slot's cell (region 2, born); BPL the not-own flag |
| `ev` | 2261 | `.LBB520_391`, the event `Unwritten(t)`; `grow_one<Event>` returns to 2269 |
| `evR` | 2269 | `.LBB520_393`, the events' `Vec` with room: RBP the length (ghost 38) |
| `evS` | 2274 | the new event's 32 bytes (region 2, ghost 23, born) |
| `obs` | 2278 | `.LBB520_394`, the observe done: the word in RBX, R14, R13 (ghosts 24 to 26) |
| `glog` | 2282 | `g_log_below`'s copy: RBX the key |
| `inK` | 9780 | `.LBB520_1573`, `NotInK`; `ExecError::new` returns at 9794 |
| `afterErr2` | 9794 | after it (result at `192(%rsp)`), to 10190 |
| `miss` | 9681 | `.LBB520_1561`, the copy's miss: `NotAGPower(x)`; `ExecError::new` returns at 9693 |
| `afterErr3` | 9693 | after it, to 9580 |
| `join` | 2388 | `.LBB520_414`, the copy's join: EBP the logarithm (ghost 62), the hint at `32(%rsp)` |
| `oob` | 9862 | `.LBB520_1581`, `NotAGPower` past the sizes; `ExecError::new` returns at 9874 |
| `pick` | 2394 | the size `sizes[e]` (region 2, ghost 65, 4 bytes) |

The bounds panic is `.LBB520_898` (9665). `GetKit`'s convention as `AllocDyn.Cuts`'; the
handler's own ghosts (`ObsKit`'s, from `50`): the hint `q` (`50`), `fp` (`55`), the program (`56`),
the pc (`57`), the next segment's first frame (`58`, `59`), the hint's fields `ptr` (`60`) and `sel`
(`61`); the page's pointer on the first range's path (`48`), the logarithm (`62`), the sizes'
length (`63`) and pointer (`64`), the size's place (`65`), `e` (`66`); after an `ExecError::new`,
its result's words (`40`, `42`, `ErrStep.errRes`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocArm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20): `PutKit.rs`. -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- The hint's fields (`ObsKit.hintWords`): `ptr` (`4`, ghost 60), `sel` (`8`, ghost 61). -/
def fs (ptr sel : Nat) : List (Nat × Nat × Nat) := [(4, 4, ptr), (8, 4, sel)]

/-- The loop's locals: the segment (`0(%rsp)`), `fp` (`64`), the program (`128`, `88`), the pc
(`136`, `12`). -/
def frameWords : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 72, 8, .var 55⟩, ⟨0, 136, 8, .var 56⟩, ⟨0, 144, 4, .var 57⟩,
    ⟨0, 96, 8, .var 56⟩, ⟨0, 20, 4, .var 57⟩]

/-- `ptr` at `48(%rsp)`, from the entry on. -/
def ptrW : Write := ⟨0, 56, 4, .un (.bytes 0 4) .W64 (.var 60)⟩

/-- The hint's slice of sizes: its pointer (`24`), its length (`32`). -/
def sliceWords : List Write := [⟨2, 24, 8, .var 64⟩, ⟨2, 32, 8, .var 63⟩]

/-- The segment's words the observe reads: the own ranges, the page table, the next segment's
first frame. -/
def segWords : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩, ⟨1, 240, 4, .var 58⟩, ⟨1, 244, 4, .var 59⟩]

/-- Where the handler writes before 4242: a callee's return slot, `ptr` at `48`, the error at
`192`, the fault at `528`, the segment. -/
def dirtyRs : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 56, 60), (0, 200, 304), (0, 536, 640), (1, 0, 272)]

/-- A born region's dirty range: all of it. -/
def bornDirty (r : List (Nat × Nat)) (j : Nat) : Nat × Nat × Nat := (j, 0, ((r[j]?).map (·.2)).getD 0)

/-- A cut at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0) : Cut2 where
  i := i
  rs := r
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  dirty := dirtyRs ++ born.map (bornDirty r)
  born := born
  ro := ro
  ret := ret

/-- The words of the observe's cuts up to the slot's cell: the frame's, `ptr`, the segment's. -/
def words : List Write := frameWords ++ ptrW :: segWords

/-- The words of the cuts after a call on the segment: the frame's, `ptr`. -/
def wordsF : List Write := frameWords ++ [ptrW]

/-- The word read, in RBX, R14, R13. -/
def wordR : List (Reg64 × Sym) := [(.rbx, .var 24), (.r14, .var 25), (.r13, .var 26)]

/-- `.LBB520_52`, the handler's entry (`ObsKit.EntryShape`): RDI the hint, R10 the segment;
`ExecError::new` of `OutOfMemory` returns at 398. -/
def entry : Cut2 where
  i := 384
  rs := ObsKit.rsH 16
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0), (.r10, .ptr 1 0), (.r15, .var 15)]
  words := ObsKit.frameWords ++ ObsKit.segWords ++ ObsKit.hintWords (fs 0 0)
  dirty := dirtyRs
  ro := [2]
  ret := 398

/-- `ExecError::new`'s result at `192(%rsp)` (`ErrStep.errRes`): its word (ghost 40), the next
(ghost 42). -/
def errAt : List Write := [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 8, .var 42⟩]

/-- After `ExecError::new` of `OutOfMemory`. -/
def afterErr1 : Cut2 := mkCut 398 rs [(.rsp, .ptr 0 8)] (frameWords ++ errAt)

/-- `.LBB520_56`: R12 the cell `t`, R10 the segment. -/
def own1 : Cut2 := mkCut 403 rs [(.rsp, .ptr 0 8), (.r10, .ptr 1 0), (.r12, .var 33)] words
  (ret := 1388)

/-- The page table's slot's address, `pgt + 8 (t >> 16)` (`PutKit.pg_leaf`'s). -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 414, the first range's own cell: its page's slot (region 2, ghost 21); RAX the
page's index, RDX the page table, ECX `t`. -/
def pgO : Cut2 :=
  mkCut 414 (rs ++ [(21, 8)])
    [(.rsp, .ptr 0 8), (.r10, .ptr 1 0), (.r12, .var 33), (.rax, .var 37), (.rdx, .var 45),
      (.rcx, .un .trunc .W32 (.var 33))] words [(slotSym, 2, 0)] (ro := [2])

/-- The cell's offset in its page, `32 (t % 2^16)`, as the code forms it from ECX. -/
def offS : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 (.un .trunc .W32 (.var 33))) (.lit 5)

/-- The first range's own cell's address, the page's pointer (ghost 48) and its offset. -/
def cellOSym : Sym := .bin .add .W64 (.var 48) offS

/-- Directive 417, the first range's own cell (region 2, ghost 22, born): RAX the page's pointer,
RCX the cell's offset in its page (`offS`). -/
def cellO : Cut2 :=
  mkCut 417 (rs ++ [(22, 32)])
    [(.rsp, .ptr 0 8), (.r10, .ptr 1 0), (.r12, .var 33), (.rax, .var 48), (.rcx, offS)]
    words [(cellOSym, 2, 0)] (born := [2])

/-- Directive 1664, the second range's own cell: its page's slot (region 2, ghost 21); RAX the
cell's offset in its page, RCX the page's index, RDX the page table, BPL the not-own flag. -/
def pg2 : Cut2 :=
  mkCut 1664 (rs ++ [(21, 8)])
    [(.rsp, .ptr 0 8), (.r10, .ptr 1 0), (.r12, .var 33), (.rbp, .var 34), (.rax, .var 36),
      (.rcx, .var 37), (.rdx, .var 45)] words [(slotSym, 2, 0)] (ro := [2])

/-- Directive 1388, back from `Segment::over`: RAX its cell (region 2, ghost 22, born). -/
def overR : Cut2 :=
  mkCut 1388 (rs ++ [(22, 32)]) [(.rsp, .ptr 0 8), (.r12, .var 33), (.rbp, .var 34), (.rax, .ptr 2 0)]
    wordsF (born := [2])

/-- `.LBB520_284`, the slot's cell (region 2, ghost 22, at RAX, born); BPL the not-own flag. -/
def cell : Cut2 :=
  mkCut 1665 (rs ++ [(22, 32)]) [(.rsp, .ptr 0 8), (.r12, .var 33), (.rbp, .var 34), (.rax, .ptr 2 0)]
    wordsF (born := [2])

/-- `.LBB520_391`, the event `Unwritten(t)`; `grow_one<Event>` returns to 2269. -/
def ev : Cut2 := mkCut 2261 rs ([(.rsp, .ptr 0 8), (.r12, .var 33)] ++ wordR) wordsF (ret := 2269)

/-- `.LBB520_393`, the events' `Vec` with room: RBP the length (ghost 38). -/
def evR : Cut2 :=
  mkCut 2269 rs ([(.rsp, .ptr 0 8), (.r12, .var 33), (.rbp, .var 38)] ++ wordR) wordsF

/-- The new event's address, the events' pointer (ghost 39) and `32 len`
(`PutKit.evSlot_leaf`'s). -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 2274, the new event's 32 bytes (region 2, ghost 23, born, not yet written): RAX the events' pointer,
RCX `32 len`, RDX the segment. -/
def evS : Cut2 :=
  { mkCut 2274 (rs ++ [(23, 32)])
      ([(.rsp, .ptr 0 8), (.r12, .var 33), (.rbp, .var 38), (.rax, .var 39),
        (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)] ++ wordR) wordsF
      [(evSym, 2, 0)] (born := [2]) with dirty := dirtyRs }

/-- `.LBB520_394`, the observe done: the word in RBX, R14, R13. -/
def obs : Cut2 := mkCut 2278 rs ([(.rsp, .ptr 0 8), (.r12, .var 33)] ++ wordR) wordsF

/-- Directive 2282, `g_log_below`'s copy (`GLog.allocArm`): RBX the key. -/
def glog : Cut2 := mkCut 2282 rs ([(.rsp, .ptr 0 8)] ++ wordR) wordsF

/-- `.LBB520_1573`, `NotInK`: the word in RBX, R14, R13; `ExecError::new` returns at 9794. -/
def inK : Cut2 := mkCut 9780 rs ([(.rsp, .ptr 0 8)] ++ wordR) frameWords (ret := 9794)

/-- After `ExecError::new` of `NotInK`. -/
def afterErr2 : Cut2 := mkCut 9794 rs [(.rsp, .ptr 0 8)] (frameWords ++ errAt)

/-- `.LBB520_1561`, the copy's miss: RBX the key; `ExecError::new` returns at 9693. -/
def miss : Cut2 := mkCut 9681 rs [(.rsp, .ptr 0 8), (.rbx, .var 24)] frameWords (ret := 9693)

/-- After `ExecError::new` of `NotAGPower` at the miss. -/
def afterErr3 : Cut2 := mkCut 9693 rs [(.rsp, .ptr 0 8)] (frameWords ++ errAt)

/-- The hint at `32(%rsp)` (region 2, ghost 50). -/
def hintW : Write := ⟨0, 40, 8, .ptr 2 0⟩

/-- `.LBB520_414`, the copy's join: EBP the logarithm (ghost 62), the hint's slice (region 2). -/
def join : Cut2 :=
  mkCut 2388 (rs ++ [(50, 40)]) [(.rsp, .ptr 0 8), (.rbx, .var 24), (.rbp, .var 62)]
    (wordsF ++ hintW :: sliceWords) (ro := [2])

/-- `.LBB520_1581`, `NotAGPower` past the sizes: RBX the key; `ExecError::new` returns at
9874. -/
def oob : Cut2 := mkCut 9862 rs [(.rsp, .ptr 0 8), (.rbx, .var 24)] frameWords (ret := 9874)

/-- After it, the exit cut: the error at `192(%rsp)`. -/
def exitOob : Cut2 := mkCut 9874 rs [(.rsp, .ptr 0 8)] (frameWords ++ errAt)

/-- The size's place, the slice's pointer and `4 e`. -/
def pickSym : Sym := mkAdd64 (mkAdd64 (.var 64) (mkBin .mul .W64 (.var 66) (.lit 4))) (.lit 0)

/-- Directive 2394, `sizes[e]` (region 2, ghost 65, 4 bytes): RCX the slice's pointer, RAX `e`
(ghost 66). -/
def pick : Cut2 :=
  mkCut 2394 (rs ++ [(65, 4)]) [(.rsp, .ptr 0 8), (.rcx, .var 64), (.rax, .var 66)] wordsF
    [(pickSym, 2, 0)] (ro := [2])

/-- The error exits: `.LBB520_1555` (9660, the error's first 12 bytes in RAX and R12D),
`.LBB520_1611` (10190), `.LBB520_1586` (9580). -/
def exit9660 : Cut2 :=
  mkCut 9660 rs [(.rsp, .ptr 0 8), (.rax, .var 40), (.r12, .un (.bytes 0 4) .W64 (.var 42))]
    (frameWords ++ errAt)
def exit10190 : Cut2 := mkCut 10190 rs [(.rsp, .ptr 0 8)] (frameWords ++ errAt)
def exit9580 : Cut2 := mkCut 9580 rs [(.rsp, .ptr 0 8)] (frameWords ++ errAt)

/-- The allocation path's entry (4242): R12D the size, from the leaf. -/
def exitPath : Cut2 := mkCut 4242 rs [(.rsp, .ptr 0 8)] wordsF

/-- The bounds panic. -/
def panicI : Nat := 9665

/-- The jumps of the handler's paths (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(390, 403), (401, 9660), (405, 1376), (407, 1376), (411, 9665), (421, 1682), (422, 2278),
    (1383, 1655), (1388, 1665), (1659, 9665), (1671, 2258), (1673, 2278), (1675, 1682),
    (1678, 2261), (1681, 2261), (1685, 2278), (2260, 2278), (2265, 2269), (2281, 9780),
    (2381, 2388), (2382, 9681), (2387, 9681), (2392, 9862), (2395, 4242), (9693, 9580),
    (9794, 10190)]

end

end ProverX64V3Clmul.Execute.SegWalk.AllocArm
