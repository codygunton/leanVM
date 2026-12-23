module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(c)`'s cuts

The inlined `observe(ac)` from `back`'s test of the tag (4576, after `back`'s entry stored `aa`,
`ab`, `ac` at `32`, `24`, `96(%rsp)`) to `reads`' entry (8895, `c` not written) or `written(a)`'s
entries (6275, 6287). Directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code`:

| cut | directive | what |
|---|---|---|
| `C0` | 4576 | the first own range's test (EAX, ECX its bounds) |
| `P1` | 4590 | `c` in it, the page in range: the page table's slot (region 2) |
| `K1` | 4593 | the cell (region 2), its state |
| `P2` | 5243 | `c` in the second own range (`.LBB520_942`), the page in range: the slot (region 2) |
| `K2` | 5246 | the cell (region 2), BL `c` not own |
| `KO` | 4932 | after `over(ac)`: RAX its cell (region 2), BL |
| `G0` | 5260 | `.LBB520_947`, the event's push, the events' room there (after `grow_one`, or not full) |
| `G` | 5265 | the push's stores: the event's slot (region 2) |
| `XR`, `X1`, `X2` | 8895, 6275, 6287 | the exits |

`c` written goes on to `a`'s first own range's tests (4598, `.LBB520_1019`), every bound check
fails to `.LBB520_898` (9665, `Arith/Stop.lean`).

Region 0 is the frame from `R - 8` (ghost 17), region 1 the segment (20). The ghosts: `aa`, `ab`,
`ac` (56, 57, 58: the frame's `32`, `24`, and `48`, `96`); the first own range's bounds (40, 41,
EAX and ECX from 4576 on); the page table (70), its slot (60), the page's pointer (71), the cell
(63), BL (65), the events' length (66), pointer (69), the event's slot (61).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17, `R - 8`, 2808 bytes), the segment (20). -/
def rsFS : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- A cell's stated bytes: the word, the count, the state (`CellAt`). -/
def cellN : Nat := 29

/-- Where the piece writes: a callee's return slot, the segment. -/
def dirtyFS : List (Nat × Nat × Nat) := [(0, 0, 8), (1, 0, 272)]

/-- The frame's words: the segment (`0`), `aa` (`32`), `ab` (`24`), `ac` (`48`, `96`). -/
def eW : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 40, 8, .var 56⟩, ⟨0, 32, 8, .var 57⟩, ⟨0, 56, 8, .var 58⟩,
    ⟨0, 104, 8, .var 58⟩]

/-- A born region's dirty range: all of it. -/
def bornDirty (rs : List (Nat × Nat)) (r : Nat) : Nat × Nat × Nat :=
  (r, 0, ((rs[r]?).map (·.2)).getD 0)

/-- A cut of the piece at `i`, over the frame and the segment, then `more`: RSP the frame's `8`. -/
def mk (i : Nat) (more : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write := eW)
    (al : List (Sym × Nat × Int) := []) (ro born : List Nat := []) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rsFS ++ more
  regs := (.rsp, .ptr 0 8) :: regs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  ro := ro
  born := born
  dirty := dirtyFS ++ born.map (bornDirty (rsFS ++ more))
  ret := ret

/-- The cell's low `u32`, the ghost `x` (`movl %esi, %edx`). -/
def lo32 (x : Nat) : Sym := .un .trunc .W32 (.var x)

/-- A cell's page, `c / 2^16`. -/
def hiS (x : Nat) : Sym := .bin .shr .W32 (lo32 x) (.lit 16)

/-- The page table's slot of that page, the page table's pointer `pt`, as the code forms its
address. -/
def slotS (pt : Sym) (x : Nat) : Sym := mkAdd64 (mkAdd64 pt (mkBin .mul .W64 (hiS x) (.lit 8))) (.lit 0)

/-- The cell's offset in its page, `32 (c % 2^16)`, the cell the frame's word `v`. -/
def offS (v : Nat) : Sym :=
  .bin .shl .W32 (.un (.zext .W16) .W32 (.un (.bytes 0 2) .W64 (.var v))) (.lit 5)

/-- The cell (region 2), the page's pointer the ghost `p`. -/
def cellAl (p v : Nat) : List (Sym × Nat × Int) :=
  [(mkAdd64 (.var p) (offS v), 2, 0), (mkAdd64 (.var p) (mkBin .mul .W64 (offS v) (.lit 1)), 2, 0)]

/-- `32 len`, the length the ghost `v` (`shlq $5`). -/
def shl5 (v : Nat) : Sym := .bin .shl .W64 (.var v) (.lit 5)

/-- The event's slot, the events' pointer the ghost `p`, the length the ghost `v`. -/
def evA (p v : Nat) : Sym := .bin .add .W64 (.var p) (shl5 v)

/-- The regions of a cut at an own cell's slot: the slot (ghost 60). -/
def slotR : List (Nat × Nat) := [(60, 8)]

/-- The regions of a cut at a cell (ghost 63). -/
def cellR : List (Nat × Nat) := [(63, cellN)]

/-- The registers every cut keeps: R12D `aa`, EBP `ab`. -/
def keepR : List (Reg64 × Sym) := [(.r12, .var 12), (.rbp, .var 7)]

/-- The first own range's bounds, EAX and ECX, which `c` written compares `aa` with. -/
def ownR : List (Reg64 × Sym) := [(.rax, .var 40), (.rcx, .var 41)]

/-- 4576, the test of `c`'s first own range: R10 the segment. -/
def C0 : Cut2 := mk 4576 [] ((.r10, .ptr 1 0) :: keepR) (ret := 4932)

/-- `c` in the first own range, its page in range (4590): RDX the page, RSI the page table
(ghost 70), the slot (region 2). -/
def P1 : Cut2 :=
  mk 4590 slotR ((.r10, .ptr 1 0) :: (.rdx, hiS 58) :: (.rsi, .var 70) :: ownR ++ keepR) eW
    [(slotS (.var 70) 58, 2, 0)] [2]

/-- The first own range's cell (4593): RDX the page's pointer (ghost 71), RSI the offset, the
cell (region 2). -/
def K1 : Cut2 :=
  mk 4593 cellR ((.r10, .ptr 1 0) :: (.rdx, .var 71) :: (.rsi, offS 58) :: ownR ++ keepR) eW
    (cellAl 71 58) [] [2]

/-- In `.LBB520_942`, `c` in the second own range, its page in range (5243): RCX the page, RDX
the page table, BL `c` not own (ghost 65), the slot (region 2). -/
def P2 : Cut2 :=
  mk 5243 slotR ((.r10, .ptr 1 0) :: (.rcx, hiS 58) :: (.rdx, .var 70) :: (.rbx, .var 65) :: keepR)
    eW [(slotS (.var 70) 58, 2, 0)] [2]

/-- The second own range's cell (5246): RAX the cell (region 2), BL. -/
def K2 : Cut2 :=
  mk 5246 cellR ((.r10, .ptr 1 0) :: (.rax, .ptr 2 0) :: (.rbx, .var 65) :: keepR) eW [] [] [2] 5260

/-- After `over(ac)` (4932): RAX its cell (region 2), BL. -/
def KO : Cut2 := mk 4932 cellR ((.rax, .ptr 2 0) :: (.rbx, .var 65) :: keepR) eW [] [] [2] 5260

/-- `.LBB520_947`, the event `Unwritten(ac)`'s push, the room there: RBX the length. -/
def G0 : Cut2 := mk 5260 [] ((.rbx, .var 66) :: keepR)

/-- The event's store (5265): RAX the events' pointer, RCX `32 len`, the event's slot
(region 2). -/
def G : Cut2 :=
  mk 5265 [(61, 8)] ((.r10, .ptr 1 0) :: (.rax, .var 69) :: (.rcx, shl5 66) :: (.rbx, .var 66) ::
    keepR) eW [(evA 69 66, 2, 0)] [] [2]

/-! ## The exits -/

/-- `.LBB520_1451`, `reads`' entry. -/
def XR : Cut2 := mk 8895 [] ((.r10, .ptr 1 0) :: keepR)

/-- 6275, `written(a)`'s entry, `a` in the first own range. -/
def X1 : Cut2 := mk 6275 [] ((.r10, .ptr 1 0) :: keepR)

/-- 6287 (`.LBB520_827`), `written(a)`'s entry, `a` outside it. -/
def X2 : Cut2 := mk 6287 [] ((.r10, .ptr 1 0) :: keepR)

/-- The bounds panic. -/
def panicI : Nat := 9665

/-- The jumps of the piece's paths (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(4584, 4921), (4588, 9665), (4595, 4947), (4597, 8895), (4599, 6272), (4600, 6287),
    (4928, 5237), (4934, 5249), (4937, 6266), (4940, 4947), (4943, 5253), (4946, 5253),
    (4949, 8895), (5241, 9665), (5248, 4935), (5252, 8895), (5256, 5260), (5270, 8895),
    (6271, 6287), (6274, 6287)]

/-! ## The ghosts the edges give -/

/-- A bit as a byte: `1` if `b`, else `0` (`setcc`). -/
def bitS (b : SBool) : Sym := .ite b (.lit 1) (.lit 0)

/-- BL after `.LBB520_879`'s tests (`seta`, `setae`, `orb`), the cell the ghost `x`, AL before
them `ra`: whether the cell is outside the second own range (`232`, `236` of the segment). -/
def blS (x : Nat) (ra : Sym) : Sym :=
  let b1 : Sym := .bin .merge .W8 (.reg .rbx) (bitS (.not (.cmp .ult .W32 (.var x) (.load 1 236 4))))
  .bin .merge .W8 b1 (.bin .or .W8 b1 (.bin .merge .W8 ra
    (bitS (.and (.not (.cmp .ult .W32 (.load 1 232 4) (.var x)))
      (.not (.cmp .eq .W32 (.load 1 232 4) (.var x)))))))

/-- An own cell's address: the page's pointer in the slot (region 2) plus the offset. -/
def cellA (v : Nat) : Sym := .bin .add .W64 (.load 2 0 8) (offS v)

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC
