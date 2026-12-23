module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(a)`, `written(b)`'s cuts

The inlined `observe(aa)` (from 6275 or 6287) and `observe(ab)` (from 7620), directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

| `a` | `b` | cut | what |
|---|---|---|---|
| 6275 | | `E1` | `a` in the first own range: its page's bound |
| 6287 | | `E2` | `a` outside it: the second own range's test (BL), then `over` or the page's bound |
| 6280 | 7631 | `PA1`, `PB1` | first own range, the page in range: the page table's slot (region 2) |
| 6283 | 7634 | `CA1`, `CB1` | first own range: the cell (region 2), its state |
| 6971 | 7664 | `PA2`, `PB2` | second own range, the page in range: the slot (region 2) |
| 6299 | 7657 | `OA`, `OB` | after `over`: RAX its cell (region 2) |
| 6974 | 7667 | `CA`, `CB` | second own range or `over`: RAX the cell (region 2), BL whether not own |
| 7211 | 7695 | `GA0`, `GB0` | an event's push, the events' room there (after `grow_one`, or not full) |
| 7216 | 7700 | `GA`, `GB` | the push's stores: the event's slot (region 2) |
| 7620 | | `J` | `a` observed, its state's code in AL; `b`'s first own range's test |
| | 7713, 8895 | `XK`, `XR` | `get(k)`'s entry, `reads`' |

`b`'s paths end at `get(k)`'s entry (7713) or `reads`' (8895). Every bound check fails to
`.LBB520_898` (9665, `Arith/Stop.lean`).

Region 0 is the frame from `R - 8` (ghost 17), region 1 the segment (20). The ghosts: `aa`, `ab`
(56, 57, the frame's `32`, `24`); the page table's slot (60), the cell (63), the event's slot (61);
`a`'s state code (64, RAX at `J`); BL (65); the events' length (66); `a`'s state (68, R14 at `GA`);
the events' pointer (69); the page table (70); the page's pointer (71). An alias names only ghosts,
so that it holds by the ghosts' values alone.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17, `R - 8`, 2808 bytes), the segment (20). -/
def rsFS : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- A cell's stated bytes: the word, the count, the state (`CellAt`). -/
def cellN : Nat := 29

/-- Where the piece writes: a callee's return slot, `64(%rsp)`'s 4 bytes, the segment. -/
def dirtyFS : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 72, 76), (1, 0, 272)]

/-- The frame's words: the segment (`0`), `aa` (`32`), `ab` (`24`). -/
def eW : List Write := [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 40, 8, .var 56⟩, ⟨0, 32, 8, .var 57⟩]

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

/-- The cell's low `u32` in the register `x` (`movl %r12d, %eax`). -/
def lo32 (x : Nat) : Sym := .un .trunc .W32 (.var x)

/-- A cell's page, `c / 2^16`, the cell the low `u32` of the ghost `x`. -/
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

/-! ## `observe(aa)` -/

/-- The registers every cut keeps: R12D `aa`, EBP `ab`. -/
def keepR : List (Reg64 × Sym) := [(.r12, .var 12), (.rbp, .var 7)]

/-- 6275 (in `.LBB520_1020`, after its tests): `aa` in the first own range. -/
def E1 : Cut2 := mk 6275 [] ((.r10, .ptr 1 0) :: keepR)

/-- 6287 (`.LBB520_827`): `aa` outside the first own range. -/
def E2 : Cut2 := mk 6287 [] ((.r10, .ptr 1 0) :: keepR) (ret := 6299)

/-- `a`'s first own range, its page in range (6280): RAX the page, RCX the page table (ghost 70),
the slot (region 2). -/
def PA1 : Cut2 :=
  mk 6280 slotR ((.r10, .ptr 1 0) :: (.rax, hiS 12) :: (.rcx, .var 70) :: keepR) eW
    [(slotS (.var 70) 12, 2, 0)] [2]

/-- `a`'s first own range: RAX the page's pointer (ghost 71), RCX the offset, the cell
(region 2). -/
def CA1 : Cut2 :=
  mk 6283 cellR ((.r10, .ptr 1 0) :: (.rax, .var 71) :: (.rcx, offS 56) :: keepR) eW
    (cellAl 71 56) [] [2]

/-- In `.LBB520_1133`, `a` in the second own range, its page in range (6971): RCX the page, RDX
the page table, BL `a` not own (ghost 65), the slot (region 2). -/
def PA2 : Cut2 :=
  mk 6971 slotR ((.r10, .ptr 1 0) :: (.rcx, hiS 12) :: (.rdx, .var 70) :: (.rbx, .var 65) :: keepR)
    eW [(slotS (.var 70) 12, 2, 0)] [2]

/-- After `over(aa)`: RAX its cell (region 2). -/
def OA : Cut2 := mk 6299 cellR ((.rax, .ptr 2 0) :: (.rbx, .var 65) :: keepR) eW [] [] [2]

/-- `.LBB520_1135`: RAX the cell (region 2), BL whether `a` is not own. -/
def CA : Cut2 := mk 6974 cellR ((.rax, .ptr 2 0) :: (.rbx, .var 65) :: keepR) eW [] [] [2] 7211

/-- `.LBB520_1186`, the event `Unwritten(aa)`'s push, the room there: RBX the length, R14D `a`'s
state. -/
def GA0 : Cut2 := mk 7211 [] ((.rbx, .var 66) :: (.r14, .var 68) :: keepR)

/-- The event's store (7216): RAX the events' pointer, RCX `32 len`, the event's slot (region 2). -/
def GA : Cut2 :=
  mk 7216 [(61, 8)] ((.r10, .ptr 1 0) :: (.rax, .var 69) :: (.rcx, shl5 66) :: (.rbx, .var 66) :: (.r14, .var 68) ::
    keepR) eW [(evA 69 66, 2, 0)] [] [2]

/-- `.LBB520_1244`, `a` observed: RAX its state's code (ghost 64), in AL. -/
def J : Cut2 := mk 7620 [] ((.r10, .ptr 1 0) :: (.rax, .var 64) :: keepR) (ret := 7657)

/-! ## `observe(ab)` -/

/-- The frame's words after `J`'s store: `a`'s code at `64(%rsp)`. -/
def eWJ : List Write := eW ++ [⟨0, 72, 4, .un .trunc .W32 (.var 64)⟩]

def PB1 : Cut2 :=
  mk 7631 slotR ((.r10, .ptr 1 0) :: (.rax, hiS 7) :: (.rcx, .var 70) :: keepR) eWJ
    [(slotS (.var 70) 7, 2, 0)] [2]

def CB1 : Cut2 :=
  mk 7634 cellR ((.r10, .ptr 1 0) :: (.rax, .var 71) :: (.rcx, offS 57) :: keepR) eWJ
    (cellAl 71 57) [] [2]

def PB2 : Cut2 :=
  mk 7664 slotR ((.r10, .ptr 1 0) :: (.rcx, hiS 7) :: (.rdx, .var 70) :: (.rbx, .var 65) :: keepR)
    eWJ [(slotS (.var 70) 7, 2, 0)] [2]

def OB : Cut2 := mk 7657 cellR ((.rax, .ptr 2 0) :: (.rbx, .var 65) :: keepR) eWJ [] [] [2]

def CB : Cut2 := mk 7667 cellR ((.rax, .ptr 2 0) :: (.rbx, .var 65) :: keepR) eWJ [] [] [2] 7695

def GB0 : Cut2 := mk 7695 [] ((.rbx, .var 66) :: keepR) eWJ

def GB : Cut2 :=
  mk 7700 [(61, 8)] ((.r10, .ptr 1 0) :: (.rax, .var 69) :: (.rcx, shl5 66) :: (.rbx, .var 66) :: keepR) eWJ
    [(evA 69 66, 2, 0)] [] [2]

/-! ## The exits -/

/-- `.LBB520_1265`, `get(k)`'s entry: EDX `a`'s code. -/
def XK : Cut2 := mk 7713 [] ((.r10, .ptr 1 0) :: (.rdx, .un .trunc .W32 (.var 64)) :: keepR) eWJ

/-- `.LBB520_1451`, `reads`' entry. -/
def XR : Cut2 := mk 8895 [] ((.r10, .ptr 1 0) :: (.rdx, .un .trunc .W32 (.var 64)) :: keepR) eWJ

/-- The bounds panic. -/
def panicI : Nat := 9665

/-- The jumps of the piece's paths (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(6271, 6287), (6274, 6287), (6278, 9665), (6285, 6988), (6286, 7620), (6294, 6965),
    (6299, 6974), (6969, 9665), (6977, 7200), (6981, 7620), (6983, 6988), (6985, 7204),
    (6987, 7204), (6991, 7620), (7203, 7618), (7207, 7211), (7221, 7620), (7623, 7645),
    (7625, 7645), (7629, 9665), (7637, 7681), (7643, 7713), (7644, 8895), (7652, 7658),
    (7657, 7667), (7662, 9665), (7671, 7684), (7673, 7709), (7676, 7681), (7678, 7688),
    (7680, 7688), (7683, 7705), (7687, 7705), (7691, 7695), (7707, 7713), (7708, 8895),
    (7712, 8895)]

/-! ## The ghosts the edges give -/

/-- A bit as a byte: `1` if `b`, else `0` (`setcc`). -/
def bitS (b : SBool) : Sym := .ite b (.lit 1) (.lit 0)

/-- BL after `.LBB520_827`'s tests (`seta`, `setae`, `orb`), the cell the ghost `x`, AL before
them `ra`: whether the cell is outside the second own range (`232`, `236` of the segment). -/
def blS (x : Nat) (ra : Sym) : Sym :=
  let b1 : Sym := .bin .merge .W8 (.reg .rbx) (bitS (.not (.cmp .ult .W32 (.var x) (.load 1 236 4))))
  .bin .merge .W8 b1 (.bin .or .W8 b1 (.bin .merge .W8 ra
    (bitS (.and (.not (.cmp .ult .W32 (.load 1 232 4) (.var x)))
      (.not (.cmp .eq .W32 (.load 1 232 4) (.var x)))))))

/-- AL after BL's tests: whether the cell is below the second own range. -/
def alS (x : Nat) (ra : Sym) : Sym :=
  .bin .merge .W8 ra (bitS (.and (.not (.cmp .ult .W32 (.load 1 232 4) (.var x)))
    (.not (.cmp .eq .W32 (.load 1 232 4) (.var x)))))

/-- The cell's state's byte, zero-extended, in the region `r` (`movzbl 28(...)`). -/
def stS (r : Nat) : Sym := .un (.zext .W8) .W32 (.load r 28 1)

/-- An own cell's address: the page's pointer in the slot (region 2) plus the offset. -/
def cellA (v : Nat) : Sym := .bin .add .W64 (.load 2 0 8) (offS v)

/-! ## What every cut keeps -/

/-- `160(%rsp)` is 16-aligned (`vmovdqa`), the frame's `168`. -/
def alignB : Sym × Nat := alignFactAt 0 168 16

/-- **A cut of the piece's**: over the frame and the segment, then `more`; R12, RBP, R15 the
entry's, RSP the frame's `8`; no bounds. -/
structure CutOk (B : Cut2) (more : List (Nat × Nat)) : Prop where
  rs : B.rs = rsFS ++ more
  r12 : B.S.reg .r12 = some (.var 12)
  rbp : B.S.reg .rbp = some (.var 7)
  r15 : B.S.reg .r15 = some (.var 15)
  rsp : B.S.reg .rsp = some (.ptr 0 8)
  bounds : ∀ q ∈ B.bounds, q = alignB

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
