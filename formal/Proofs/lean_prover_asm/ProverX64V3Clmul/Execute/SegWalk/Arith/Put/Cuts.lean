module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `put`: the cuts

`put_counted`'s `Machine::put(c, v)` (`segments.rs:651`), inlined, from `.LBB520_1489`
(directive 9167) to `row`'s entry `.LBB520_1506` (9257): `ensure(c)` (`used` at `248` of the
segment), the slot (an own cell in its page, any other `Segment::over`'s), then `store`: a
written cell of another word gives up (`abandoned`, `264`), a written cell of the same word is
left, any other takes the word, written, with the event `Put` if not own (`grow_one<Event>` when
the events' `Vec` is full), then `spread` if it was linked. Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `9167` (`entry`): the value in XMM1 (lanes 0, 1) and R14 (lane 2), RSI `c`; `ensure`, the own
  test, then the page table's bound (`.LBB520_898`, 9665, past it), the page's slot (`pgSlot`) or
  `over` (returning to `9209`);
- `9204` (`pgSlot`): the page table's slot `pages[c / 2^16]` (region 2) new;
- `9209` (`cell`): the slot's cell (region 2, at RAX) new, `over`'s or the page's; the store's
  tests; `grow_one<Event>` returns to `9241`;
- `9241` (`grow`): the events' `Vec` has room; `9246` (`evSlot`): the new event's 32 bytes
  (region 2) new;
- `9254` (`linked`): the old state's test, then `spread` (returning to `9553`) or `row`'s entry;
- `9257` (`exit`): `row`'s entry.

Region 0 is the frame below the loop's RSP `R` (ghost 17, from a callee's return slot), region 1
the segment (ghost 20). Ghosts: the value's lanes `30`, `31`, `32`; `c` (`33`); the not-own flag
(RBP, `34`); the page table's word and index (`35`, `36`); the old state (R12, `37`); the
events' length and pointer (`38`, `39`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The walk's frame below the loop's RSP: the return slot, 2744 bytes of locals, six pushes. -/
abbrev frameBytes : Nat := 2800

/-- The frame (ghost 17) and the segment (ghost 20). -/
def rs : List (Nat × Nat) := [(17, frameBytes + 8), (20, 272)]

/-- The frame's words every cut knows: the segment (`0(%rsp)`), `c` (`48`, `96`). -/
def frameWords : List Write := [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 56, 8, .var 33⟩, ⟨0, 104, 8, .var 33⟩]

/-- The value's copies the entry stores: lanes 0, 1 at `32(%rsp)` and `2048`, lane 2 at `2064`. -/
def valWords : List Write :=
  [⟨0, 40, 8, .var 30⟩, ⟨0, 48, 8, .var 31⟩, ⟨0, 2056, 8, .var 30⟩, ⟨0, 2064, 8, .var 31⟩,
    ⟨0, 2072, 8, .var 32⟩]

/-- The segment's words `put` reads before its slot: the own ranges (`224` to `236`, ghosts `40`
to `43`), the page table's slice (`72`, `80`: ghosts `45`, `46`). -/
def segWords : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩]

/-- `c + 1`, RBX (`ensure`'s bound). -/
def ac1 : Sym := .bin .add .W64 (.var 33) (.lit 1)

/-- Where the piece writes: a callee's return slot, the value's copies, the segment. -/
def dirtyRs : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 40, 56), (0, 2056, 2080), (1, 0, 272)]

/-- The frame's 16-aligned words the code reads and writes with `vmovdqa`: `32(%rsp)`, `2048`. -/
def frameAligned : List (Sym × Nat) := [alignFactAt 0 40 16, alignFactAt 0 2056 16]

/-- A cut of the piece at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := dirtyRs) : Cut2 where
  i := i
  rs := r
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  bounds := frameAligned
  dirty := dirty
  born := born
  ro := ro
  ret := ret

/-- `.LBB520_1489`, `put`'s entry: RSI `c`, the value in XMM1 and R14, `used` (ghost 44). -/
def entry : Cut2 :=
  { mkCut 9167 rs [(.rsp, .ptr 0 8), (.rsi, .var 33), (.r14, .var 32)]
      (frameWords ++ ⟨1, 248, 8, .var 44⟩ :: segWords) with
    vregs := [(.mm1, [.var 30, .var 31])] }

/-- `ensure(c)`'s `used`, ghost 47. -/
def usedW : Write := ⟨1, 248, 8, .var 47⟩

/-- Directive 9178, after `ensure`: RDI the segment, RSI `c`, RBX `c + 1`, R14 the value's lane 2;
the value's copies in the frame; `over` returns to 9209. -/
def ens : Cut2 :=
  mkCut 9178 rs [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rsi, .var 33), (.rbx, ac1), (.r14, .var 32)]
    (frameWords ++ valWords ++ usedW :: segWords) (ret := 9209)

/-- The registers after the own test: RBX `c + 1`, RBP the not-own flag (ghost 34), R14 the
value's lane 2. -/
def keptRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, ac1), (.rbp, .var 34), (.r14, .var 32)]

/-- The page table's slot's address, `pages + 8 (c >> 16)`. -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- `.LBB520_1493`'s load, the page's slot (region 2, ghost 21) new: RDX the page table, RCX the
page's index (ghost 37), RAX the cell's offset in its page (ghost 36). -/
def pgSlot : Cut2 :=
  mkCut 9204 (rs ++ [(21, 8)])
    (keptRegs ++ [(.rax, .var 36), (.rdx, .var 45), (.rcx, .var 37)])
    (frameWords ++ valWords ++ usedW :: segWords) [(slotSym, 2, 0)] (ro := [2])

/-- The cell's bytes, dirty: `over` may have entered it. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- `.LBB520_1496`, the slot's cell (region 2, ghost 22, at RAX) new, born, dirty. -/
def cell : Cut2 :=
  mkCut 9209 (rs ++ [(22, 32)]) (keptRegs ++ [(.rax, .ptr 2 0)])
    (frameWords ++ valWords) (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- Directive 9232, the cell stored: R12 its old state (ghost 48); `grow_one` returns to 9241. -/
def stored : Cut2 :=
  mkCut 9232 rs (keptRegs ++ [(.r12, .var 48)]) (frameWords ++ valWords) (ret := 9241)

/-- `.LBB520_1504`, the events' `Vec` with room: R13 the length (ghost 38). -/
def grow : Cut2 :=
  mkCut 9241 rs (keptRegs ++ [(.r12, .var 48), (.r13, .var 38)]) (frameWords ++ valWords)

/-- The new event's address, the events' pointer (ghost 39) and `32 len`. -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- The new event's 32 bytes (region 2, ghost 23) new, born: RAX the events' pointer, RCX
`32 len`. -/
def evSlot : Cut2 :=
  mkCut 9246 (rs ++ [(23, 32)])
    (keptRegs ++ [(.r12, .var 48), (.r13, .var 38), (.rax, .var 39),
      (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)])
    (frameWords ++ valWords) [(evSym, 2, 0)] (born := [2])

/-- `.LBB520_1505`, the old state's test; `spread` returns to 9553. -/
def linked : Cut2 :=
  mkCut 9254 rs [(.rsp, .ptr 0 8), (.rbx, ac1), (.r12, .var 48)] (frameWords ++ valWords)
    (ret := 9553)

/-- After `spread`. -/
def afterSpread : Cut2 := mkCut 9553 rs [(.rsp, .ptr 0 8), (.rbx, ac1)] frameWords

/-- `.LBB520_1506`, `row`'s entry. -/
def exit : Cut2 := mkCut 9257 rs [(.rsp, .ptr 0 8), (.rbx, ac1)] frameWords

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(9179, 9185), (9181, 9185), (9183, 9195), (9194, 9206), (9200, 9665), (9205, 9209),
    (9212, 9227), (9216, 9223), (9220, 9223), (9222, 9257), (9226, 9257), (9233, 9254),
    (9237, 9241), (9256, 9547), (9553, 9257)]

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Put
