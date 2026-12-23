module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `Set` handler (x86-64), `put`: the cuts

`put_counted`'s `Machine::put(c, k)` (`segments.rs:651`), inlined, from `.LBB520_842` (directive
4669) to `row`'s entry `.LBB520_972` (5390): the value's lanes to `192(%rsp)` (`spread`'s
argument), `c` to `48(%rsp)` and `c + 1` to `96(%rsp)`, `ensure(c)` (`used` at `248` of the
segment), the slot (an own cell in its page, any other `Segment::over`'s), then `store`: a
written cell of another word gives up (`abandoned`, `264`), a written cell of the same word is
left, any other takes the word, written, with the event `Put` if not own (`grow_one<Event>` when
the events' `Vec` is full), then `spread` (9559) if it was linked. It is `Arith/Put/`'s piece with
other homes: the value in R13, R12, R14, the segment in R10 until the slot, the not-own flag and
then the events' length in RBP, the old state in RBX. Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `4669` (`entry`): R10 the segment, `c` at `64(%rsp)`; the stores, `ensure`;
- `4682` (`ens`): the own test, then the page table's bound (`.LBB520_898`, 9665, past it), the
  page's slot (`pgSlot`) or `over` (returning to `5346`);
- `5102` (`pgSlot`): the page table's slot `pages[c / 2^16]` (region 2) new;
- `5346` (`cell`, `.LBB520_962`): the slot's cell (region 2, at RAX) new; the store's tests;
- `5365` (`stored`): the not-own flag's test; `grow_one<Event>` returns to `5374`;
- `5374` (`grow`, `.LBB520_970`): the events' `Vec` has room; `5379` (`evSlot`): the new event's
  32 bytes (region 2) new;
- `5387` (`linked`, `.LBB520_971`): the old state's test, then `spread` (returning to `9560`) or
  `row`'s entry;
- `5390` (`exit`): `row`'s entry.

Region 0 is the frame below the loop's RSP `R` (ghost 17), region 1 the segment (ghost 20).
Ghosts: the value's lanes `30`, `31`, `32`; `c` (`33`); the not-own flag (RBP, `34`); the page's
offset and index (`36`, `37`); the old state (RBX, `48`); the events' length and pointer (`38`,
`39`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The walk's frame below the loop's RSP: the return slot, 2744 bytes of locals, six pushes. -/
abbrev frameBytes : Nat := 2800

/-- The frame (ghost 17) and the segment (ghost 20). -/
def rs : List (Nat × Nat) := [(17, frameBytes + 8), (20, 272)]

/-- The frame's words every cut knows: the segment (`0(%rsp)`), `c` (`64`). -/
def frameWords : List Write := [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 72, 8, .var 33⟩]

/-- `c` as the code copies it, `movl %esi, %ecx`. -/
def c32 : Sym := .un .trunc .W32 (.var 33)

/-- `c + 1`, `incq %rcx`. -/
def c1 : Sym := .bin .add .W64 c32 (.lit 1)

/-- The entry's stores: `c` at `48(%rsp)`, `c + 1` at `96(%rsp)`. -/
def cWords : List Write := [⟨0, 56, 8, c32⟩, ⟨0, 104, 8, c1⟩]

/-- The value's lanes the entry stores at `192(%rsp)`, `spread`'s argument. -/
def valWords : List Write := [⟨0, 200, 8, .var 30⟩, ⟨0, 208, 8, .var 31⟩, ⟨0, 216, 8, .var 32⟩]

/-- The segment's words `put` reads before its slot: the own ranges (`224` to `236`, ghosts `40`
to `43`), the page table's slice (`72`, `80`: ghosts `45`, `46`). -/
def segWords : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩]

/-- Where the piece writes: a callee's return slot, `48(%rsp)`, `96(%rsp)`, the value at
`192(%rsp)`, the segment. -/
def dirtyRs : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 56, 64), (0, 104, 112), (0, 200, 224), (1, 0, 272)]

/-- A cut of the piece at `i`. -/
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

/-- The value's registers: R13, R12, R14 its lanes. -/
def valRegs : List (Reg64 × Sym) := [(.r13, .var 30), (.r12, .var 31), (.r14, .var 32)]

/-- `.LBB520_842`, `put`'s entry: R10 the segment, the value, `used` (ghost 44). -/
def entry : Cut2 :=
  mkCut 4669 rs ((.rsp, .ptr 0 8) :: (.r10, .ptr 1 0) :: valRegs)
    (frameWords ++ ⟨1, 248, 8, .var 44⟩ :: segWords)

/-- `ensure(c)`'s `used`, ghost 47. -/
def usedW : Write := ⟨1, 248, 8, .var 47⟩

/-- The words after the entry's stores. -/
def storedWords : List Write := frameWords ++ cWords ++ valWords

/-- Directive 4682, after `ensure`: R10 the segment, RSI `c`; `over` returns to 5346. -/
def ens : Cut2 :=
  mkCut 4682 rs ((.rsp, .ptr 0 8) :: (.r10, .ptr 1 0) :: (.rsi, .var 33) :: valRegs)
    (storedWords ++ usedW :: segWords) (ret := 5346)

/-- The registers after the own test: RBP the not-own flag (ghost 34), the value. -/
def keptRegs : List (Reg64 × Sym) := (.rsp, .ptr 0 8) :: (.rbp, .var 34) :: valRegs

/-- The page table's slot's address, `pages + 8 (c >> 16)`. -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 5102's load, the page's slot (region 2, ghost 21) new: RDX the page table, RCX the
page's index (ghost 37), RAX the cell's offset in its page (ghost 36). -/
def pgSlot : Cut2 :=
  mkCut 5102 (rs ++ [(21, 8)])
    (keptRegs ++ [(.rax, .var 36), (.rdx, .var 45), (.rcx, .var 37)])
    (storedWords ++ usedW :: segWords) [(slotSym, 2, 0)] (ro := [2])

/-- The cell's bytes, dirty: `over` may have entered it. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- `.LBB520_962`, the slot's cell (region 2, ghost 22, at RAX) new, born, dirty. -/
def cell : Cut2 :=
  mkCut 5346 (rs ++ [(22, 32)]) (keptRegs ++ [(.rax, .ptr 2 0)]) storedWords (born := [2])
    (dirty := dirtyRs ++ cellDirty)

/-- Directive 5365, the cell stored: RBX its old state (ghost 48); `grow_one` returns to 5374. -/
def stored : Cut2 :=
  mkCut 5365 rs (keptRegs ++ [(.rbx, .var 48)]) storedWords (ret := 5374)

/-- `.LBB520_970`, the events' `Vec` with room: RBP the length (ghost 38). -/
def grow : Cut2 :=
  mkCut 5374 rs ((.rsp, .ptr 0 8) :: (.rbp, .var 38) :: valRegs ++ [(.rbx, .var 48)])
    storedWords

/-- The new event's address, the events' pointer (ghost 39) and `32 len`. -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 5379, the new event's 32 bytes (region 2, ghost 23) new, born: RAX the events'
pointer, RCX `32 len`, RDX the segment. -/
def evSlot : Cut2 :=
  mkCut 5379 (rs ++ [(23, 32)])
    ((.rsp, .ptr 0 8) :: (.rbp, .var 38) :: valRegs ++ [(.rbx, .var 48), (.rax, .var 39),
      (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)])
    storedWords [(evSym, 2, 0)] (born := [2])

/-- `.LBB520_971`, the old state's test; `spread` returns to 9560. -/
def linked : Cut2 :=
  mkCut 5387 rs [(.rsp, .ptr 0 8), (.rbx, .var 48)] storedWords (ret := 9560)

/-- After `spread`. -/
def afterSpread : Cut2 := mkCut 9560 rs [(.rsp, .ptr 0 8)] (frameWords ++ cWords)

/-- `.LBB520_972`, `row`'s entry. -/
def exit : Cut2 := mkCut 5390 rs [(.rsp, .ptr 0 8)] (frameWords ++ cWords)

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(4683, 5083), (4685, 5083), (4687, 5093), (5092, 5342), (5098, 9665), (5103, 5346),
    (5349, 5360), (5351, 5356), (5353, 5356), (5355, 5390), (5359, 5390), (5366, 5387),
    (5370, 5374), (5389, 9554), (9560, 5390)]

end

end ProverX64V3Clmul.Execute.SegWalk.Set.Put
