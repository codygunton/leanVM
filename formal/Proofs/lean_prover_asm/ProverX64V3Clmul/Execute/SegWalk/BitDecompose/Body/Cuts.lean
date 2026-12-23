module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), the loop: the cuts

The loop `put(bb + j, word_bit(v, j))` for `j < nbits`, `Machine::put` inlined, from its head
`.LBB520_512` (directive 2953) back to it through `.LBB520_511` (2949), or to the hint loop's next
hint (250) after the last bit. Directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `2953` (`head`): `j` in R13, `nbits` at `32(%rsp)`, the bits' base at `1144(%rsp)`, the value's
  lanes at `48(%rsp)`, `56` and `24`; `j = 192` panics (`.LBB520_1687`, 10600);
- `2962` (`lane`): the bit's lane `j >> 6` in RDI (ghost 49, below `3`);
- `2977` (`ens`): `ensure(bb + j)` done (`used` at `248` of the segment); the cell `t = bb + j` in
  RBX, the bit in RBP and at `528(%rsp)` (the value's three lanes there, `536` and `544` zero);
- `3003` (`pgSlot`), `3010` (`cell`): the own cell's page slot, the slot's cell (`over` returns at
  `3010`);
- `3030` (`stored`): the cell stored, its old state in R12; `grow_one<Event>` returns at `3039`
  (`gret`), to `2934` (`grow`) where the events' `Vec` has room; `2939` (`evSlot`): the new event;
- `2946` (`linked`): the old state's test; `spread` returns at `3051` (`afterSpread`);
- `2949` (`exit`): `put` done.

Region 0 is the frame below the loop's RSP `R` (ghost 17, from a callee's return slot), region 1
the segment (ghost 20). The kit's ghosts (`PutKit`): the value's lanes `30`, `31`, `32`; `t` (`33`);
the not-own flag (R14, `34`); the cell's offset in its page, the page's index (`36`, `37`); the
events' length and pointer (`38`, `39`); the own ranges (`40` to `43`), `used` (`44`, `47` after
`ensure`), the page table and its length (`45`, `46`); the old state (`48`). The loop's: `j`
(`50`), `nbits` (`51`), `bb` (`52`), the value's lanes (`53`, `54`, `55`); the bit's lane (`49`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20). -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- The frame's words every cut knows: the segment (`0(%rsp)`), `nbits` (`32`), the bits' base
(`1144`), the value's lanes (`48`, `56`, `24`). -/
def frameWords : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 40, 8, .var 51⟩, ⟨0, 1152, 8, .var 52⟩, ⟨0, 56, 8, .var 53⟩,
    ⟨0, 64, 8, .var 54⟩, ⟨0, 32, 8, .var 55⟩]

/-- The segment's words `put` reads before its slot: the own ranges (`224` to `236`), the page
table's slice (`72`, `80`). -/
def segWords : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩]

/-- The value `put` writes, at `528(%rsp)`: the bit, then two zero lanes. -/
def valWords : List Write := [⟨0, 536, 8, .var 30⟩, ⟨0, 544, 8, .var 31⟩, ⟨0, 552, 8, .var 32⟩]

/-- Where the loop writes: a callee's return slot, the value's copy at `192(%rsp)`, the value at
`528(%rsp)`, the segment. -/
def dirtyRs : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 200, 224), (0, 536, 560), (1, 0, 272)]

/-- The frame's 16-aligned words the head reads and writes with `vmovdqa`: `48(%rsp)`, `192`. -/
def frameAligned : List (Sym × Nat) := [alignFactAt 0 56 16, alignFactAt 0 200 16]

/-- A cut of the loop at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := dirtyRs) (bounds : List (Sym × Nat) := frameAligned) :
    Cut2 where
  i := i
  rs := r
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  bounds := bounds
  dirty := dirty
  born := born
  ro := ro
  ret := ret

/-- `.LBB520_512`, the loop's head: R13 `j`. -/
def head : Cut2 :=
  mkCut 2953 rs [(.rsp, .ptr 0 8), (.r13, .var 50)] (frameWords ++ ⟨1, 248, 8, .var 44⟩ :: segWords)

/-- The value's copy at `192(%rsp)` the head makes, the bit's load's slots. -/
def copyWords : List Write := [⟨0, 200, 8, .var 53⟩, ⟨0, 208, 8, .var 54⟩, ⟨0, 216, 8, .var 55⟩]

/-- Directive 2962, the bit's load: RDI its lane (ghost 49), below `3`; the value's copy. -/
def lane : Cut2 :=
  mkCut 2962 rs [(.rsp, .ptr 0 8), (.r13, .var 50), (.rdi, .var 49)]
    (frameWords ++ copyWords ++ ⟨1, 248, 8, .var 44⟩ :: segWords)
    (bounds := (.var 49, 3) :: frameAligned)

/-- `ensure`'s `used`, ghost 47. -/
def usedW : Write := ⟨1, 248, 8, .var 47⟩

/-- Directive 2977, after `ensure(t)`: RBX `t`, EAX `t` as a `u32`, RBP the bit, RDI the
segment; the value at `528(%rsp)`. -/
def ens : Cut2 :=
  mkCut 2977 rs [(.rsp, .ptr 0 8), (.r13, .var 50), (.rbx, .var 33),
      (.rax, .un .trunc .W32 (.var 33)), (.rbp, .var 30), (.rdi, .ptr 1 0)]
    (frameWords ++ valWords ++ usedW :: segWords) (ret := 3010)

/-- The registers the store keeps: `j`, `t`, the bit, the not-own flag (R14, ghost 34). -/
def keptRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r13, .var 50), (.rbx, .var 33), (.rbp, .var 30), (.r14, .var 34)]

/-- The page table's slot's address, `pages + 8 (t >> 16)`. -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 3003, the page's slot (region 2, ghost 21) new: RDX the page table, RCX the page's
index (ghost 37), RAX the cell's offset in its page (ghost 36). -/
def pgSlot : Cut2 :=
  mkCut 3003 (rs ++ [(21, 8)])
    (keptRegs ++ [(.rax, .var 36), (.rdx, .var 45), (.rcx, .var 37)])
    (frameWords ++ valWords ++ usedW :: segWords) [(slotSym, 2, 0)] (ro := [2])

/-- The cell's bytes, dirty: `over` may have entered it. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- `.LBB520_520`, the slot's cell (region 2, ghost 22, at RAX) new, born, dirty. -/
def cell : Cut2 :=
  mkCut 3010 (rs ++ [(22, 32)]) (keptRegs ++ [(.rax, .ptr 2 0)])
    (frameWords ++ valWords) (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- Directive 3030, the cell stored: R12 its old state (ghost 48); `grow_one` returns at 3039. -/
def stored : Cut2 :=
  mkCut 3030 rs (keptRegs ++ [(.r12, .var 48)]) (frameWords ++ valWords) (ret := 3039)

/-- Directive 3039, back from `grow_one<Event>`: R14 the events' length (ghost 38). -/
def gret : Cut2 :=
  mkCut 3039 rs [(.rsp, .ptr 0 8), (.r13, .var 50), (.rbx, .var 33), (.rbp, .var 30),
    (.r12, .var 48), (.r14, .var 38)] (frameWords ++ valWords)

/-- `.LBB520_509`, the events' `Vec` with room: R14 the length (ghost 38). -/
def grow : Cut2 :=
  mkCut 2934 rs [(.rsp, .ptr 0 8), (.r13, .var 50), (.rbx, .var 33), (.rbp, .var 30),
    (.r12, .var 48), (.r14, .var 38)] (frameWords ++ valWords)

/-- The new event's address, the events' pointer (ghost 39) and `32 len`. -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 2939, the new event's 32 bytes (region 2, ghost 23) new, born: RAX the events'
pointer, RCX `32 len`, RDX the segment. -/
def evSlot : Cut2 :=
  mkCut 2939 (rs ++ [(23, 32)])
    [(.rsp, .ptr 0 8), (.r13, .var 50), (.rbx, .var 33), (.rbp, .var 30), (.r12, .var 48),
      (.r14, .var 38), (.rax, .var 39), (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)]
    (frameWords ++ valWords) [(evSym, 2, 0)] (born := [2])

/-- `.LBB520_510`, the old state's test; `spread` returns at 3051. -/
def linked : Cut2 :=
  mkCut 2946 rs [(.rsp, .ptr 0 8), (.r13, .var 50), (.rbx, .var 33), (.r12, .var 48)]
    (frameWords ++ valWords) (ret := 3051)

/-- After `spread`. -/
def afterSpread : Cut2 := mkCut 3051 rs [(.rsp, .ptr 0 8), (.r13, .var 50)] frameWords

/-- `.LBB520_511`, `put` done. -/
def exit : Cut2 := mkCut 2949 rs [(.rsp, .ptr 0 8), (.r13, .var 50)] frameWords

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body
