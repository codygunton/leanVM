module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s allocation path (x86-64), the put: the cuts

`put(cell, g^next_free)` (`Segment`'s `Machine::put`, `segments.rs:651`), inlined from
`.LBB520_591` (directive 4328) to `.LBB520_29` (247), then `next_free'` back to `524(%rsp)` and the
hint loop's next hint (250), as a `put` piece (`PutKit`). Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `4328` (`start`): RBX the cell, R14 the word's first lane `g^next_free`, RDI the segment;
- `4339` (`ens`): `ensure(cell)` done, the word at `192(%rsp)`; the own test, the page table's
  bound (`.LBB520_898`, 9665, panics), or `over` (back at `4370`);
- `4364` (`pgSlot`), `4370` (`cell`, `.LBB520_598`): the own cell's page slot, the slot's cell;
- `4389` (`stored`): the cell stored, its old state in R12; the events' `Vec` with room, or
  `grow_one<Event>` (back at `4398`, `gret`), both to `232` (`grow`, `.LBB520_27`); `237`
  (`evSlot`): the new event;
- `244` (`linked`, `.LBB520_28`): the old state's test; `spread` returns at `4447`
  (`afterSpread`);
- `247` (`exit`, `.LBB520_29`): `put` done; `next_free'` (`1092(%rsp)`) to `524(%rsp)`;
- `250` (`next`, `.LBB520_30`): the hint loop's next hint.

Region 0 is the frame below the loop's RSP `R` (ghost 17, from a callee's return slot), region 1
the segment (ghost 20); the kit's ghosts (`PutKit`), and the copy's own: `next_free'` (`50`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Alloc.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20). -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- The frame's words every cut knows: the segment (`0(%rsp)`), `next_free'` (`1092`, `u32`,
ghost 50). -/
def frameWords : List Write := [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 1100, 4, .var 50⟩]

/-- The segment's words `put` reads before its slot: the own ranges (`224` to `236`), the page
table's slice (`72`, `80`). -/
def segWords : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩]

/-- The word `put` writes, at `192(%rsp)`: `g^next_free`, then two zero lanes. -/
def valWords : List Write := [⟨0, 200, 8, .var 30⟩, ⟨0, 208, 8, .var 31⟩, ⟨0, 216, 8, .var 32⟩]

/-- Where the put writes: a callee's return slot, the word at `192(%rsp)`, the segment. -/
def dirtyRs : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 200, 224), (1, 0, 272)]

/-- A cut of the put at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := dirtyRs) : Cut2 where
  i := i
  rs := r
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  bounds := []
  dirty := dirty
  born := born
  ro := ro
  ret := ret

/-- `.LBB520_591`, the put's entry: RBX the cell (ghost 33), R14 `g^next_free` (ghost 30), RDI the
segment. -/
def start : Cut2 :=
  mkCut 4328 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 30), (.rdi, .ptr 1 0)]
    (frameWords ++ ⟨1, 248, 8, .var 44⟩ :: segWords)

/-- `ensure`'s `used`, ghost 47. -/
def usedW : Write := ⟨1, 248, 8, .var 47⟩

/-- Directive 4339, after `ensure(cell)`: RAX the cell as a `u32`, RDI the segment; the word at
`192(%rsp)`. -/
def ens : Cut2 :=
  mkCut 4339 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 30),
      (.rax, .un .trunc .W32 (.var 33)), (.rdi, .ptr 1 0)]
    (frameWords ++ valWords ++ usedW :: segWords) (ret := 4370)

/-- The registers the store keeps: the cell, `g^next_free`, the not-own flag (RBP, ghost 34). -/
def keptRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 30), (.rbp, .var 34)]

/-- The page table's slot's address, `pages + 8 (cell >> 16)`. -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 4364, the page's slot (region 2, ghost 21) new: RDX the page table, RCX the page's
index (ghost 37), RAX the cell's offset in its page (ghost 36). -/
def pgSlot : Cut2 :=
  mkCut 4364 (rs ++ [(21, 8)])
    (keptRegs ++ [(.rax, .var 36), (.rdx, .var 45), (.rcx, .var 37)])
    (frameWords ++ valWords ++ usedW :: segWords) [(slotSym, 2, 0)] (ro := [2])

/-- The cell's bytes, dirty: `over` may have entered it. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- `.LBB520_598`, the slot's cell (region 2, ghost 22, at RAX) new, born, dirty. -/
def cell : Cut2 :=
  mkCut 4370 (rs ++ [(22, 32)]) (keptRegs ++ [(.rax, .ptr 2 0)])
    (frameWords ++ valWords) (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- Directive 4389, the cell stored: R12 its old state (ghost 48); `grow_one` returns at 4398. -/
def stored : Cut2 :=
  mkCut 4389 rs (keptRegs ++ [(.r12, .var 48)]) (frameWords ++ valWords) (ret := 4398)

/-- The registers from `grow_one` to the event: the cell, `g^next_free`, the old state, the events'
length (R13, ghost 38). -/
def evRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 30), (.r12, .var 48), (.r13, .var 38)]

/-- Directive 4398, back from `grow_one<Event>`. -/
def gret : Cut2 := mkCut 4398 rs evRegs (frameWords ++ valWords)

/-- `.LBB520_27`, the events' `Vec` with room. -/
def grow : Cut2 := mkCut 232 rs evRegs (frameWords ++ valWords)

/-- The new event's address, the events' pointer (ghost 39) and `32 len`. -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 237, the new event's 32 bytes (region 2, ghost 23) new, born: RAX the events'
pointer, RCX `32 len`, RDX the segment. -/
def evSlot : Cut2 :=
  mkCut 237 (rs ++ [(23, 32)])
    (evRegs ++ [(.rax, .var 39), (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)])
    (frameWords ++ valWords) [(evSym, 2, 0)] (born := [2])

/-- `.LBB520_28`, the old state's test; `spread` returns at 4447. -/
def linked : Cut2 :=
  mkCut 244 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r12, .var 48)] (frameWords ++ valWords)
    (ret := 4447)

/-- After `spread`. -/
def afterSpread : Cut2 := mkCut 4447 rs [(.rsp, .ptr 0 8)] frameWords

/-- `.LBB520_29`, `put` done. -/
def exit : Cut2 := mkCut 247 rs [(.rsp, .ptr 0 8)] frameWords

/-- `.LBB520_30`, the hint loop's next hint: `next_free'` (its `u32`) at `524(%rsp)`. -/
def next : Cut2 :=
  mkCut 250 rs [(.rsp, .ptr 0 8)]
    (frameWords ++ [⟨0, 532, 4, .un (.bytes 0 4) .W64 (.var 50)⟩])
    (dirty := dirtyRs ++ [(0, 532, 536)])

/-- The jumps the put's walks meet (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(246, 4441), (4340, 4345), (4342, 4345), (4344, 4355), (4354, 4366), (4360, 9665),
    (4365, 4370), (4373, 4384), (4375, 4380), (4377, 4380), (4379, 4399), (4383, 247),
    (4390, 244), (4394, 232), (4398, 232), (4403, 247), (4447, 247)]

end

end ProverX64V3Clmul.Execute.SegWalk.Alloc.Put
