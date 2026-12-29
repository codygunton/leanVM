module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `CellAddress` handler (x86-64), the put: the cuts

`m.put(p, g^c)` (`Segment`'s `Machine::put`, `segments.rs:651`), inlined from `.LBB520_243`
(directive 1453) to the hint loop's next hint (250), as a `put` piece (`PutKit`). Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `1453` (`start`): RBX the cell `p`, R14 the word's first lane `g^c`;
- `1465` (`ens`): `ensure(p)` done (`used` at `248` of the segment), the word at `192(%rsp)` (its
  first lane, then two zero lanes), RAX `p` as a `u32`, RDI the segment; the own test, the page
  table's bound (`.LBB520_898`, 9665, panics), or `over` (back at `1890`);
- `1538` (`pgSlot`), `1890` (`cell`, `.LBB520_338`): the own cell's page slot, the slot's cell;
- `1898` (`stored`): the cell stored, its old state in R12; the events' `Vec` with room, or
  `grow_one<Event>`, both to `1907` (`grow`, `.LBB520_342`); `1912` (`evSlot`): the new event;
- `1919` (`linked`, `.LBB520_343`): the old state's test; `spread` returns at `1927`
  (`afterSpread`);
- `250` (`exit`, `.LBB520_30`): `put` done, the hint loop's next hint.

Region 0 is the frame below the loop's RSP `R` (ghost 17, from a callee's return slot), region 1
the segment (ghost 20); the kit's ghosts (`PutKit`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CellAddress.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20). -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- The frame's word every cut knows: the segment (`0(%rsp)`). -/
def frameWords : List Write := [⟨0, 8, 8, .ptr 1 0⟩]

/-- The segment's words `put` reads before its slot: the own ranges (`224` to `236`), the page
table's slice (`72`, `80`). -/
def segWords : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩]

/-- The word `put` writes, at `192(%rsp)`: `g^c`, then two zero lanes. -/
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

/-- `.LBB520_243`, the put's entry: RBX the cell `p` (ghost 33), R14 `g^c` (ghost 30). -/
def start : Cut2 :=
  mkCut 1453 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 30)]
    (frameWords ++ ⟨1, 248, 8, .var 44⟩ :: segWords)

/-- `ensure`'s `used`, ghost 47. -/
def usedW : Write := ⟨1, 248, 8, .var 47⟩

/-- Directive 1465, after `ensure(p)`: RAX `p` as a `u32`, RDI the segment; the word at
`192(%rsp)`. -/
def ens : Cut2 :=
  mkCut 1465 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 30),
      (.rax, .un .trunc .W32 (.var 33)), (.rdi, .ptr 1 0)]
    (frameWords ++ valWords ++ usedW :: segWords) (ret := 1890)

/-- The registers the store keeps: `p`, `g^c`, the not-own flag (RBP, ghost 34). -/
def keptRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 30), (.rbp, .var 34)]

/-- The page table's slot's address, `pages + 8 (p >> 16)`. -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 1538, the page's slot (region 2, ghost 21) new: RDX the page table, RCX the page's
index (ghost 37), RAX the cell's offset in its page (ghost 36). -/
def pgSlot : Cut2 :=
  mkCut 1538 (rs ++ [(21, 8)])
    (keptRegs ++ [(.rax, .var 36), (.rdx, .var 45), (.rcx, .var 37)])
    (frameWords ++ valWords ++ usedW :: segWords) [(slotSym, 2, 0)] (ro := [2])

/-- The cell's bytes, dirty: `over` may have entered it. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- `.LBB520_338`, the slot's cell (region 2, ghost 22, at RAX) new, born, dirty. -/
def cell : Cut2 :=
  mkCut 1890 (rs ++ [(22, 32)]) (keptRegs ++ [(.rax, .ptr 2 0)])
    (frameWords ++ valWords) (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- Directive 1898, the cell stored: R12 its old state (ghost 48); `grow_one` returns at 1907. -/
def stored : Cut2 :=
  mkCut 1898 rs (keptRegs ++ [(.r12, .var 48)]) (frameWords ++ valWords) (ret := 1907)

/-- `.LBB520_342`, the events' `Vec` with room: R13 the length (ghost 38). -/
def grow : Cut2 :=
  mkCut 1907 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 30), (.r12, .var 48),
    (.r13, .var 38)] (frameWords ++ valWords)

/-- The new event's address, the events' pointer (ghost 39) and `32 len`. -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 1912, the new event's 32 bytes (region 2, ghost 23) new, born: RAX the events'
pointer, RCX `32 len`, RDX the segment. -/
def evSlot : Cut2 :=
  mkCut 1912 (rs ++ [(23, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 30), (.r12, .var 48), (.r13, .var 38),
      (.rax, .var 39), (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)]
    (frameWords ++ valWords) [(evSym, 2, 0)] (born := [2])

/-- `.LBB520_343`, the old state's test; `spread` returns at 1927. -/
def linked : Cut2 :=
  mkCut 1919 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r12, .var 48)] (frameWords ++ valWords)
    (ret := 1927)

/-- After `spread`. -/
def afterSpread : Cut2 := mkCut 1927 rs [(.rsp, .ptr 0 8)] frameWords

/-- `.LBB520_30`, `put` done: the hint loop's next hint. -/
def exit : Cut2 := mkCut 250 rs [(.rsp, .ptr 0 8)] frameWords

/-- The jumps the put's walks meet (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(1466, 1519), (1468, 1519), (1470, 1529), (1528, 1886), (1534, 9665), (1539, 1890),
    (1893, 1936), (1899, 1919), (1903, 1907), (1921, 250), (1927, 250), (1938, 2198),
    (1940, 2198), (1942, 2198), (1946, 250), (2201, 250)]

end

end ProverX64V3Clmul.Execute.SegWalk.CellAddress.Put
