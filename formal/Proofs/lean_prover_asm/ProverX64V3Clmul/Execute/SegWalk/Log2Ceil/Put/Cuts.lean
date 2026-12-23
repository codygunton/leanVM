module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `Log2Ceil` handler (x86-64), its `put`: the cuts

`put(dst, g^max(⌈log2 w⌉, floor))`, `Machine::put` inlined, from `ensure`'s end (directive 1554) to
the hint loop's next hint (250), where `put` ends, in `PutKit`'s convention: the value's lanes `30`
to `32`, `t` `33` (RBX), the not-own flag `34` (RBP), the old state `48` (R12), the events' length
`38` (R13).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20). -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- The frame's words the copy keeps: the segment (`0(%rsp)`). -/
def frameWords : List Write := [⟨0, 8, 8, .ptr 1 0⟩]

/-- The segment's words `put` reads before its slot: the own ranges (`224` to `236`), the page
table's slice (`72`, `80`). -/
def segWords : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩]

/-- The value `put` writes, at `192(%rsp)`: its lanes (ghosts 30 to 32). -/
def valWords : List Write := [⟨0, 200, 8, .var 30⟩, ⟨0, 208, 8, .var 31⟩, ⟨0, 216, 8, .var 32⟩]

/-- Where the copy writes: a callee's return slot, the value at `192(%rsp)`, the segment. -/
def dirtyRs : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 200, 224), (1, 0, 272)]

/-- A cut of the copy at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := dirtyRs) (bounds : List (Sym × Nat) := []) :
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

/-- `.LBB520_258` (directive 1542), the put's entry: RBX the cell (ghost 33), R14 the power
(ghost 30). -/
def start : Cut2 :=
  mkCut 1542 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 30)]
    (frameWords ++ ⟨1, 248, 8, .var 44⟩ :: segWords)

/-- `ensure`'s `used`, ghost 47. -/
def usedW : Write := ⟨1, 248, 8, .var 47⟩

/-- Directive 1554, after `ensure(t)`: the cell `t` (ghost 33), the value (ghost 30). -/
def ens : Cut2 :=
  mkCut 1554 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rax, .un .trunc .W32 (.var 33)), (.r14, .var 30), (.rdi, .ptr 1 0)]
    (frameWords ++ valWords ++ usedW :: segWords) (ret := 1932)

/-- The registers the store keeps: the loop's, `t`, the value, the not-own flag (ghost 34). -/
def keptRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 30), (.rbp, .var 34)]

/-- The page table's slot's address, `pages + 8 (t >> 16)`. -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 1579, the page's slot (region 2, ghost 21) new: RDX the page table, RCX the
page's index (ghost 37), RAX the cell's offset in its page (ghost 36). -/
def pgSlot : Cut2 :=
  mkCut 1579 (rs ++ [(21, 8)])
    (keptRegs ++ [(.rax, .var 36), (.rdx, .var 45), (.rcx, .var 37)])
    (frameWords ++ valWords ++ usedW :: segWords) [(slotSym, 2, 0)] (ro := [2])

/-- The cell's bytes, dirty: `over` may have entered it. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- Directive 1932, the slot's cell (region 2, ghost 22, at RAX) new, born, dirty. -/
def cell : Cut2 :=
  mkCut 1932 (rs ++ [(22, 32)]) (keptRegs ++ [(.rax, .ptr 2 0)])
    (frameWords ++ valWords) (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- Directive 1952, the cell stored: its old state (ghost 48); `grow_one` returns at
1961. -/
def stored : Cut2 :=
  mkCut 1952 rs (keptRegs ++ [(.r12, .var 48)]) (frameWords ++ valWords) (ret := 1961)

/-- Directive 1961, the events' `Vec` with room: the length (ghost 38). -/
def grow : Cut2 :=
  mkCut 1961 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 30), (.r12, .var 48), (.r13, .var 38)] (frameWords ++ valWords)

/-- The new event's address, the events' pointer (ghost 39) and `32 len`. -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 1966, the new event's 32 bytes (region 2, ghost 23) new, born: RAX the
events' pointer, RCX `32 len`, RDX the segment. -/
def evSlot : Cut2 :=
  mkCut 1966 (rs ++ [(23, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 30), (.r12, .var 48), (.r13, .var 38),
      (.rax, .var 39), (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)]
    (frameWords ++ valWords) [(evSym, 2, 0)] (born := [2])

/-- Directive 1973, the old state's test; `spread` returns at 1981. -/
def linked : Cut2 :=
  mkCut 1973 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r12, .var 48)]
    (frameWords ++ valWords) (ret := 1981)

/-- Directive 1981, after `spread`. -/
def afterSpread : Cut2 := mkCut 1981 rs [(.rsp, .ptr 0 8)] frameWords

/-- Directive 250, `put` done. -/
def exit : Cut2 := mkCut 250 rs [(.rsp, .ptr 0 8)] frameWords

/-- The jumps of the copy (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(1555, 1560), (1557, 1560), (1559, 1570), (1569, 1928), (1575, 9665), (1580, 1932), (1935, 1947), (1938, 2198), (1940, 2198), (1942, 2198), (1946, 250), (1953, 1973), (1957, 1961), (1975, 250), (1981, 250), (2201, 250)]

end

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Put
