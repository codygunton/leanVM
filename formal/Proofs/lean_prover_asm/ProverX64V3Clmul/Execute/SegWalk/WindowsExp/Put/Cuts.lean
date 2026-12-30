module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `WindowsExp` handler (x86-64), the loop's `put`: the cuts

`put(bb + pos + i, g^window(i))` of the window loop, `Machine::put` inlined, from `ensure`'s end
(directive 2794) to `put`'s end (`.LBB520_466`, 2690), in `PutKit`'s convention: the value's lanes
`30` to `32`, `t` `33` (R12), the not-own flag `34` (RBX), the old state `48` (R13), the events'
length `38` (RBX); the segment in R9 at `ens`. The loop's ghosts: `i` (`50`), the value's lanes
(`51`, `52`, `53`), the bits' base (`54`), `count` (`55`), the hint's address (`56`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20). -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- The frame's words the loop keeps: the segment (`0(%rsp)`), the window's index `i` (`24`), the
value's lanes (`48`, `56`; the third in RBP, ghost 53), the bits' base (`144`), `count` (`160`), the
hint (`32`), the reduction's constant (`96`, `104`). -/
def frameWords : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 32, 8, .var 50⟩, ⟨0, 56, 8, .var 51⟩, ⟨0, 64, 8, .var 52⟩,
    ⟨0, 152, 8, .var 54⟩, ⟨0, 168, 4, .var 55⟩, ⟨0, 40, 8, .var 56⟩, ⟨0, 104, 8, .lit 27⟩,
    ⟨0, 112, 8, .lit 0⟩]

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

/-- `ensure`'s `used`, ghost 47. -/
def usedW : Write := ⟨1, 248, 8, .var 47⟩

/-- Directive 2794, after `ensure(t)`: the cell `t` (ghost 33), the value (ghost 30). -/
def ens : Cut2 :=
  mkCut 2794 rs [(.rsp, .ptr 0 8), (.rbp, .var 53), (.r12, .var 33), (.r14, .var 30), (.r9, .ptr 1 0)]
    (frameWords ++ valWords ++ usedW :: segWords) (ret := 2828)

/-- The registers the store keeps: the loop's, `t`, the value, the not-own flag (ghost 34). -/
def keptRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .var 53), (.r12, .var 33), (.r14, .var 30), (.rbx, .var 34)]

/-- The page table's slot's address, `pages + 8 (t >> 16)`. -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 2820, the page's slot (region 2, ghost 21) new: RDX the page table, RCX the
page's index (ghost 37), RAX the cell's offset in its page (ghost 36). -/
def pgSlot : Cut2 :=
  mkCut 2820 (rs ++ [(21, 8)])
    (keptRegs ++ [(.rax, .var 36), (.rdx, .var 45), (.rcx, .var 37)])
    (frameWords ++ valWords ++ usedW :: segWords) [(slotSym, 2, 0)] (ro := [2])

/-- The cell's bytes, dirty: `over` may have entered it. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- Directive 2828, the slot's cell (region 2, ghost 22, at RAX) new, born, dirty. -/
def cell : Cut2 :=
  mkCut 2828 (rs ++ [(22, 32)]) (keptRegs ++ [(.rax, .ptr 2 0)])
    (frameWords ++ valWords) (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- Directive 2848, the cell stored: its old state (ghost 48); `grow_one` returns at
2857. -/
def stored : Cut2 :=
  mkCut 2848 rs (keptRegs ++ [(.r13, .var 48)]) (frameWords ++ valWords) (ret := 2857)

/-- Directive 2857, back from `grow_one<Event>`: the events' length (ghost 38). -/
def gret : Cut2 :=
  mkCut 2857 rs [(.rsp, .ptr 0 8), (.rbp, .var 53), (.r12, .var 33), (.r14, .var 30), (.r13, .var 48), (.rbx, .var 38)] (frameWords ++ valWords)

/-- Directive 2675, the events' `Vec` with room: the length (ghost 38). -/
def grow : Cut2 :=
  mkCut 2675 rs [(.rsp, .ptr 0 8), (.rbp, .var 53), (.r12, .var 33), (.r14, .var 30), (.r13, .var 48), (.rbx, .var 38)] (frameWords ++ valWords)

/-- The new event's address, the events' pointer (ghost 39) and `32 len`. -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 2680, the new event's 32 bytes (region 2, ghost 23) new, born: RAX the
events' pointer, RCX `32 len`, RDX the segment. -/
def evSlot : Cut2 :=
  mkCut 2680 (rs ++ [(23, 32)])
    [(.rsp, .ptr 0 8), (.rbp, .var 53), (.r12, .var 33), (.r14, .var 30), (.r13, .var 48), (.rbx, .var 38),
      (.rax, .var 39), (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)]
    (frameWords ++ valWords) [(evSym, 2, 0)] (born := [2])

/-- Directive 2687, the old state's test; `spread` returns at 2869. -/
def linked : Cut2 :=
  mkCut 2687 rs [(.rsp, .ptr 0 8), (.rbp, .var 53), (.r12, .var 33), (.r13, .var 48)]
    (frameWords ++ valWords) (ret := 2869)

/-- Directive 2869, after `spread`. -/
def afterSpread : Cut2 := mkCut 2869 rs [(.rsp, .ptr 0 8), (.rbp, .var 53)] frameWords

/-- Directive 2690, `put` done. -/
def exit : Cut2 := mkCut 2690 rs [(.rsp, .ptr 0 8), (.rbp, .var 53)] frameWords

/-- The jumps of the copy (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(2689, 2863), (2695, 2870), (2795, 2801), (2797, 2801), (2799, 2811), (2810, 2823), (2816, 9665), (2821, 2828), (2831, 2843), (2833, 2839), (2835, 2839), (2837, 2858), (2842, 2690), (2849, 2687), (2853, 2675), (2857, 2675), (2862, 2690), (2869, 2690)]

end

end ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Put
