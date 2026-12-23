module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64), the loop's `put`: the cuts

`put(bb + j, digit j)` of the digit loop, `Machine::put` inlined, from `ensure`'s end (directive
4091) to `put`'s end (`.LBB520_752`, 4012), in `PutKit`'s convention: the value's lanes `30` to
`32`, `t` `33` (R12), the not-own flag `34` (R14), the old state `48` (RBX), the events' length
`38` (R14). The loop's ghosts: `j` (`50`, RBP), `ndigits` (`51`), the bits' base (`52`), `st`
(`53`), `n`'s lanes (`54`, `55`), the mask (`56`), the hint's address (`57`), the reduction's
constant (`58`, `59`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20). -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- The frame's words the loop keeps: the segment (`0(%rsp)`), `ndigits` (`504`), the bits' base
(`48`), the first digit's bit `st` (`160`), `n`'s lanes (`24`, `144`), the digit's mask (`784`), the
hint (`32`), the reduction's constant `27` and `0` (`96`, `104`, ghosts 58, 59). -/
def frameWords : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 512, 8, .var 51⟩, ⟨0, 56, 8, .var 52⟩, ⟨0, 168, 8, .var 53⟩,
    ⟨0, 32, 8, .var 54⟩, ⟨0, 152, 8, .var 55⟩, ⟨0, 792, 8, .var 56⟩, ⟨0, 40, 8, .var 57⟩,
    ⟨0, 104, 8, .var 58⟩, ⟨0, 112, 8, .var 59⟩]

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

/-- Directive 4091, after `ensure(t)`: the cell `t` (ghost 33), the value (ghost 30). -/
def ens : Cut2 :=
  mkCut 4091 rs [(.rsp, .ptr 0 8), (.rbp, .var 50), (.r12, .var 33), (.r13, .var 30), (.rdi, .ptr 1 0)]
    (frameWords ++ valWords ++ usedW :: segWords) (ret := 4122)

/-- The registers the store keeps: the loop's, `t`, the value, the not-own flag (ghost 34). -/
def keptRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .var 50), (.r12, .var 33), (.r13, .var 30), (.r14, .var 34)]

/-- The page table's slot's address, `pages + 8 (t >> 16)`. -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 4116, the page's slot (region 2, ghost 21) new: RDX the page table, RCX the
page's index (ghost 37), RAX the cell's offset in its page (ghost 36). -/
def pgSlot : Cut2 :=
  mkCut 4116 (rs ++ [(21, 8)])
    (keptRegs ++ [(.rax, .var 36), (.rdx, .var 45), (.rcx, .var 37)])
    (frameWords ++ valWords ++ usedW :: segWords) [(slotSym, 2, 0)] (ro := [2])

/-- The cell's bytes, dirty: `over` may have entered it. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- Directive 4122, the slot's cell (region 2, ghost 22, at RAX) new, born, dirty. -/
def cell : Cut2 :=
  mkCut 4122 (rs ++ [(22, 32)]) (keptRegs ++ [(.rax, .ptr 2 0)])
    (frameWords ++ valWords) (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- Directive 4142, the cell stored: its old state (ghost 48); `grow_one` returns at
4150. -/
def stored : Cut2 :=
  mkCut 4142 rs (keptRegs ++ [(.rbx, .var 48)]) (frameWords ++ valWords) (ret := 4150)

/-- Directive 4150, back from `grow_one<Event>`: the events' length (ghost 38). -/
def gret : Cut2 :=
  mkCut 4150 rs [(.rsp, .ptr 0 8), (.rbp, .var 50), (.r12, .var 33), (.r13, .var 30), (.rbx, .var 48), (.r14, .var 38)] (frameWords ++ valWords)

/-- Directive 3997, the events' `Vec` with room: the length (ghost 38). -/
def grow : Cut2 :=
  mkCut 3997 rs [(.rsp, .ptr 0 8), (.rbp, .var 50), (.r12, .var 33), (.r13, .var 30), (.rbx, .var 48), (.r14, .var 38)] (frameWords ++ valWords)

/-- The new event's address, the events' pointer (ghost 39) and `32 len`. -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 4002, the new event's 32 bytes (region 2, ghost 23) new, born: RAX the
events' pointer, RCX `32 len`, RDX the segment. -/
def evSlot : Cut2 :=
  mkCut 4002 (rs ++ [(23, 32)])
    [(.rsp, .ptr 0 8), (.rbp, .var 50), (.r12, .var 33), (.r13, .var 30), (.rbx, .var 48), (.r14, .var 38),
      (.rax, .var 39), (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)]
    (frameWords ++ valWords) [(evSym, 2, 0)] (born := [2])

/-- Directive 4009, the old state's test; `spread` returns at 4161. -/
def linked : Cut2 :=
  mkCut 4009 rs [(.rsp, .ptr 0 8), (.rbp, .var 50), (.r12, .var 33), (.rbx, .var 48)]
    (frameWords ++ valWords) (ret := 4161)

/-- Directive 4161, after `spread`. -/
def afterSpread : Cut2 := mkCut 4161 rs [(.rsp, .ptr 0 8), (.rbp, .var 50)] frameWords

/-- Directive 4012, `put` done. -/
def exit : Cut2 := mkCut 4012 rs [(.rsp, .ptr 0 8), (.rbp, .var 50)] frameWords

/-- The jumps of the copy (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(4011, 4156), (4015, 4162), (4092, 4098), (4094, 4098), (4096, 4108), (4107, 4119), (4112, 9665), (4117, 4122), (4125, 4137), (4127, 4133), (4129, 4133), (4131, 4151), (4136, 4012), (4143, 4009), (4147, 3997), (4150, 3997), (4155, 4012), (4161, 4012)]

end

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Put
