module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Start

/-!
# `walk::<Segment>`'s `FieldLimbs` handler (x86-64): put 1's cuts

`put(b + 1, limb 1)` of `FieldLimbs`, `Machine::put` inlined (the second limb, at the cell `b + 1` (R12); RBP `len`, RBX `b`), from `ensure`'s
end (directive 3196) to `put`'s end (3772), in `PutKit`'s convention: the value's lanes
`30` to `32`, `t` `33`, the not-own flag `34` (R14), the old state `48`
(R13), the events' length `38` (R14); `len` ghost `50`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Put1

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20). -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- The frame's words the copy keeps: the segment (`0(%rsp)`), the limb (`48`, the value's lane
ghost 30), the last lane (`24`, ghost 52). -/
def frameWords : List Write := [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 56, 8, .var 30⟩, ⟨0, 32, 8, .var 52⟩]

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

/-- Directive 3181, put 1's start (put 0 done): RBP `len` (ghost 50), RBX the cell `b` (ghost 53);
the limb at `48(%rsp)` (ghost 30), the last lane at `24(%rsp)` (ghost 52). -/
def start : Cut2 :=
  mkCut 3181 rs [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 53)] (frameWords ++ PutKit.startSeg)

theorem start_shape : PutKit.StartShape start [(.rbp, 50), (.rbx, 53)] [(48, 30), (24, 52)] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `ensure`'s `used`, ghost 47. -/
def usedW : Write := ⟨1, 248, 8, .var 47⟩

/-- Directive 3196, after `ensure(t)`: the cell `t` (ghost 33), the value (ghost 30). -/
def ens : Cut2 :=
  mkCut 3196 rs [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 53), (.r12, .var 33), (.rdi, .ptr 1 0)]
    (frameWords ++ valWords ++ usedW :: segWords) (ret := 3726)

/-- The registers the store keeps: the loop's, `t`, the value, the not-own flag (ghost 34). -/
def keptRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 53), (.r12, .var 33), (.r14, .var 34)]

/-- The page table's slot's address, `pages + 8 (t >> 16)`. -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 3221, the page's slot (region 2, ghost 21) new: RDX the page table, RCX the
page's index (ghost 37), RAX the cell's offset in its page (ghost 36). -/
def pgSlot : Cut2 :=
  mkCut 3221 (rs ++ [(21, 8)])
    (keptRegs ++ [(.rax, .var 36), (.rdx, .var 45), (.rcx, .var 37)])
    (frameWords ++ valWords ++ usedW :: segWords) [(slotSym, 2, 0)] (ro := [2])

/-- The cell's bytes, dirty: `over` may have entered it. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- Directive 3726, the slot's cell (region 2, ghost 22, at RAX) new, born, dirty. -/
def cell : Cut2 :=
  mkCut 3726 (rs ++ [(22, 32)]) (keptRegs ++ [(.rax, .ptr 2 0)])
    (frameWords ++ valWords) (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- Directive 3747, the cell stored: its old state (ghost 48); `grow_one` returns at
3756. -/
def stored : Cut2 :=
  mkCut 3747 rs (keptRegs ++ [(.r13, .var 48)]) (frameWords ++ valWords) (ret := 3756)

/-- Directive 3756, the events' `Vec` with room: the length (ghost 38). -/
def grow : Cut2 :=
  mkCut 3756 rs [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 53), (.r12, .var 33), (.r13, .var 48), (.r14, .var 38)] (frameWords ++ valWords)

/-- The new event's address, the events' pointer (ghost 39) and `32 len`. -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 3761, the new event's 32 bytes (region 2, ghost 23) new, born: RAX the
events' pointer, RCX `32 len`, RDX the segment. -/
def evSlot : Cut2 :=
  mkCut 3761 (rs ++ [(23, 32)])
    [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 53), (.r12, .var 33), (.r13, .var 48), (.r14, .var 38),
      (.rax, .var 39), (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)]
    (frameWords ++ valWords) [(evSym, 2, 0)] (born := [2])

/-- Directive 3769, the old state's test; `spread` returns at 4461. -/
def linked : Cut2 :=
  mkCut 3769 rs [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 53), (.r12, .var 33), (.r13, .var 48)]
    (frameWords ++ valWords) (ret := 4461)

/-- Directive 4461, after `spread`. -/
def afterSpread : Cut2 := mkCut 4461 rs [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 53)] frameWords

/-- Directive 3772, `put` done. -/
def exit : Cut2 := mkCut 3772 rs [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 53)] frameWords

/-- The jumps of the copy (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(3197, 3202), (3199, 3202), (3201, 3212), (3211, 3722), (3217, 9665), (3222, 3726), (3729, 3741), (3732, 3737), (3734, 3737), (3736, 4431), (3740, 3772), (3748, 3769), (3752, 3756), (3771, 4455), (3183, 250), (4435, 3772), (4461, 3772)]

end

end ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Put1
