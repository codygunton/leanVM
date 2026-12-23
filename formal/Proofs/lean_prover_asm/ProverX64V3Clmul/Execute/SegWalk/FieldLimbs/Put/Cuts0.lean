module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Start

/-!
# `walk::<Segment>`'s `FieldLimbs` handler (x86-64): put 0's cuts

`put(b + 0, limb 0)` of `FieldLimbs`, `Machine::put` inlined (the first limb, at the cell `b` (RBX); RBP `len`), from `ensure`'s
end (directive 3107) to `put`'s end (3181), in `PutKit`'s convention: the value's lanes
`30` to `32`, `t` `33`, the not-own flag `34` (R12), the old state `48`
(R13), the events' length `38` (R12); `len` ghost `50`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Put0

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20). -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- The frame's words the copy keeps: the segment (`0(%rsp)`), the value's other lanes (`48`,
`24`, ghosts 51, 52). -/
def frameWords : List Write := [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 56, 8, .var 51⟩, ⟨0, 32, 8, .var 52⟩]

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

/-- `.LBB520_538` (directive 3093), the puts' start: RBX the cell `b` (ghost 33), RBP `len` (ghost
50), R14 the first limb (ghost 30); the word's other lanes at `48(%rsp)`, `24(%rsp)` (ghosts 51,
52). -/
def start : Cut2 :=
  mkCut 3093 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 50), (.r14, .var 30)]
    (frameWords ++ PutKit.startSeg)

theorem start_shape : PutKit.StartShape start [(.rbx, 33), (.rbp, 50), (.r14, 30)]
    [(48, 51), (24, 52)] := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `ensure`'s `used`, ghost 47. -/
def usedW : Write := ⟨1, 248, 8, .var 47⟩

/-- Directive 3107, after `ensure(t)`: the cell `t` (ghost 33), the value (ghost 30). -/
def ens : Cut2 :=
  mkCut 3107 rs [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 33), (.rax, .un .trunc .W32 (.var 33)), (.r14, .var 30), (.rdi, .ptr 1 0)]
    (frameWords ++ valWords ++ usedW :: segWords) (ret := 3138)

/-- The registers the store keeps: the loop's, `t`, the value, the not-own flag (ghost 34). -/
def keptRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 33), (.r14, .var 30), (.r12, .var 34)]

/-- The page table's slot's address, `pages + 8 (t >> 16)`. -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 3132, the page's slot (region 2, ghost 21) new: RDX the page table, RCX the
page's index (ghost 37), RAX the cell's offset in its page (ghost 36). -/
def pgSlot : Cut2 :=
  mkCut 3132 (rs ++ [(21, 8)])
    (keptRegs ++ [(.rax, .var 36), (.rdx, .var 45), (.rcx, .var 37)])
    (frameWords ++ valWords ++ usedW :: segWords) [(slotSym, 2, 0)] (ro := [2])

/-- The cell's bytes, dirty: `over` may have entered it. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- Directive 3138, the slot's cell (region 2, ghost 22, at RAX) new, born, dirty. -/
def cell : Cut2 :=
  mkCut 3138 (rs ++ [(22, 32)]) (keptRegs ++ [(.rax, .ptr 2 0)])
    (frameWords ++ valWords) (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- Directive 3157, the cell stored: its old state (ghost 48); `grow_one` returns at
3166. -/
def stored : Cut2 :=
  mkCut 3157 rs (keptRegs ++ [(.r13, .var 48)]) (frameWords ++ valWords) (ret := 3166)

/-- Directive 3166, the events' `Vec` with room: the length (ghost 38). -/
def grow : Cut2 :=
  mkCut 3166 rs [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 33), (.r14, .var 30), (.r13, .var 48), (.r12, .var 38)] (frameWords ++ valWords)

/-- The new event's address, the events' pointer (ghost 39) and `32 len`. -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 3171, the new event's 32 bytes (region 2, ghost 23) new, born: RAX the
events' pointer, RCX `32 len`, RDX the segment. -/
def evSlot : Cut2 :=
  mkCut 3171 (rs ++ [(23, 32)])
    [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 33), (.r14, .var 30), (.r13, .var 48), (.r12, .var 38),
      (.rax, .var 39), (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)]
    (frameWords ++ valWords) [(evSym, 2, 0)] (born := [2])

/-- Directive 3178, the old state's test; `spread` returns at 4454. -/
def linked : Cut2 :=
  mkCut 3178 rs [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 33), (.r13, .var 48)]
    (frameWords ++ valWords) (ret := 4454)

/-- Directive 4454, after `spread`. -/
def afterSpread : Cut2 :=
  mkCut 4454 rs [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 33)] frameWords

/-- Directive 3181, `put` done: RBX the cell `b` (ghost 33). -/
def exit : Cut2 :=
  mkCut 3181 rs [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 33)] frameWords

/-- The jumps of the copy (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(3108, 3113), (3110, 3113), (3112, 3123), (3122, 3134), (3128, 9665), (3133, 3138), (3141, 3152), (3143, 3148), (3145, 3148), (3147, 4426), (3151, 3181), (3158, 3178), (3162, 3166), (3180, 4448), (3095, 250), (4430, 3181), (4454, 3181)]

end

end ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Put0
