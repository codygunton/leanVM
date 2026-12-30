module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `BitDecomposeExp` handler (x86-64), the loop: the cuts

The loop `put(bb + j, (n >> j) & 1)` for `j < nbits`, `Machine::put` inlined, `n` the logarithm
`bounded_dlog` found (a `u128`, its lanes at `48(%rsp)` and `24(%rsp)`), from its head
`.LBB520_665` (directive 3579) back to it through `.LBB520_664` (3575), or to the hint loop's next
hint (250) after the last bit. Directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `3579` (`head`): `j` in RBP, `nbits` at `32(%rsp)`, the bits' base at `1136(%rsp)`, `n`'s lanes
  at `48(%rsp)` and `24`;
- `3598` (`ens`): `ensure(bb + j)` done (`used` at `248` of the segment); the cell `t = bb + j` in
  RBX, the bit in R14 and at `192(%rsp)` (`200` and `208` zero);
- `3624` (`pgSlot`), `3630` (`cell`): the own cell's page slot, the slot's cell (`over` returns at
  `3630`);
- `3650` (`stored`): the cell stored, its old state in R13; `grow_one<Event>` returns at `3658`
  (`gret`), to `3560` (`grow`) where the events' `Vec` has room; `3565` (`evSlot`): the new event;
- `3572` (`linked`): the old state's test; `spread` returns at `3669` (`afterSpread`);
- `3575` (`exit`): `put` done.

The registers of this copy: `j` RBP, `t` RBX, the bit R14, the not-own flag R12 (the events'
length at `gret`, `grow`, `evSlot`), the old state R13. Region 0 is the frame below the loop's RSP
`R` (ghost 17, from a callee's return slot), region 1 the segment (ghost 20). The kit's ghosts
(`PutKit`): the value's lanes `30`, `31`, `32`; `t` (`33`); the not-own flag (`34`); the cell's
offset in its page, the page's index (`36`, `37`); the events' length and pointer (`38`, `39`); the
own ranges (`40` to `43`), `used` (`44`, `47` after `ensure`), the page table and its length (`45`,
`46`); the old state (`48`). The loop's: `j` (`50`), `nbits` (`51`), `bb` (`52`), `n`'s lanes
(`53`, `54`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20). -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- The frame's words every cut knows: the segment (`0(%rsp)`), `nbits` (`32`), the bits' base
(`1136`), `n`'s lanes (`48`, `24`). -/
def frameWords : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 40, 8, .var 51⟩, ⟨0, 1144, 8, .var 52⟩, ⟨0, 56, 8, .var 53⟩,
    ⟨0, 32, 8, .var 54⟩]

/-- The segment's words `put` reads before its slot: the own ranges (`224` to `236`), the page
table's slice (`72`, `80`). -/
def segWords : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩]

/-- The value `put` writes, at `192(%rsp)`: the bit, then two zero lanes. -/
def valWords : List Write := [⟨0, 200, 8, .var 30⟩, ⟨0, 208, 8, .var 31⟩, ⟨0, 216, 8, .var 32⟩]

/-- Where the loop writes: a callee's return slot, the value at `192(%rsp)`, the segment. -/
def dirtyRs : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 200, 224), (1, 0, 272)]

/-- A cut of the loop at `i`. -/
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

/-- `.LBB520_665`, the loop's head: RBP `j`. -/
def head : Cut2 :=
  mkCut 3579 rs [(.rsp, .ptr 0 8), (.rbp, .var 50)] (frameWords ++ ⟨1, 248, 8, .var 44⟩ :: segWords)

/-- `ensure`'s `used`, ghost 47. -/
def usedW : Write := ⟨1, 248, 8, .var 47⟩

/-- Directive 3598, after `ensure(t)`: RBX `t`, EAX `t` as a `u32`, R14 the bit, RDI the
segment; the value at `192(%rsp)`. -/
def ens : Cut2 :=
  mkCut 3598 rs [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 33),
      (.rax, .un .trunc .W32 (.var 33)), (.r14, .var 30), (.rdi, .ptr 1 0)]
    (frameWords ++ valWords ++ usedW :: segWords) (ret := 3630)

/-- The registers the store keeps: `j`, `t`, the bit, the not-own flag (R12, ghost 34). -/
def keptRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 33), (.r14, .var 30), (.r12, .var 34)]

/-- The page table's slot's address, `pages + 8 (t >> 16)`. -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 3624, the page's slot (region 2, ghost 21) new: RDX the page table, RCX the page's
index (ghost 37), RAX the cell's offset in its page (ghost 36). -/
def pgSlot : Cut2 :=
  mkCut 3624 (rs ++ [(21, 8)])
    (keptRegs ++ [(.rax, .var 36), (.rdx, .var 45), (.rcx, .var 37)])
    (frameWords ++ valWords ++ usedW :: segWords) [(slotSym, 2, 0)] (ro := [2])

/-- The cell's bytes, dirty: `over` may have entered it. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- `.LBB520_672`, the slot's cell (region 2, ghost 22, at RAX) new, born, dirty. -/
def cell : Cut2 :=
  mkCut 3630 (rs ++ [(22, 32)]) (keptRegs ++ [(.rax, .ptr 2 0)])
    (frameWords ++ valWords) (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- Directive 3650, the cell stored: R13 its old state (ghost 48); `grow_one` returns at 3658. -/
def stored : Cut2 :=
  mkCut 3650 rs (keptRegs ++ [(.r13, .var 48)]) (frameWords ++ valWords) (ret := 3658)

/-- Directive 3658, back from `grow_one<Event>`: R12 the events' length (ghost 38). -/
def gret : Cut2 :=
  mkCut 3658 rs [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 33), (.r14, .var 30),
    (.r13, .var 48), (.r12, .var 38)] (frameWords ++ valWords)

/-- `.LBB520_662`, the events' `Vec` with room: R12 the length (ghost 38). -/
def grow : Cut2 :=
  mkCut 3560 rs [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 33), (.r14, .var 30),
    (.r13, .var 48), (.r12, .var 38)] (frameWords ++ valWords)

/-- The new event's address, the events' pointer (ghost 39) and `32 len`. -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 3565, the new event's 32 bytes (region 2, ghost 23) new, born: RAX the events'
pointer, RCX `32 len`, RDX the segment. -/
def evSlot : Cut2 :=
  mkCut 3565 (rs ++ [(23, 32)])
    [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 33), (.r14, .var 30), (.r13, .var 48),
      (.r12, .var 38), (.rax, .var 39), (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)]
    (frameWords ++ valWords) [(evSym, 2, 0)] (born := [2])

/-- `.LBB520_663`, the old state's test; `spread` returns at 3669. -/
def linked : Cut2 :=
  mkCut 3572 rs [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rbx, .var 33), (.r13, .var 48)]
    (frameWords ++ valWords) (ret := 3669)

/-- After `spread`. -/
def afterSpread : Cut2 := mkCut 3669 rs [(.rsp, .ptr 0 8), (.rbp, .var 50)] frameWords

/-- `.LBB520_664`, `put` done. -/
def exit : Cut2 := mkCut 3575 rs [(.rsp, .ptr 0 8), (.rbp, .var 50)] frameWords

/-- The jumps of the loop (`jumpTable code`'s entries from 3560 to 3669). -/
def jt : List (Nat × Nat) :=
  [(3574, 3664), (3578, 250), (3599, 3605), (3601, 3605), (3603, 3615), (3614, 3627), (3620, 9665),
    (3625, 3630), (3633, 3645), (3635, 3641), (3637, 3641), (3639, 3659), (3644, 3575),
    (3651, 3572), (3655, 3560), (3658, 3560), (3663, 3575), (3669, 3575)]

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Body
