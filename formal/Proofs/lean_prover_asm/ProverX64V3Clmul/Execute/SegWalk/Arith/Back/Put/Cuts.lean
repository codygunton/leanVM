module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s `put`: the cuts

`MUL`'s back-solve ends with `Machine::put(t, c · k⁻¹)` (`segments.rs:651`), inlined, from
directive 8805 to `reads`' entry `.LBB520_1451` (8895): `ensure(t)` (`used` at `248` of the
segment), the slot (an own cell in its page, any other `Segment::over`'s), then `store`: a written
cell of another word gives up (`abandoned`, `264`), a written cell of the same word is left, any
other takes the word, written, with the event `Put` if not own (`grow_one<Event>` when the events'
`Vec` is full), then `spread` (9570) if it was linked. It is `put`'s piece (`Arith/Put/`) with
other homes: the cell `t` in RBX, the value at `64(%rsp)` and `192(%rsp)` (lanes 0, 1) and in R14
(lane 2, stored to `208(%rsp)`), the not-own flag and then the events' length at `144(%rsp)`, the
old state in R13. Directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `8805` (`entry`): `ensure`;
- `8813` (`ens`): the own test, then the page table's bound (`.LBB520_898`, 9665, past it), the
  page's slot (`pgSlot`) or `over` (returning to `8844`);
- `8839` (`pgSlot`): the page table's slot `pages[t / 2^16]` (region 2) new;
- `8844` (`cell`, `.LBB520_1440`): the slot's cell (region 2, at RAX) new; the store's tests;
- `8867` (`stored`): the not-own flag's test; `grow_one<Event>` returns to `8876`;
- `8876` (`grow`, `.LBB520_1448`): the events' `Vec` has room; `8882` (`evSlot`): the new event's
  32 bytes (region 2) new;
- `8889` (`linked`, `.LBB520_1449`): the old state's test, then `spread` (returning to `9571`) or
  `reads`' entry;
- `8895` (`exit`): `reads`' entry, R10 the segment.

Region 0 is the frame below the loop's RSP `R` (ghost 17), region 1 the segment (ghost 20).
Ghosts: the value's lanes `30`, `31`, `32`; `t` (`33`, RBX; `49`, its low half in RAX); the
not-own flag (`34`, the byte at `144(%rsp)`); the page's offset and index (`36`, `37`); the old
state (R13, `48`); the events' length and pointer (`38`, `39`); R12 and RBP the cells `aa`, `ab`
(`12`, `7`), kept.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The walk's frame below the loop's RSP: the return slot, 2744 bytes of locals, six pushes. -/
abbrev frameBytes : Nat := 2800

/-- The frame (ghost 17) and the segment (ghost 20). -/
def rs : List (Nat × Nat) := [(17, frameBytes + 8), (20, 272)]

/-- The frame's words every cut knows: the segment (`0(%rsp)`), the value's lanes 0, 1 at
`64(%rsp)` and `192(%rsp)`. -/
def frameWords : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 72, 8, .var 30⟩, ⟨0, 80, 8, .var 31⟩, ⟨0, 200, 8, .var 30⟩,
    ⟨0, 208, 8, .var 31⟩]

/-- Lane 2 at `208(%rsp)`, which `ensure`'s path stores. -/
def lane2W : Write := ⟨0, 216, 8, .var 32⟩

/-- The segment's words `put` reads before its slot: the own ranges (`224` to `236`, ghosts `40`
to `43`), the page table's slice (`72`, `80`: ghosts `45`, `46`). -/
def segWords : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩]

/-- Where the piece writes: a callee's return slot, `144(%rsp)`, `208(%rsp)`, the segment. -/
def dirtyRs : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 152, 160), (0, 216, 224), (1, 0, 272)]

/-- The frame's 16-aligned word the code reads with `vmovdqa`: `64(%rsp)`. -/
def frameAligned : List (Sym × Nat) := [alignFactAt 0 72 16]

/-- A cut of the piece at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := dirtyRs) : Cut2 where
  i := i
  rs := r
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  bounds := frameAligned
  dirty := dirty
  born := born
  ro := ro
  ret := ret

/-- The registers every cut keeps: RSP, RBX `t`, R12 and RBP (`aa`, `ab`). -/
def baseRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r12, .var 12), (.rbp, .var 7)]

/-- Directive 8805, `put`'s entry: RBX `t`, R14 lane 2, `used` (ghost 44). -/
def entry : Cut2 :=
  mkCut 8805 rs (baseRegs ++ [(.r14, .var 32)]) (frameWords ++ ⟨1, 248, 8, .var 44⟩ :: segWords)

/-- `ensure(t)`'s `used`, ghost 47. -/
def usedW : Write := ⟨1, 248, 8, .var 47⟩

/-- Directive 8813, after `ensure`: RDI the segment, RAX `t` (`movl %ebx, %eax`, ghost 49), lane 2
at `208(%rsp)`; `over` returns to 8844. -/
def ens : Cut2 :=
  mkCut 8813 rs (baseRegs ++ [(.rdi, .ptr 1 0), (.r14, .var 32), (.rax, .var 49)])
    (frameWords ++ lane2W :: usedW :: segWords) (ret := 8844)

/-- The registers after the own test: R14 the value's lane 2. -/
def keptRegs : List (Reg64 × Sym) := baseRegs ++ [(.r14, .var 32)]

/-- The not-own flag's byte at `144(%rsp)` (ghost 34). -/
def flagW : Write := ⟨0, 152, 1, .var 34⟩

/-- The page table's slot's address, `pages + 8 (t >> 16)`. -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 8839's load, the page's slot (region 2, ghost 21) new: RDX the page table, RCX the
page's index (ghost 37), RAX the cell's offset in its page (ghost 36). -/
def pgSlot : Cut2 :=
  mkCut 8839 (rs ++ [(21, 8)])
    (keptRegs ++ [(.rax, .var 36), (.rdx, .var 45), (.rcx, .var 37)])
    (frameWords ++ lane2W :: flagW :: usedW :: segWords) [(slotSym, 2, 0)] (ro := [2])

/-- The cell's bytes, dirty: `over` may have entered it. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- `.LBB520_1440`, the slot's cell (region 2, ghost 22, at RAX) new, born, dirty. -/
def cell : Cut2 :=
  mkCut 8844 (rs ++ [(22, 32)]) (keptRegs ++ [(.rax, .ptr 2 0)])
    (frameWords ++ [lane2W, flagW]) (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- Directive 8867, the cell stored: R13 its old state (ghost 48); `grow_one` returns to 8876. -/
def stored : Cut2 :=
  mkCut 8867 rs (keptRegs ++ [(.r13, .var 48)]) (frameWords ++ [lane2W, flagW]) (ret := 8876)

/-- The events' length at `144(%rsp)` (ghost 38). -/
def lenW : Write := ⟨0, 152, 8, .var 38⟩

/-- `.LBB520_1448`, the events' `Vec` with room. -/
def grow : Cut2 :=
  mkCut 8876 rs (keptRegs ++ [(.r13, .var 48)]) (frameWords ++ [lane2W, lenW])

/-- The new event's address, the events' pointer (ghost 39) and `32 len`. -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 8882, the new event's 32 bytes (region 2, ghost 23) new, born: RAX the events'
pointer, RCX `32 len`, RSI the length, RDX the segment. -/
def evSlot : Cut2 :=
  mkCut 8882 (rs ++ [(23, 32)])
    (keptRegs ++ [(.r13, .var 48), (.rax, .var 39), (.rcx, .bin .shl .W64 (.var 38) (.lit 5)),
      (.rsi, .var 38), (.rdx, .ptr 1 0)])
    (frameWords ++ [lane2W, lenW]) [(evSym, 2, 0)] (born := [2])

/-- `.LBB520_1449`, the old state's test; `spread` returns to 9571. -/
def linked : Cut2 :=
  mkCut 8889 rs (baseRegs ++ [(.r13, .var 48)]) (frameWords ++ [lane2W]) (ret := 9571)

/-- After `spread`. -/
def afterSpread : Cut2 := mkCut 9571 rs baseRegs frameWords

/-- `.LBB520_1451`, `reads`' entry: R10 the segment. -/
def exit : Cut2 := mkCut 8895 rs (baseRegs ++ [(.r10, .ptr 1 0)]) frameWords

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(8814, 8819), (8816, 8819), (8818, 8830), (8829, 8841), (8835, 9665), (8840, 8844),
    (8847, 8862), (8851, 8858), (8855, 8858), (8857, 8892), (8861, 8892), (8868, 8889),
    (8873, 8876), (8891, 9566), (9571, 8892)]

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put
