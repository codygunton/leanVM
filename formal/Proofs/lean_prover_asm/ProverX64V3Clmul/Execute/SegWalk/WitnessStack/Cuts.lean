module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `WitnessStack` handler (x86-64): the cuts

`RHint::WitnessStack { base, len, .. }` (`execute.rs:1104`): the run `b = fp + base` of `len`
cells and its check, `Stream::pop` of the hint's stream, then `put(b + j, vs[j])` for each value,
`Segment::put` inlined (a `PutKit` copy). Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `886` (`entry`, `.LBB520_146`): `b + len ≤ MAX_CELLS` (to `chk`, 904), else `ExecError::new`
  (back at `900`, `afterErr`), the error exit `9593` (`exitErr`);
- `904` (`chk`, `.LBB520_149`): the stream's bounds check (`.LBB520_1701`, 10663, a bounds panic);
  the call of `Stream::pop` (back at `915`, `popRet`);
- `915` (`popRet`): the pop's result at `2312(%rsp)`: an `Err`, `ExecError::new` of its fault
  (`.LBB520_1569`, back at `9734`, `afterErrP`), the error exit `9849` (`exitPop`, `.LBB520_1580`);
  no values, the hint loop's next hint (250); else the values' loop's head (`head`, 950), the
  values' pointer at `24(%rsp)`, `24 len` at `144(%rsp)`;
- the loop, `j` in R13 as `24 j`, the cell `b + j` in RBX: `head` (`.LBB520_157`, 950) reads
  value `j` (region 2, its 24 bytes) to R14, `48(%rsp)`, `32(%rsp)` and `192(%rsp)`, `ensure`, to
  `ens` (968); the put's cuts (`pgSlot` 994, `cell` 1000, `stored` 1024, `gret` 1032, `grow` 928,
  `evSlot` 933, `linked` 942, `afterSpread` 1038) to `exit` (`.LBB520_156`, 945); from there the
  next value's head or, after the last, the hint loop's next hint (250).

Region 0 is the frame below the loop's RSP `R` (ghost 17, from a callee's return slot), region 1 the
segment (ghost 20); before the loop region 2 is the hint's first 16 bytes (ghost 21), read-only,
and from the pop's return region 3 the popped stream's 40 bytes (ghost 24); in the loop region 2 is the value's 24 bytes
(ghost 22), read-only. The loop's cuts are over the context at the pop's return (`HCtx.at`), so the
cursor's write is before them.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessStack

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-! ## Before the loop -/

/-- The regions before the pop: the frame (ghost 17), the segment (20), the hint's 16 bytes
(21). -/
def rsH3 : List (Nat × Nat) := [(17, 2808), (20, 272), (21, 16)]

/-- The regions from the pop's return on: also the popped stream's 40 bytes (ghost 24,
`Stream::pop` writes its cursor at `32`), new at the return (the stream's id checked). -/
abbrev rsH : List (Nat × Nat) := rsH3 ++ [(24, 40)]

/-- The loop's locals the handler reads: the segment (`0(%rsp)`), the program (`88`) and the pc
(`12`, `u32`), the hint (`32`), `fp` (`64`), the streams' count (`480`) and pointer (`824`). -/
def frameWordsH : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 96, 8, .var 37⟩, ⟨0, 20, 4, .var 38⟩, ⟨0, 40, 8, .ptr 2 0⟩,
    ⟨0, 72, 8, .var 30⟩, ⟨0, 488, 8, .var 41⟩, ⟨0, 832, 8, .var 39⟩]

/-- The hint's `len` at `lo` (ghost 36). -/
def lenWord (lo : Nat) : Write := ⟨2, lo, 4, .var 36⟩

/-- The hint's `base` (ghost 33) and `len` (ghost 36). -/
def hintWords : List Write := [⟨2, 4, 4, .var 33⟩, lenWord 8]

/-- The words before the loop. -/
def wordsH : List Write := frameWordsH ++ hintWords

/-- The run's base `b = fp + base`, as the code adds it. -/
def bSym : Sym := .bin .add .W64 (.un (.bytes 0 4) .W64 (.var 33)) (.var 30)

/-- The regions `ex` past `rsH3`, from region 3 on, dirty whole (the popped stream's 40 bytes:
`Stream::pop` writes its cursor). -/
def exDirty (ex : List (Nat × Nat)) : List (Nat × Nat × Nat) :=
  ex.mapIdx fun j q ↦ (3 + j, 0, q.2)

/-- A cut before the loop at `i`, its regions `rsH3 ++ ex`, its dirty ranges `D` and `ex`'s
(`exDirty`). -/
def mkCutD (D : List (Nat × Nat × Nat)) (ex : List (Nat × Nat)) (i : Nat)
    (regs : List (Reg64 × Sym)) (ws : List Write) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rsH3 ++ ex
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  ro := [2]
  dirty := D ++ exDirty ex
  ret := ret

/-- The error's first 16 bytes at `192(%rsp)` (ghosts 40, 42). -/
def errWords : List Write := [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 8, .var 42⟩]

/-- `Stream::pop`'s result's words at `ro(%rsp)`: its tag (ghost 44), the values' pointer (45) and
count (46). -/
def popWordsAt (ro : Nat) : List Write :=
  [⟨0, ro + 8, 8, .var 44⟩, ⟨0, ro + 16, 8, .var 45⟩, ⟨0, ro + 24, 8, .var 46⟩]

/-- **`Stream::pop`'s call in a witness hint**, its directives and offsets: the cuts before the
loop dirty in `D` (and, from the pop's return, the stream's 40 bytes); the stream's bounds check
at `i` (`chk`), its panic at `pan`; the call's return `pr` (`popRet`), the result at `ro(%rsp)`;
`ExecError::new` of its fault back at `er` (`errP`); the values' loop's head at `hd`; the hint's
`len` at `lo`. RBX the run's base (ghost 47), R14 the stream (ghost 43). -/
structure PopAt where
  D : List (Nat × Nat × Nat)
  i : Nat
  pr : Nat
  er : Nat
  pan : Nat
  hd : Nat
  lo : Nat
  ro : Nat

namespace PopAt

variable (P : PopAt)

/-- The stream's bounds check, then the call of `Stream::pop`, which returns at `pr`. -/
def chk : Cut2 :=
  mkCutD P.D [] P.i [(.rsp, .ptr 0 8), (.rbx, .var 47), (.r14, .var 43)] (frameWordsH ++ [lenWord P.lo])
    (ret := P.pr)

/-- `Stream::pop`'s return: its result. `ExecError::new` of an `Err` returns at `er`. -/
def popRet : Cut2 :=
  mkCutD P.D [(24, 40)] P.pr [(.rsp, .ptr 0 8), (.rbx, .var 47), (.r14, .var 43)]
    (frameWordsH ++ [lenWord P.lo] ++ popWordsAt P.ro) (ret := P.er)

/-- After `ExecError::new` for the pop's fault: the error at `192(%rsp)`. -/
def errP : Cut2 := mkCutD P.D [(24, 40)] P.er [(.rsp, .ptr 0 8)] (frameWordsH ++ errWords)

end PopAt

/-- Where `WitnessStack` writes in the frame before the loop: a callee's return slot, the error at
`192(%rsp)`, the fault's tag at `528(%rsp)`, the pop's result at `2312(%rsp)` (the stream's
cursor is `exDirty`'s). -/
def dirtyH : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 200, 304), (0, 536, 540), (0, 2320, 2392)]

/-- A cut of `WitnessStack` before the loop at `i`. -/
def mkCutH (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write) (ret : Nat := 0) : Cut2 :=
  mkCutD dirtyH [] i regs ws ret

/-- `WitnessStack`'s pop: the bounds check at 904 (`.LBB520_149`), its panic `.LBB520_1701`
(10663), the return at 915, `ExecError::new` back at 9734, the loop's head at 950. -/
def popAt : PopAt := ⟨dirtyH, 904, 915, 9734, 10663, 950, 8, 2312⟩

/-- **A witness hint's entry** at `i`, its dirty ranges `D`: RDI the hint, R10 the segment, R14
the stream (ghost 43); the hint's words `hw`; `ExecError::new` returns at `ret`. -/
def entryAt (D : List (Nat × Nat × Nat)) (i ret : Nat) (hw : List Write) : Cut2 :=
  mkCutD D [] i [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0), (.r10, .ptr 1 0), (.r14, .var 43)]
    (frameWordsH ++ hw) (ret := ret)

/-- `.LBB520_146`, `WitnessStack`'s entry; `ExecError::new` returns at `900`. -/
abbrev entry : Cut2 := entryAt dirtyH 886 900 hintWords

/-- `.LBB520_149`, the run within `MAX_CELLS`: RBX `b` (ghost 47), R14 the stream. -/
abbrev chk : Cut2 := popAt.chk

/-- The stream's bounds panic (`.LBB520_1701`). -/
def panicI : Nat := 10663

/-- After `ExecError::new` for the run. -/
def afterErr : Cut2 := mkCutH 900 [(.rsp, .ptr 0 8)] (wordsH ++ errWords)

/-- The error exit `9593`: the error at `192(%rsp)`, its first 12 bytes in RAX and EBX. -/
def exitErr : Cut2 :=
  mkCutH 9593 [(.rsp, .ptr 0 8), (.rax, .var 40), (.rbx, .un (.bytes 0 4) .W64 (.var 42))]
    (frameWordsH ++ errWords)

/-- `Stream::pop`'s return. -/
abbrev popRet : Cut2 := popAt.popRet

/-- After `ExecError::new` for the pop's fault. -/
abbrev afterErrP : Cut2 := popAt.errP

/-- The error exit `9849` (`.LBB520_1580`): the error at `192(%rsp)`. -/
def exitPop : Cut2 := mkCutD dirtyH [(24, 40)] 9849 [(.rsp, .ptr 0 8)] (frameWordsH ++ errWords)

/-- The hint loop's next hint. -/
def exitNext : Cut2 := mkCutH 250 [(.rsp, .ptr 0 8)] [⟨0, 8, 8, .ptr 1 0⟩]

/-- The cuts of the walks before the loop. -/
def cutsH : List Nat := [250, 950, 9593, 9849]

/-- The directives the jumps of the handler's walks go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(892, 904), (903, 9593), (906, 10663), (916, 9728), (919, 250), (926, 950), (944, 1033),
    (949, 250), (969, 975), (971, 975), (973, 985), (984, 997), (990, 9665), (995, 1000),
    (1003, 1017), (1005, 1013), (1008, 1013), (1011, 945), (1016, 945), (1025, 942), (1029, 928),
    (1032, 928), (1038, 945), (9734, 9849), (10666, 10678)]

/-! ## The loop -/

/-- The frame (ghost 17) and the segment (ghost 20). -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- The frame's words every loop cut knows: the segment (`0(%rsp)`), the values' pointer (`24`,
ghost 52), `24 len` (`144`, ghost 51). -/
def frameWords : List Write := [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 32, 8, .var 52⟩, ⟨0, 152, 8, .var 51⟩]

/-- The segment's words `put` reads before its slot: the own ranges (`224` to `236`), the page
table's slice (`72`, `80`). -/
def segWords : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩]

/-- The value `put` writes: its lanes at `192(%rsp)`, the second also at `48(%rsp)` and the third
at `32(%rsp)`. -/
def valWords : List Write :=
  [⟨0, 200, 8, .var 30⟩, ⟨0, 208, 8, .var 31⟩, ⟨0, 216, 8, .var 32⟩, ⟨0, 56, 8, .var 31⟩,
    ⟨0, 40, 8, .var 32⟩]

/-- Where the loop writes: a callee's return slot, `32(%rsp)`, `48(%rsp)`, the value's copy at
`192(%rsp)`, the segment. -/
def dirtyRs : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 40, 48), (0, 56, 64), (0, 200, 224), (1, 0, 272)]

/-- The frame's 16-aligned word the head writes with `vmovdqa`: `192(%rsp)`. -/
def frameAligned : List (Sym × Nat) := [alignFactAt 0 200 16]

/-- A cut of the loop at `i`. -/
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

/-- Value `j`'s address, the values' pointer plus `24 j` (R13, ghost 50). -/
def valSym : Sym := mkAdd64 (.var 52) (.var 50)

/-- `.LBB520_157` (`i`, 950), the loop's head: R13 `24 j`, RBX the cell (ghost 33); value `j`
(region 2, ghost 22) read-only, its lanes the word's (ghosts 30 to 32). The loop's other cuts are at
fixed offsets from it (`WitnessHeap`'s copy of the loop is the same code from 671). -/
def headAt (i : Nat) : Cut2 :=
  mkCut i (rs ++ [(22, 24)]) [(.rsp, .ptr 0 8), (.r13, .var 50), (.rbx, .var 33)]
    (frameWords ++ [⟨2, 0, 8, .var 30⟩, ⟨2, 8, 8, .var 31⟩, ⟨2, 16, 8, .var 32⟩,
      ⟨1, 248, 8, .var 44⟩] ++ segWords) [(valSym, 2, 0)] (ro := [2])

/-- `ensure`'s `used`, ghost 47. -/
def usedW : Write := ⟨1, 248, 8, .var 47⟩

/-- `i + 18` (968), after `ensure(t)`: R14 the word's first lane, RAX `t` as a `u32`, RDI the
segment; `over` returns at `i + 50`. -/
def ensAt (i : Nat) : Cut2 :=
  mkCut (i + 18) rs [(.rsp, .ptr 0 8), (.r13, .var 50), (.rbx, .var 33), (.r14, .var 30),
      (.rax, .un .trunc .W32 (.var 33)), (.rdi, .ptr 1 0)]
    (frameWords ++ valWords ++ usedW :: segWords) (ret := i + 50)

/-- The registers the store keeps: `24 j`, `t`, the word's first lane, the not-own flag (RBP,
ghost 34). -/
def keptRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r13, .var 50), (.rbx, .var 33), (.r14, .var 30), (.rbp, .var 34)]

/-- The page table's slot's address, `pages + 8 (t >> 16)`. -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- `i + 44` (994), the page's slot (region 2, ghost 21) new: RDX the page table, RCX the page's
index (ghost 37), RAX the cell's offset in its page (ghost 36). -/
def pgSlotAt (i : Nat) : Cut2 :=
  mkCut (i + 44) (rs ++ [(21, 8)])
    (keptRegs ++ [(.rax, .var 36), (.rdx, .var 45), (.rcx, .var 37)])
    (frameWords ++ valWords ++ usedW :: segWords) [(slotSym, 2, 0)] (ro := [2])

/-- The cell's bytes, dirty: `over` may have entered it. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- `i + 50` (`.LBB520_164`, 1000), the slot's cell (region 2, ghost 22, at RAX) new, born,
dirty. -/
def cellAt (i : Nat) : Cut2 :=
  mkCut (i + 50) (rs ++ [(22, 32)]) (keptRegs ++ [(.rax, .ptr 2 0)]) (frameWords ++ valWords)
    (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- `i + 74` (1024), the cell stored: R12 its old state (ghost 48); `grow_one` returns at
`i + 82`. -/
def storedAt (i : Nat) : Cut2 :=
  mkCut (i + 74) rs (keptRegs ++ [(.r12, .var 48)]) (frameWords ++ valWords) (ret := i + 82)

/-- The registers after the store: RBP the events' length (ghost 38). -/
def lenRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r13, .var 50), (.rbx, .var 33), (.r14, .var 30), (.r12, .var 48),
    (.rbp, .var 38)]

/-- `i + 82` (1032), back from `grow_one<Event>`. -/
def gretAt (i : Nat) : Cut2 := mkCut (i + 82) rs lenRegs (frameWords ++ valWords)

/-- `i - 22` (`.LBB520_154`, 928), the events' `Vec` with room. -/
def growAt (i : Nat) : Cut2 := mkCut (i - 22) rs lenRegs (frameWords ++ valWords)

/-- The new event's address, the events' pointer (ghost 39) and `32 len`. -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- `i - 17` (933), the new event's 32 bytes (region 2, ghost 23) new, born: RAX the events'
pointer, RCX `32 len`, RDX the segment. -/
def evSlotAt (i : Nat) : Cut2 :=
  mkCut (i - 17) (rs ++ [(23, 32)])
    (lenRegs ++ [(.rax, .var 39), (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)])
    (frameWords ++ valWords) [(evSym, 2, 0)] (born := [2])

/-- `i - 8` (`.LBB520_155`, 942), the old state's test; `spread` returns at `i + 88`. -/
def linkedAt (i : Nat) : Cut2 :=
  mkCut (i - 8) rs [(.rsp, .ptr 0 8), (.r13, .var 50), (.rbx, .var 33), (.r12, .var 48)]
    (frameWords ++ valWords) (ret := i + 88)

/-- `i + 88` (1038), after `spread`. -/
def afterSpreadAt (i : Nat) : Cut2 :=
  mkCut (i + 88) rs [(.rsp, .ptr 0 8), (.r13, .var 50), (.rbx, .var 33)] frameWords

/-- `i - 5` (`.LBB520_156`, 945), `put` done. -/
def exitAt (i : Nat) : Cut2 :=
  mkCut (i - 5) rs [(.rsp, .ptr 0 8), (.r13, .var 50), (.rbx, .var 33)] frameWords

/-- `WitnessStack`'s loop, its head at 950. -/
abbrev head : Cut2 := headAt 950
abbrev ens : Cut2 := ensAt 950
abbrev pgSlot : Cut2 := pgSlotAt 950
abbrev cell : Cut2 := cellAt 950
abbrev stored : Cut2 := storedAt 950
abbrev gret : Cut2 := gretAt 950
abbrev grow : Cut2 := growAt 950
abbrev evSlot : Cut2 := evSlotAt 950
abbrev linked : Cut2 := linkedAt 950
abbrev afterSpread : Cut2 := afterSpreadAt 950
abbrev exit : Cut2 := exitAt 950

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessStack
