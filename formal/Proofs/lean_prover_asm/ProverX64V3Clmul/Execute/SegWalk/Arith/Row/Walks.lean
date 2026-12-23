module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the walks from the cuts
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wEntry := run code jt [pageCut.i, overRet.i, 9665] entry.i entry.S

sym_walk wPage := run code jt [cellCut.i] pageCut.i pageCut.S

sym_walk wCell := run code jt [mulT.tag, xorT.tag] cellCut.i cellCut.S

sym_walk wOver := run code jt [pendCut.i] overRet.i overRet.S

sym_walk wPend := run code jt [pendStore.i] pendCut.i pendCut.S

sym_walk wPendS := run code jt [mulT.tag, xorT.tag] pendStore.i pendStore.S

sym_walk wTagM := run code jt [mulT.loop, mulT.drained] mulT.tag (tagCut mulT).S
sym_walk wLoopM := run code jt [mulT.body, mulT.grown] mulT.loop (loopCut mulT).S
sym_walk wGrownM := run code jt [mulT.body] mulT.grown (grownCut mulT).S
sym_walk wBodyM := run code jt [mulT.loop, mulT.drained] mulT.body (bodyCut mulT).S
sym_walk wDrainedM := run code jt [mulT.mret, mulT.hdr] mulT.drained (drainedCut mulT).S
sym_walk wMretM := run code jt [mulT.pushed, 10657] mulT.mret (mretCut mulT).S
sym_walk wPushedM := run code jt [mulT.pushed + 4] mulT.pushed (pushedCut mulT).S
sym_walk wHdrSM := run code jt [mulT.hdr] (mulT.pushed + 4) (hdrStore mulT).S
sym_walk wHdrM := run code jt [mulT.row] mulT.hdr (hdrCut mulT).S
sym_walk wRowM := run code jt [9534] mulT.row (rowCut mulT).S

sym_walk wTagX := run code jt [xorT.loop, xorT.drained] xorT.tag (tagCut xorT).S
sym_walk wLoopX := run code jt [xorT.body, xorT.grown] xorT.loop (loopCut xorT).S
sym_walk wGrownX := run code jt [xorT.body] xorT.grown (grownCut xorT).S
sym_walk wBodyX := run code jt [xorT.loop, xorT.drained] xorT.body (bodyCut xorT).S
sym_walk wDrainedX := run code jt [xorT.mret, xorT.hdr] xorT.drained (drainedCut xorT).S
sym_walk wMretX := run code jt [xorT.pushed, 10657] xorT.mret (mretCut xorT).S
sym_walk wPushedX := run code jt [xorT.pushed + 4] xorT.pushed (pushedCut xorT).S
sym_walk wHdrSX := run code jt [xorT.hdr] (xorT.pushed + 4) (hdrStore xorT).S
sym_walk wHdrX := run code jt [xorT.row] xorT.hdr (hdrCut xorT).S
sym_walk wRowX := run code jt [9534] xorT.row (rowCut xorT).S

@[expose] public section

/-! ## The edges' ghosts -/

/-- `pageCut`'s: the page's slot. -/
def σPage : List (Nat × Sym) := [(21, slotAddr)]

/-- `cellCut`'s: the page's pointer, the cell. -/
def σCell : List (Nat × Sym) := [(31, .load 3 0 8), (22, cellAddrS (.load 3 0 8))]

/-- `pendCut`'s: the pending counts' length, `nbump`. -/
def σPend : List (Nat × Sym) := [(36, .load 1 64 8), (37, .load 1 265 1)]

/-- `pendStore`'s: the pending counts' pointer, the count's slot. -/
def σPendS : List (Nat × Sym) :=
  [(39, .load 1 56 8), (24, mkAdd64 (.load 1 56 8) (mkBin .mul .W64 (.var 36) (.lit 8)))]

/-- `3 n` as `leaq (%r,%r,2)` forms it. -/
def n3Of (n : Sym) : Sym := .bin .add .W64 n (.bin .mul .W64 n (.lit 2))

/-- The drain's end, `pending.ptr + 8 len`. -/
def endS : Sym := .bin .add .W64 (.load 1 56 8) (.bin .mul .W64 (.load 1 64 8) (.lit 8))

/-- The drain's start to its head: R13, R12, R14, the end, the row's index, pending count `0`. -/
def σTagLoop (T : Tbl) : List (Nat × Sym) :=
  [(41, mkAdd64 (.load 1 56 8) (.lit 8)), (42, .load 1 40 8),
    (43, .bin .add .W64 (.bin .mul .W64 (n3Of (.load 1 40 8)) (.lit 4)) (.lit 9)),
    (44, endS), (45, .load 0 (T.off + 32) 8), (25, .load 1 56 8)]

/-- The drain's start to its end, nothing to drain: the row's index. -/
def σTagDone (T : Tbl) : List (Nat × Sym) := [(45, .load 0 (T.off + 32) 8)]

/-- The pending count's place and cell. -/
def σPc : List (Nat × Sym) := [(46, .un (.zext .W8) .W32 (.load 3 0 1)), (47, .load 3 4 4)]

/-- The fixup's slot, `fixSlotS - 9` (`fixSlotS` is its byte `9`, the table's tag). -/
def σSlot : List (Nat × Sym) := [(26, .bin .add .W64 fixSlotS (.lit (2 ^ 64 - 9)))]

/-- A fixup's store to the drain's head: the next pending count. -/
def σNext : List (Nat × Sym) :=
  [(41, .bin .add .W64 (.var 41) (.lit 8)), (42, .bin .add .W64 (.var 42) (.lit 1)),
    (43, .bin .add .W64 (.var 43) (.lit 12)), (25, .var 41)]

/-- The chunks' count after the new chunk's room. -/
def σPushed (T : Tbl) : List (Nat × Sym) := [(49, .load 0 (T.off + 24) 8)]

/-- The new chunk's header's slot. -/
def σHdrS (T : Tbl) : List (Nat × Sym) :=
  [(53, .load 0 (T.off + 16) 8), (28, mkAdd64 (.load 0 (T.off + 16) 8) (mkBin .mul .W64 n3S (.lit 8)))]


/-- The last chunk's header, `P + 24 (n - 1)` for `n ≠ 0`, as `cmovne` forms it. -/
def lastHdrOf (P n : Sym) : Sym :=
  .ite (.not (.cmp .eq .W64 (.bin .and .W64 n n) (.lit 0)))
    (.bin .add .W64 (.bin .add .W64 P (.bin .mul .W64 (n3Of n) (.lit 8))) (.lit (2 ^ 64 - 24))) n

/-- The last chunk's header from the drain's end. -/
def σHdr (T : Tbl) : List (Nat × Sym) :=
  let n := .load 0 (T.off + 24) 8
  let P := .load 0 (T.off + 16) 8
  [(52, n3Of n), (53, P), (50, lastHdrOf P n), (29, lastHdrOf P n)]

/-- The last chunk's header after the new chunk's push. -/
def σHdrN : List (Nat × Sym) :=
  let n := .bin .add .W64 (.var 49) (.lit 1)
  [(52, n3Of n), (50, lastHdrOf (.var 53) n), (29, lastHdrOf (.var 53) n)]

/-- The row's slot. -/
def σRow : List (Nat × Sym) :=
  [(51, .load 3 16 8),
    (35, mkAdd64 (.load 3 8 8)
      (mkBin .mul .W64 (.bin .add .W64 (.load 3 16 8) (.bin .mul .W64 (.load 3 16 8) (.lit 2)))
        (.lit 8)))]

/-- The ranges of the frame, the segment and the GOT slot among `l`: what `covered` checks (the
born regions' are the callees', `Out`). -/
def low (l : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) := l.filter (·.1 < 3)

end

public section

/-! ## `bump` -/

theorem ok_entryPage : edgeOk2 σPage entry pageCut 3 wEntry.S2 [(1, 248, 256)] = true ∧
    (low (entry.dirty ++ [(1, 248, 256)])).all (covered σPage [] entry pageCut) = true := by
  decide +kernel

/-- The over call's leaves' checks: `Segment::over(self, ac)`, the overlay cell in RAX. -/
@[expose] def overLeafOk (S : SState) : Bool :=
  callOk2 [] [(.rax, 23)] [] entry overRet 3 S [(0, 0, 8), (1, 248, 256)] [(1, 0, 272)] [] &&
    writesWithin S [(0, 0, 8), (1, 248, 256)] &&
    (low (entry.dirty ++ [(0, 0, 8), (1, 248, 256)] ++ [(1, 0, 272)])).all
      (covered [] (exOf [(.rax, 23)] []) entry overRet) &&
    S.reg .rsp == some (.ptr 0 0) && S.reg .rdi == some (.ptr 1 0) && S.reg .rsi == some acS

theorem ok_entryOver0 : overLeafOk wEntry.S0 = true := by decide +kernel

theorem ok_entryOver1 : overLeafOk wEntry.S1 = true := by decide +kernel

theorem ok_pageCell : edgeOk2 σCell pageCut cellCut 3 wPage.S0 [] = true ∧
    (low pageCut.dirty).all (covered σCell [] pageCut cellCut) = true := by decide +kernel

@[expose] def limCell : List (Nat × Nat × Nat) := [(0, 40, 48), (1, 260, 264), (1, 265, 266), (3, 24, 28)]

theorem ok_cellTag : ∀ T ∈ [mulT, xorT],
    edgeOk2 [] cellCut (tagCut T) 3 wCell.S0 limCell = true ∧
    (low (cellCut.dirty ++ limCell)).all (covered [] [] cellCut (tagCut T)) = true := by
  decide +kernel

@[expose] def limOver : List (Nat × Nat × Nat) := [(0, 40, 48), (3, 24, 28)]

theorem ok_overPend : edgeOk2 σPend overRet pendCut 3 wOver.S0 limOver = true ∧
    (low (overRet.dirty ++ limOver)).all (covered σPend [] overRet pendCut) = true := by
  decide +kernel

/-- What `grow_one<(u8, u32)>`'s call may write of the cut's regions: the segment and, the
overlay cell being in the segment's blocks, region 3. -/
@[expose] def climOverGrow : List (Nat × Nat × Nat) := [(1, 0, 272), (3, 0, 32)]

theorem ok_overGrow : callOk2 σPend [] [] overRet pendCut 3 wOver.S1 ((0, 0, 8) :: limOver)
      climOverGrow [] = true ∧
    writesWithin wOver.S1 ((0, 0, 8) :: limOver) = true ∧
    (low (overRet.dirty ++ (0, 0, 8) :: limOver ++ climOverGrow)).all
      (covered σPend [] overRet pendCut) = true ∧
    wOver.S1.reg .rdi = some (.ptr 1 48) ∧ wOver.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel

theorem ok_pendStore : edgeOk2 σPendS pendCut pendStore 3 wPend.S0 [] = true ∧
    (low pendCut.dirty).all (covered σPendS [] pendCut pendStore) = true := by
  decide +kernel

@[expose] def limPendS : List (Nat × Nat × Nat) := [(1, 64, 72), (1, 265, 266), (3, 0, 1), (3, 4, 8)]

theorem ok_pendTag : ∀ T ∈ [mulT, xorT],
    edgeOk2 [] pendStore (tagCut T) 3 wPendS.S0 limPendS = true ∧
    (low (pendStore.dirty ++ limPendS)).all (covered [] [] pendStore (tagCut T)) = true := by
  decide +kernel

/-- RSP at the leaves that end at a stop entry: the bounds panic, the allocation failure. -/
theorem rsp_stops : wEntry.S2.reg .rsp = some (.ptr 0 8) ∧ wMretM.S0.reg .rsp = some (.ptr 0 8) ∧
    wMretX.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-! ## The drain, per table -/

@[expose] def limTag : List (Nat × Nat × Nat) :=
  [(0, 56, 64), (0, 104, 112), (0, 208, 240), (1, 64, 72)]

@[expose] def limBody : List (Nat × Nat × Nat) := [(1, 40, 48), (4, 0, 10)]

@[expose] def limDrained : List (Nat × Nat × Nat) := [(0, 56, 64), (1, 265, 266)]

@[expose] def limHdrS (T : Tbl) : List (Nat × Nat × Nat) := [(0, T.off + 24, T.off + 32), (3, 0, 24)]

@[expose] def limRow (T : Tbl) : List (Nat × Nat × Nat) :=
  [(0, T.off + 32, T.off + 40), (3, 16, 24), (4, 0, 24)]

/-- The drain's and the row's push's checks for table `T`, its walks `w*`. -/
@[expose] def drainChecks (T : Tbl) (tag0 tag1 loop0 loop1 grown body drained0 drained1 mret1 mret2 pushed
    hdrS hdr0 row : SState) : List Bool := [
  -- the drain's start: nothing to drain, or the head
  edgeOk2 (σTagDone T) (tagCut T) (drainedCut T) 3 tag0 limTag &&
    (low ((tagCut T).dirty ++ limTag)).all (covered (σTagDone T) [] (tagCut T) (drainedCut T)),
  edgeOk2 (σTagLoop T) (tagCut T) (loopCut T) 3 tag1 limTag &&
    (low ((tagCut T).dirty ++ limTag)).all (covered (σTagLoop T) [] (tagCut T) (loopCut T)),
  -- the head: the fixup's room, or `grow_one<Fixup>`
  edgeOk2 (σPc ++ σSlot) (loopCut T) (bodyCut T) 4 loop0 [] &&
    (low (loopCut T).dirty).all (covered (σPc ++ σSlot) [] (loopCut T) (bodyCut T)),
  callOk2 σPc [] [] (loopCut T) (grownCut T) 4 loop1 [(0, 0, 8)] [(1, 0, 272), (3, 0, 8)] [] &&
    writesWithin loop1 [(0, 0, 8)] &&
    (low ((loopCut T).dirty ++ [(0, 0, 8)] ++ [(1, 0, 272), (3, 0, 8)])).all
      (covered σPc [] (loopCut T) (grownCut T)) &&
    loop1.reg .rdi == some (.ptr 1 24) && loop1.reg .rsp == some (.ptr 0 0),
  edgeOk2 σSlot (grownCut T) (bodyCut T) 4 grown [] &&
    (low (grownCut T).dirty).all (covered σSlot [] (grownCut T) (bodyCut T)),
  -- a fixup's store: the next count, or the end
  edgeOk2 σNext (bodyCut T) (loopCut T) 3 body limBody &&
    (low ((bodyCut T).dirty ++ limBody)).all (covered σNext [] (bodyCut T) (loopCut T)),
  edgeOk2 [] (bodyCut T) (drainedCut T) 3 body limBody &&
    (low ((bodyCut T).dirty ++ limBody)).all (covered [] [] (bodyCut T) (drainedCut T)),
  -- the end: `malloc` of a chunk, or the last chunk
  callOk2 [] [(.rax, 48)] [] (drainedCut T) (mretCut T) 3 drained0 ((0, 0, 8) :: limDrained) [] [] &&
    writesWithin drained0 ((0, 0, 8) :: limDrained) &&
    (low ((drainedCut T).dirty ++ (0, 0, 8) :: limDrained)).all
      (covered [] (exOf [(.rax, 48)] []) (drainedCut T) (mretCut T)) &&
    drained0.reg .rdi == some (.lit 393216) && drained0.reg .rsp == some (.ptr 0 0),
  edgeOk2 (σHdr T) (drainedCut T) (hdrCut T) 3 drained1 limDrained &&
    (low ((drainedCut T).dirty ++ limDrained)).all (covered (σHdr T) [] (drainedCut T) (hdrCut T)),
  -- after `malloc`: the chunk's room, or `grow_one<Vec<Drow>>`
  edgeOk2 (σPushed T) (mretCut T) (pushedCut T) 3 mret1 [] &&
    (low (mretCut T).dirty).all (covered (σPushed T) [] (mretCut T) (pushedCut T)),
  callOk2 (σPushed T) [] [] (mretCut T) (pushedCut T) 3 mret2 [(0, 0, 8)]
      [(0, T.off + 8, T.off + 24)] [] &&
    writesWithin mret2 [(0, 0, 8)] &&
    (low ((mretCut T).dirty ++ [(0, 0, 8)] ++ [(0, T.off + 8, T.off + 24)])).all
      (covered (σPushed T) [] (mretCut T) (pushedCut T)) &&
    mret2.reg .rdi == some (.ptr 0 (T.off + 8)) && mret2.reg .rsp == some (.ptr 0 0),
  -- the chunk's header
  edgeOk2 (σHdrS T) (pushedCut T) (hdrStore T) 3 pushed [] &&
    (low (pushedCut T).dirty).all (covered (σHdrS T) [] (pushedCut T) (hdrStore T)),
  edgeOk2 σHdrN (hdrStore T) (hdrCut T) 3 hdrS (limHdrS T) &&
    (low ((hdrStore T).dirty ++ limHdrS T)).all (covered σHdrN [] (hdrStore T) (hdrCut T)),
  -- the row's room, its push
  edgeOk2 σRow (hdrCut T) (rowCut T) 4 hdr0 [] &&
    (low (hdrCut T).dirty).all (covered σRow [] (hdrCut T) (rowCut T)),
  edgeOk2 [] (rowCut T) endCut 3 row (limRow T) &&
    (low ((rowCut T).dirty ++ limRow T)).all (covered [] [] (rowCut T) endCut)]

/-- All of `drainChecks`. -/
@[expose] def drainOk (T : Tbl) (tag0 tag1 loop0 loop1 grown body drained0 drained1 mret1 mret2 pushed
    hdrS hdr0 row : SState) : Bool :=
  (drainChecks T tag0 tag1 loop0 loop1 grown body drained0 drained1 mret1 mret2 pushed hdrS hdr0
    row).all id

theorem ok_drainM : drainOk mulT wTagM.S0 wTagM.S1 wLoopM.S0 wLoopM.S1 wGrownM.S0 wBodyM.S0
    wDrainedM.S0 wDrainedM.S1 wMretM.S1 wMretM.S2 wPushedM.S0 wHdrSM.S0 wHdrM.S0 wRowM.S0 = true := by
  decide +kernel

theorem ok_drainX : drainOk xorT wTagX.S0 wTagX.S1 wLoopX.S0 wLoopX.S1 wGrownX.S0 wBodyX.S0
    wDrainedX.S0 wDrainedX.S1 wMretX.S1 wMretX.S2 wPushedX.S0 wHdrSX.S0 wHdrX.S0 wRowX.S0 = true := by
  decide +kernel

end

@[expose] public section

/-! ## The leaves' writes -/

/-- `ac + 1`. -/
def ac1S : Sym := .bin .add .W64 acS (.lit 1)

/-- `used = max(used, ac + 1)`, as `cmova` forms it. -/
def usedS : Sym :=
  .ite (.and (.not (.cmp .ult .W64 ac1S (.load 1 248 8))) (.not (.cmp .eq .W64 ac1S (.load 1 248 8))))
    ac1S (.load 1 248 8)

def usedW : Write := ⟨1, 248, 8, usedS⟩

/-- `counts = max(counts, count + 1)` (`u32`). -/
def cntS : Sym := .bin .add .W32 (.load 3 24 4) (.lit 1)

def countsS : Sym :=
  .ite (.and (.not (.cmp .ult .W32 cntS (.load 1 260 4))) (.not (.cmp .eq .W32 cntS (.load 1 260 4))))
    cntS (.load 1 260 4)

/-- `nbump + 1` (`u8`). -/
def nbumpW : Write := ⟨1, 265, 1, .bin .add .W8 (.load 1 265 1) (.lit 1)⟩

theorem mem_entryOver0 : wEntry.S0.mem = [⟨0, 0, 8, .retAddr⟩, usedW] := by decide +kernel
theorem mem_entryOver1 : wEntry.S1.mem = [⟨0, 0, 8, .retAddr⟩, usedW] := by decide +kernel
theorem mem_entryPage : wEntry.S2.mem = [usedW] := by decide +kernel
theorem mem_cell : wCell.S0.mem =
    [nbumpW, ⟨1, 260, 4, .un .trunc .W32 countsS⟩, ⟨3, 24, 4, cntS⟩, ⟨0, 40, 8, .load 3 24 4⟩] := by
  decide +kernel
theorem mem_over0 : wOver.S0.mem = [⟨3, 24, 4, cntS⟩, ⟨0, 40, 8, .load 3 24 4⟩] := by decide +kernel
theorem mem_over1 : wOver.S1.mem =
    [⟨0, 0, 8, .retAddr⟩, ⟨3, 24, 4, cntS⟩, ⟨0, 40, 8, .load 3 24 4⟩] := by decide +kernel
theorem mem_pendS : wPendS.S0.mem =
    [nbumpW, ⟨1, 64, 8, .bin .add .W64 (.var 36) (.lit 1)⟩, ⟨3, 4, 4, .un .trunc .W32 (.var 30)⟩,
      ⟨3, 0, 1, .un .trunc .W8 (.un (.zext .W8) .W32 (.var 37))⟩] := by decide +kernel

/-- The drain's start's writes, table `T`'s count read at `T.off + 32`. -/
def tagMem (T : Tbl) : List Write :=
  [⟨0, 232, 8, .lit 0⟩, ⟨0, 224, 8, .load 1 64 8⟩, ⟨0, 216, 8, .ptr 1 48⟩, ⟨0, 208, 8, endS⟩,
    ⟨0, 104, 8, endS⟩, ⟨1, 64, 8, .lit 0⟩, ⟨0, 56, 8, .load 0 (T.off + 32) 8⟩]

/-- A fixup's store, its table's tag `tb`. -/
def bodyMem (T : Tbl) : List Write :=
  [⟨1, 40, 8, .bin .add .W64 (.var 42) (.lit 1)⟩, ⟨4, 9, 1, .lit T.tb⟩,
    ⟨4, 8, 1, .un .trunc .W8 (.var 46)⟩, ⟨4, 4, 4, .un .trunc .W32 (.var 47)⟩,
    ⟨4, 0, 4, .un .trunc .W32 (.var 45)⟩]

/-- The drain's end: the row's index shifted, `nbump = 0`. -/
def drainedMem : List Write := [⟨0, 56, 8, .bin .shl .W64 (.var 45) (.lit 50)⟩, ⟨1, 265, 1, .lit 0⟩]

/-- The new chunk's header and the chunks' count. -/
def hdrSMem (T : Tbl) : List Write :=
  [⟨0, T.off + 24, 8, .bin .add .W64 (.var 49) (.lit 1)⟩, ⟨3, 16, 8, .lit 0⟩, ⟨3, 8, 8, .var 48⟩,
    ⟨3, 0, 8, .lit 16384⟩]

theorem mem_tagM : wTagM.S0.mem = tagMem mulT ∧ wTagM.S1.mem = tagMem mulT := by decide +kernel
theorem mem_tagX : wTagX.S0.mem = tagMem xorT ∧ wTagX.S1.mem = tagMem xorT := by decide +kernel
theorem mem_loopM : wLoopM.S0.mem = [] ∧ wLoopM.S1.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem mem_loopX : wLoopX.S0.mem = [] ∧ wLoopX.S1.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem mem_bodyM : wBodyM.S0.mem = bodyMem mulT := by decide +kernel
theorem mem_bodyX : wBodyX.S0.mem = bodyMem xorT := by decide +kernel
theorem mem_drainedM : wDrainedM.S0.mem = ⟨0, 0, 8, .retAddr⟩ :: drainedMem ∧
    wDrainedM.S1.mem = drainedMem := by decide +kernel
theorem mem_drainedX : wDrainedX.S0.mem = ⟨0, 0, 8, .retAddr⟩ :: drainedMem ∧
    wDrainedX.S1.mem = drainedMem := by decide +kernel
theorem mem_mretM : wMretM.S1.mem = [] ∧ wMretM.S2.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem mem_mretX : wMretX.S1.mem = [] ∧ wMretX.S2.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem mem_hdrSM : wHdrSM.S0.mem = hdrSMem mulT := by decide +kernel
theorem mem_hdrSX : wHdrSX.S0.mem = hdrSMem xorT := by decide +kernel

/-- The row's push's writes: table `T`'s count raised, the last chunk's length raised. -/
def rowMemOk (T : Tbl) (S : SState) : Prop :=
  ∀ i < 8, findWrite 0 (T.off + 32 + i) S.mem =
      some (.bin .add .W64 (.load 0 (T.off + 32) 8) (.lit 1), i) ∧
    findWrite 3 (16 + i) S.mem = some (.bin .add .W64 (.var 51) (.lit 1), i)

theorem mem_rowM : rowMemOk mulT wRowM.S0 := by unfold rowMemOk; decide +kernel
theorem mem_rowX : rowMemOk xorT wRowX.S0 := by unfold rowMemOk; decide +kernel

/-- RSP at the push's leaves: `R` at a cut, `R - 8` at a call, `R` at the allocation failure. -/
def pushRsp (mret0 drained1 mret1 pushed hdrS hdr0 row : SState) : Prop :=
  mret0.reg .rsp = some (.ptr 0 8) ∧ drained1.reg .rsp = some (.ptr 0 8) ∧
    mret1.reg .rsp = some (.ptr 0 8) ∧ pushed.reg .rsp = some (.ptr 0 8) ∧
    hdrS.reg .rsp = some (.ptr 0 8) ∧ hdr0.reg .rsp = some (.ptr 0 8) ∧
    row.reg .rsp = some (.ptr 0 8)

theorem rsp_pushM : pushRsp wMretM.S0 wDrainedM.S1 wMretM.S1 wPushedM.S0 wHdrSM.S0 wHdrM.S0
    wRowM.S0 := by unfold pushRsp; decide +kernel
theorem rsp_pushX : pushRsp wMretX.S0 wDrainedX.S1 wMretX.S1 wPushedX.S0 wHdrSX.S0 wHdrX.S0
    wRowX.S0 := by unfold pushRsp; decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
