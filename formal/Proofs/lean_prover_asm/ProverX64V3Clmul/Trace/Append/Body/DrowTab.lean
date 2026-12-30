module

public import ProverX64V3Clmul.Trace.Append.Body.DerefEntry
public import ProverX64V3Clmul.Trace.Append.Body.MulInline
public import ProverX64V3Clmul.Trace.Append.Deref
public import ProverX64V3Clmul.Trace.Append.Jump
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.DerefEntry
public meta import ProverX64V3Clmul.Trace.Append.Body.MulInline
public meta import ProverX64V3Clmul.Trace.Append.Deref
public meta import ProverX64V3Clmul.Trace.Append.Jump

/-!
# The tables of 24-byte rows after the `XOR` table: `MUL`, `DEREF`, `JUMP` (x86-64)

`RowSet::append` has the same code for the three tables but for the `RowSet`'s words (the header `H` = 32, 96, 128), the vtable and
the labels. `DrowTab` is a table's code as data: where each part starts in `code`, its directives and how its labels go. `DrowTab.Ok`
is what the proofs of a table's dispatch take of it: each part is `code`'s, and its walks are the `XOR` or the `MUL` table's with the
labels moved. `mulDT_ok`, `derefDT_ok` and `jumpDT_ok` prove it by the tables' own walks, run here and in the `MUL` table's modules.
The entry and the tasks' loop are not alike (`Tbl`'s cuts say how); `EntCode` and `LoopCode` take them.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **A table's dispatch in `code`, as data.** `t`, `T`: the table's constants. The parts, each with its first directive in `code`
and its directives: `oT` the entry and tasks' loop, `oR` the resize and copy (`T.seg`, with `T`'s cold parts at `oF`, `oV`, `oG`),
`oP` the job and `IN_TASK`'s test, `oI` the inline path (`segI` its entry alone), `oE` the dispatch's end (with its cold part at
`oE'`), `oD` the frees, `oN` the next table's entry. The labels: `lIn` the inline path's, `lEnd` the dispatch's end's; `fM` takes the
`MUL` table's labels to this table's, `fL` and `fE` the `XOR` table's, in the inline loop and in the dispatch's end. -/
structure DrowTab where
  t : Tbl
  T : Tab
  oT : Nat
  oR : Nat
  oF : Nat
  oV : Nat
  oG : Nat
  oP : Nat
  oI : Nat
  oE : Nat
  oE' : Nat
  oD : Nat
  oN : Nat
  segT : List Directive
  segP : List Directive
  segI : List Directive
  segL : List Directive
  segE : List Directive
  segE' : List Directive
  segD : List Directive
  fM : Label → Label
  fL : Label → Label
  fE : Label → Label
  lIn : Label
  lEnd : Label

/-- **What a table's dispatch proofs take of its code.** `inT` to `inD`, `at_`: the parts are `code`'s; `kJob` to `kNext`: how they
follow one another; `ent` to `drop`: the walks; `endT` to `endE`: the labels at the parts' joints. -/
structure DrowTab.Ok (D : DrowTab) : Prop where
  kind : D.t.kind = .drow
  nkec : D.t ≠ .kec
  rPart : D.t.rPart = .r14
  H : D.t.H = D.T.H
  cb : D.t.cb = 393216
  cbT : D.t.cb = D.T.cb
  inT : D.segT.IsInfixAt code D.oT
  inP : D.segP.IsInfixAt code D.oP
  inI : D.segI.IsInfixAt code D.oI
  inL : D.segL.IsInfixAt code D.oI
  inE : D.segE.IsInfixAt code D.oE
  inE' : D.segE'.IsInfixAt code D.oE'
  inD : D.segD.IsInfixAt code D.oD
  ne : D.segT ≠ [] ∧ D.segP ≠ [] ∧ D.segI ≠ [] ∧ D.segL ≠ [] ∧ D.segE ≠ [] ∧ D.segE' ≠ [] ∧ D.segD ≠ []
  at_ : ∀ [Host] {K : Nat}, Placed code K → D.T.At (K + D.oR) (K + D.oF) (K + D.oV) (K + D.oG)
  kJob : D.oR + 203 = D.oP
  kDrop : D.oE + 44 = D.oD + 2
  kNext : D.oD + 13 = D.oN
  ent : EntCode D.t D.segT
  loop : LoopCode D.t D.segT
  rsz : D.T.RszOk
  mal : MalOk D.T
  copy : D.T.CopyOk
  job : run D.T.seg (jumpTable D.T.seg) [214] 203 frS = run mulTab.seg (jumpTable mulTab.seg) [214] 203 frS
  pub : run D.segP (jumpTable D.segP) [24] 11 pubS =
    (run mulPubSeg (jumpTable mulPubSeg) [24] 11 pubS).map (List.map (Leaf.relabel D.fM))
  inl : run D.segI (jumpTable D.segI) [] 0 xinS =
    (run mulInSeg (jumpTable mulInSeg) [] 0 xinS).map (List.map (Leaf.relabel D.fM))
  xl : XLoopCode D.segL D.fL
  fix : XFixCode xFC D.segE D.segE' D.fE D.t.H
  drop : XDropCode D.segD
  endT : ∃ l, D.segT[D.t.iEnd]? = some (.label l) ∧ D.T.seg[0]? = some (.label l)
  inM : D.fM ".LRowSetAppend_172" = D.lIn
  endM : D.fM ".LRowSetAppend_203" = D.lEnd
  endL : D.fL ".LRowSetAppend_95" = D.lEnd
  inIL : D.segI[0]? = some (.label D.lIn)
  headL : D.segL[11]? = some (.label (D.fM ".LRowSetAppend_175"))
  endE : D.segE[0]? = some (.label D.lEnd)

namespace DrowTab.Ok
variable {D : DrowTab} [Host] {K : Nat}

theorem pT (O : D.Ok) (hp : Placed code K) : Placed D.segT (K + D.oT) := Placed.infix hp O.inT O.ne.1
theorem pP (O : D.Ok) (hp : Placed code K) : Placed D.segP (K + D.oP) := Placed.infix hp O.inP O.ne.2.1
theorem pI (O : D.Ok) (hp : Placed code K) : Placed D.segI (K + D.oI) := Placed.infix hp O.inI O.ne.2.2.1
theorem pL (O : D.Ok) (hp : Placed code K) : Placed D.segL (K + D.oI) := Placed.infix hp O.inL O.ne.2.2.2.1
theorem pE (O : D.Ok) (hp : Placed code K) : Placed D.segE (K + D.oE) := Placed.infix hp O.inE O.ne.2.2.2.2.1
theorem pE' (O : D.Ok) (hp : Placed code K) : Placed D.segE' (K + D.oE') := Placed.infix hp O.inE' O.ne.2.2.2.2.2.1
theorem pD (O : D.Ok) (hp : Placed code K) : Placed D.segD (K + D.oD) := Placed.infix hp O.inD O.ne.2.2.2.2.2.2

end DrowTab.Ok

/-! ## The `DEREF` and `JUMP` tables' directives -/

/-- The `JUMP` table's entry and tasks' loop, blocks 521 (`.LRowSetAppend_429`) to 531, and the resize's first block, 532. -/
def jumpTSeg : List Directive :=
  b521 ++ (b522 ++ (b523 ++ (b524 ++ (b525 ++ (b526 ++ (b527 ++ (b528 ++ (b529 ++ (b530 ++ (b531 ++ (b532)))))))))))

theorem jumpTSeg_in_code : jumpTSeg.IsInfixAt code b521Offset := by
  have h531 := isInfixAt_append_of' b531_in_code b531_next b532_in_code
  have h530 := isInfixAt_append_of' b530_in_code b530_next h531
  have h529 := isInfixAt_append_of' b529_in_code b529_next h530
  have h528 := isInfixAt_append_of' b528_in_code b528_next h529
  have h527 := isInfixAt_append_of' b527_in_code b527_next h528
  have h526 := isInfixAt_append_of' b526_in_code b526_next h527
  have h525 := isInfixAt_append_of' b525_in_code b525_next h526
  have h524 := isInfixAt_append_of' b524_in_code b524_next h525
  have h523 := isInfixAt_append_of' b523_in_code b523_next h524
  have h522 := isInfixAt_append_of' b522_in_code b522_next h523
  exact isInfixAt_append_of' b521_in_code b521_next h522

/-- The `DEREF` table's job and the head of its publication, blocks 436 to 440: the `MUL` table's 175 to 179. -/
def derefPubSeg : List Directive :=
  b436 ++ (b437 ++ (b438 ++ (b439 ++ (b440))))

theorem derefPubSeg_in_code : derefPubSeg.IsInfixAt code b436Offset := by
  have h439 := isInfixAt_append_of' b439_in_code b439_next b440_in_code
  have h438 := isInfixAt_append_of' b438_in_code b438_next h439
  have h437 := isInfixAt_append_of' b437_in_code b437_next h438
  exact isInfixAt_append_of' b436_in_code b436_next h437

/-- The `DEREF` table's inline path's entry, blocks 464 to 465: the `MUL` table's 203 to 204. -/
def derefInSeg : List Directive :=
  b464 ++ (b465)

theorem derefInSeg_in_code : derefInSeg.IsInfixAt code b464Offset := by
  exact isInfixAt_append_of' b464_in_code b464_next b465_in_code

/-- The `DEREF` table's inline path, blocks 464 to 473: the `MUL` table's 203 to 212. -/
def derefLoopSeg : List Directive :=
  b464 ++ (b465 ++ (b466 ++ (b467 ++ (b468 ++ (b469 ++ (b470 ++ (b471 ++ (b472 ++ (b473)))))))))

theorem derefLoopSeg_in_code : derefLoopSeg.IsInfixAt code b464Offset := by
  have h472 := isInfixAt_append_of' b472_in_code b472_next b473_in_code
  have h471 := isInfixAt_append_of' b471_in_code b471_next h472
  have h470 := isInfixAt_append_of' b470_in_code b470_next h471
  have h469 := isInfixAt_append_of' b469_in_code b469_next h470
  have h468 := isInfixAt_append_of' b468_in_code b468_next h469
  have h467 := isInfixAt_append_of' b467_in_code b467_next h468
  have h466 := isInfixAt_append_of' b466_in_code b466_next h467
  have h465 := isInfixAt_append_of' b465_in_code b465_next h466
  exact isInfixAt_append_of' b464_in_code b464_next h465

/-- The `DEREF` table's dispatch's end, blocks 511 to 517: the `MUL` table's 250 to 256. -/
def derefEndSeg : List Directive :=
  b511 ++ (b512 ++ (b513 ++ (b514 ++ (b515 ++ (b516 ++ (b517))))))

theorem derefEndSeg_in_code : derefEndSeg.IsInfixAt code b511Offset := by
  have h516 := isInfixAt_append_of' b516_in_code b516_next b517_in_code
  have h515 := isInfixAt_append_of' b515_in_code b515_next h516
  have h514 := isInfixAt_append_of' b514_in_code b514_next h515
  have h513 := isInfixAt_append_of' b513_in_code b513_next h514
  have h512 := isInfixAt_append_of' b512_in_code b512_next h513
  exact isInfixAt_append_of' b511_in_code b511_next h512

/-- The `DEREF` table's frees, with the next table's first block, blocks 517 to 521: the `MUL` table's 256 to 260. -/
def derefDropSeg : List Directive :=
  b517 ++ (b518 ++ (b519 ++ (b520 ++ (b521))))

theorem derefDropSeg_in_code : derefDropSeg.IsInfixAt code b517Offset := by
  have h520 := isInfixAt_append_of' b520_in_code b520_next b521_in_code
  have h519 := isInfixAt_append_of' b519_in_code b519_next h520
  have h518 := isInfixAt_append_of' b518_in_code b518_next h519
  exact isInfixAt_append_of' b517_in_code b517_next h518

/-- The cold part of the `DEREF` table's dispatch's end, blocks 612 and 613. -/
def derefColdSeg : List Directive :=
  b612 ++ (b613)

theorem derefColdSeg_in_code : derefColdSeg.IsInfixAt code b612Offset := by
  exact isInfixAt_append_of' b612_in_code b612_next b613_in_code

/-- The `DEREF` table's labels for the `MUL` table's: `216` on. -/
def derefOfMul (l : Label) : Label :=
  if l = ".LRowSetAppend_172" then ".LRowSetAppend_388"
  else if l = ".LRowSetAppend_175" then ".LRowSetAppend_391"
  else if l = ".LRowSetAppend_189" then ".LRowSetAppend_405"
  else if l = ".LRowSetAppend_190" then ".LRowSetAppend_406"
  else if l = ".LRowSetAppend_203" then ".LRowSetAppend_419"
  else l

/-- The `DEREF` table's labels for the `XOR` table's, in the inline path. -/
def derefRelabel (l : Label) : Label :=
  if l = ".LRowSetAppend_95" then ".LRowSetAppend_419"
  else if l = ".LRowSetAppend_649" then ".LRowSetAppend_658"
  else if l = ".LRowSetAppend_648" then ".LRowSetAppend_657"
  else if l = ".LRowSetAppend_647" then ".LRowSetAppend_656"
  else l

/-- The `DEREF` table's labels for the `XOR` table's, in the dispatch's end. -/
def derefFixRelabel (l : Label) : Label :=
  if l = ".LRowSetAppend_187" then ".LRowSetAppend_511"
  else if l = ".LRowSetAppend_98" then ".LRowSetAppend_422"
  else if l = ".LRowSetAppend_101" then ".LRowSetAppend_425"
  else l

/-- The `JUMP` table's job and the head of its publication, blocks 566 to 570: the `MUL` table's 175 to 179. -/
def jumpPubSeg : List Directive :=
  b566 ++ (b567 ++ (b568 ++ (b569 ++ (b570))))

theorem jumpPubSeg_in_code : jumpPubSeg.IsInfixAt code b566Offset := by
  have h569 := isInfixAt_append_of' b569_in_code b569_next b570_in_code
  have h568 := isInfixAt_append_of' b568_in_code b568_next h569
  have h567 := isInfixAt_append_of' b567_in_code b567_next h568
  exact isInfixAt_append_of' b566_in_code b566_next h567

/-- The `JUMP` table's inline path's entry, blocks 594 to 595: the `MUL` table's 203 to 204. -/
def jumpInSeg : List Directive :=
  b594 ++ (b595)

theorem jumpInSeg_in_code : jumpInSeg.IsInfixAt code b594Offset := by
  exact isInfixAt_append_of' b594_in_code b594_next b595_in_code

/-- The `JUMP` table's inline path, blocks 594 to 603: the `MUL` table's 203 to 212. -/
def jumpLoopSeg : List Directive :=
  b594 ++ (b595 ++ (b596 ++ (b597 ++ (b598 ++ (b599 ++ (b600 ++ (b601 ++ (b602 ++ (b603)))))))))

theorem jumpLoopSeg_in_code : jumpLoopSeg.IsInfixAt code b594Offset := by
  have h602 := isInfixAt_append_of' b602_in_code b602_next b603_in_code
  have h601 := isInfixAt_append_of' b601_in_code b601_next h602
  have h600 := isInfixAt_append_of' b600_in_code b600_next h601
  have h599 := isInfixAt_append_of' b599_in_code b599_next h600
  have h598 := isInfixAt_append_of' b598_in_code b598_next h599
  have h597 := isInfixAt_append_of' b597_in_code b597_next h598
  have h596 := isInfixAt_append_of' b596_in_code b596_next h597
  have h595 := isInfixAt_append_of' b595_in_code b595_next h596
  exact isInfixAt_append_of' b594_in_code b594_next h595

/-- The `JUMP` table's dispatch's end, blocks 641 to 647: the `MUL` table's 250 to 256. -/
def jumpEndSeg : List Directive :=
  b641 ++ (b642 ++ (b643 ++ (b644 ++ (b645 ++ (b646 ++ (b647))))))

theorem jumpEndSeg_in_code : jumpEndSeg.IsInfixAt code b641Offset := by
  have h646 := isInfixAt_append_of' b646_in_code b646_next b647_in_code
  have h645 := isInfixAt_append_of' b645_in_code b645_next h646
  have h644 := isInfixAt_append_of' b644_in_code b644_next h645
  have h643 := isInfixAt_append_of' b643_in_code b643_next h644
  have h642 := isInfixAt_append_of' b642_in_code b642_next h643
  exact isInfixAt_append_of' b641_in_code b641_next h642

/-- The `JUMP` table's frees, with the next table's first block, blocks 647 to 651: the `MUL` table's 256 to 260. -/
def jumpDropSeg : List Directive :=
  b647 ++ (b648 ++ (b649 ++ (b650 ++ (b651))))

theorem jumpDropSeg_in_code : jumpDropSeg.IsInfixAt code b647Offset := by
  have h650 := isInfixAt_append_of' b650_in_code b650_next b651_in_code
  have h649 := isInfixAt_append_of' b649_in_code b649_next h650
  have h648 := isInfixAt_append_of' b648_in_code b648_next h649
  exact isInfixAt_append_of' b647_in_code b647_next h648

/-- The cold part of the `JUMP` table's dispatch's end, blocks 744 and 745. -/
def jumpColdSeg : List Directive :=
  b744 ++ (b745)

theorem jumpColdSeg_in_code : jumpColdSeg.IsInfixAt code b744Offset := by
  exact isInfixAt_append_of' b744_in_code b744_next b745_in_code

/-- The `JUMP` table's labels for the `MUL` table's: `324` on. -/
def jumpOfMul (l : Label) : Label :=
  if l = ".LRowSetAppend_172" then ".LRowSetAppend_496"
  else if l = ".LRowSetAppend_175" then ".LRowSetAppend_499"
  else if l = ".LRowSetAppend_189" then ".LRowSetAppend_513"
  else if l = ".LRowSetAppend_190" then ".LRowSetAppend_514"
  else if l = ".LRowSetAppend_203" then ".LRowSetAppend_527"
  else l

/-- The `JUMP` table's labels for the `XOR` table's, in the inline path. -/
def jumpRelabel (l : Label) : Label :=
  if l = ".LRowSetAppend_95" then ".LRowSetAppend_527"
  else if l = ".LRowSetAppend_649" then ".LRowSetAppend_661"
  else if l = ".LRowSetAppend_648" then ".LRowSetAppend_660"
  else if l = ".LRowSetAppend_647" then ".LRowSetAppend_659"
  else l

/-- The `JUMP` table's labels for the `XOR` table's, in the dispatch's end. -/
def jumpFixRelabel (l : Label) : Label :=
  if l = ".LRowSetAppend_187" then ".LRowSetAppend_618"
  else if l = ".LRowSetAppend_98" then ".LRowSetAppend_530"
  else if l = ".LRowSetAppend_101" then ".LRowSetAppend_533"
  else l

/-- The `MUL` table. -/
abbrev mulDT : DrowTab where
  t := .mul
  T := mulTab
  oT := b129Offset
  oR := b141Offset
  oF := b848Offset
  oV := b227Offset
  oG := b861Offset
  oP := b175Offset
  oI := b203Offset
  oE := b250Offset
  oE' := b352Offset
  oD := b256Offset
  oN := b260Offset
  segT := mulTSeg
  segP := mulPubSeg
  segI := mulInSeg
  segL := mulLoopSeg
  segE := mulEndSeg
  segE' := mul295Seg
  segD := mulDropSeg
  fM := id
  fL := mulRelabel
  fE := mulFixRelabel
  lIn := ".LRowSetAppend_172"
  lEnd := ".LRowSetAppend_203"

/-- The `DEREF` table. -/
abbrev derefDT : DrowTab where
  t := .deref
  T := derefTab
  oT := b391Offset
  oR := b402Offset
  oF := b852Offset
  oV := b488Offset
  oG := b865Offset
  oP := b436Offset
  oI := b464Offset
  oE := b511Offset
  oE' := b612Offset
  oD := b517Offset
  oN := b521Offset
  segT := derefTSeg
  segP := derefPubSeg
  segI := derefInSeg
  segL := derefLoopSeg
  segE := derefEndSeg
  segE' := derefColdSeg
  segD := derefDropSeg
  fM := derefOfMul
  fL := derefRelabel
  fE := derefFixRelabel
  lIn := ".LRowSetAppend_388"
  lEnd := ".LRowSetAppend_419"

/-- The `JUMP` table. -/
abbrev jumpDT : DrowTab where
  t := .jump
  T := jumpTab
  oT := b521Offset
  oR := b532Offset
  oF := b854Offset
  oV := b618Offset
  oG := b867Offset
  oP := b566Offset
  oI := b594Offset
  oE := b641Offset
  oE' := b744Offset
  oD := b647Offset
  oN := b651Offset
  segT := jumpTSeg
  segP := jumpPubSeg
  segI := jumpInSeg
  segL := jumpLoopSeg
  segE := jumpEndSeg
  segE' := jumpColdSeg
  segD := jumpDropSeg
  fM := jumpOfMul
  fL := jumpRelabel
  fE := jumpFixRelabel
  lIn := ".LRowSetAppend_496"
  lEnd := ".LRowSetAppend_527"

end

/-! ## The walks -/

set_option Elab.async false

sym_walk dtMPub := run mulPubSeg (jumpTable mulPubSeg) [24] 11 pubS
sym_walk dtMIn := run mulInSeg (jumpTable mulInSeg) [] 0 xinS
sym_walk dtMJob := run mulTab.seg (jumpTable mulTab.seg) [214] 203 frS
sym_walk dtXHead := run xLoopSeg (jumpTable xLoopSeg) xCuts 11 xHeadS
sym_walk dtXRow := run xLoopSeg (jumpTable xLoopSeg) xCuts 32 xRowS
sym_walk dtXNext := run xLoopSeg (jumpTable xLoopSeg) xCuts 7 xNextS
sym_walk dtX95 := run xEndSeg (jumpTable xEndSeg) xECuts 0 x95S
sym_walk dtX98 := run xEndSeg (jumpTable xEndSeg) xECuts 16 x98S
sym_walk dtX100 := run xEndSeg (jumpTable xEndSeg) xECuts 34 x100S
sym_walk dtX187 := run x187Seg (jumpTable x187Seg) [] 0 x187S
sym_walk dtX44 := run xDropSeg (jumpTable xDropSeg) [7, 13] 2 xdS
sym_walk dtX103 := run xDropSeg (jumpTable xDropSeg) [13] 7 xdS

sym_walk dtJEnt := run jumpTSeg (jumpTable jumpTSeg) Tbl.jump.cutsT 0 (entS .jump)
sym_walk dtJOut := run jumpTSeg (jumpTable jumpTSeg) Tbl.jump.cutsT Tbl.jump.iOut Tbl.jump.outS
sym_walk dtJHead := run jumpTSeg (jumpTable jumpTSeg) Tbl.jump.cutsT Tbl.jump.iHead frameS
sym_walk dtJPost := run jumpTSeg (jumpTable jumpTSeg) Tbl.jump.cutsT Tbl.jump.iPost frameS
sym_walk dtJBody := run jumpTSeg (jumpTable jumpTSeg) Tbl.jump.cutsT Tbl.jump.iBody Tbl.jump.bodyS

sym_walk dtDePub := run derefPubSeg (jumpTable derefPubSeg) [24] 11 pubS
sym_walk dtDeIn := run derefInSeg (jumpTable derefInSeg) [] 0 xinS
sym_walk dtDeJob := run derefTab.seg (jumpTable derefTab.seg) [214] 203 frS
sym_walk dtDeLHead := run derefLoopSeg (jumpTable derefLoopSeg) xCuts 11 xHeadS
sym_walk dtDeLRow := run derefLoopSeg (jumpTable derefLoopSeg) xCuts 32 xRowS
sym_walk dtDeLNext := run derefLoopSeg (jumpTable derefLoopSeg) xCuts 7 xNextS
sym_walk dtDeE95 := run derefEndSeg (jumpTable derefEndSeg) xECuts 0 (x95SH 96)
sym_walk dtDeE98 := run derefEndSeg (jumpTable derefEndSeg) xECuts 16 x98S
sym_walk dtDeE100 := run derefEndSeg (jumpTable derefEndSeg) xECuts 34 x100S
sym_walk dtDeE101 := run derefEndSeg (jumpTable derefEndSeg) [44] 42 (x101SH 96)
sym_walk dtDeE187 := run derefColdSeg (jumpTable derefColdSeg) [] 0 x187S
sym_walk dtDeD44 := run derefDropSeg (jumpTable derefDropSeg) [7, 13] 2 xdS
sym_walk dtDeD103 := run derefDropSeg (jumpTable derefDropSeg) [13] 7 xdS

sym_walk dtJuPub := run jumpPubSeg (jumpTable jumpPubSeg) [24] 11 pubS
sym_walk dtJuIn := run jumpInSeg (jumpTable jumpInSeg) [] 0 xinS
sym_walk dtJuJob := run jumpTab.seg (jumpTable jumpTab.seg) [214] 203 frS
sym_walk dtJuLHead := run jumpLoopSeg (jumpTable jumpLoopSeg) xCuts 11 xHeadS
sym_walk dtJuLRow := run jumpLoopSeg (jumpTable jumpLoopSeg) xCuts 32 xRowS
sym_walk dtJuLNext := run jumpLoopSeg (jumpTable jumpLoopSeg) xCuts 7 xNextS
sym_walk dtJuE95 := run jumpEndSeg (jumpTable jumpEndSeg) xECuts 0 (x95SH 128)
sym_walk dtJuE98 := run jumpEndSeg (jumpTable jumpEndSeg) xECuts 16 x98S
sym_walk dtJuE100 := run jumpEndSeg (jumpTable jumpEndSeg) xECuts 34 x100S
sym_walk dtJuE101 := run jumpEndSeg (jumpTable jumpEndSeg) [44] 42 (x101SH 128)
sym_walk dtJuE187 := run jumpColdSeg (jumpTable jumpColdSeg) [] 0 x187S
sym_walk dtJuD44 := run jumpDropSeg (jumpTable jumpDropSeg) [7, 13] 2 xdS
sym_walk dtJuD103 := run jumpDropSeg (jumpTable jumpDropSeg) [13] 7 xdS

/-- Two walks' ends, the labels moved, compared field by field. -/
local macro "same_walk" : tactic => `(tactic| ((repeat' apply And.intro) <;> first | rfl | decide))

/-- Each fact of a walk's end by `rfl` or by `decide`. -/
local macro "leaf_facts" : tactic => `(tactic| ((repeat' apply And.intro) <;> first | rfl | decide))

/-- The `DEREF` table's leaves after `malloc`. -/
theorem derefPostLeaves : ∀ lf ∈ malPostL derefTab, PostLeafOk derefTab 26 55 lf := by
  intro lf hlf
  simp only [malPostL, List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl <;>
    dsimp only [Leaf.withAl, Leaf.withStop, malPostB.L0, malPostB.L1, malPostB.L2, malPostB.L3]
  · post_fail
  · post_next
  · post_last
  · post_dead

/-- The `JUMP` table's leaves after `malloc`. -/
theorem jumpPostLeaves : ∀ lf ∈ malPostL jumpTab, PostLeafOk jumpTab 26 55 lf := by
  intro lf hlf
  simp only [malPostL, List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl <;>
    dsimp only [Leaf.withAl, Leaf.withStop, malPostB.L0, malPostB.L1, malPostB.L2, malPostB.L3]
  · post_fail
  · post_next
  · post_last
  · post_dead

public section

theorem jump_entCode : EntCode .jump jumpTSeg := ⟨⟨_, _, dtJEnt, by leaf_facts⟩⟩

theorem jump_loopCode : LoopCode .jump jumpTSeg where
  out := ⟨_, _, _, dtJOut, by leaf_facts⟩
  head := ⟨_, _, dtJHead, by leaf_facts⟩
  post := ⟨_, dtJPost, by leaf_facts⟩
  body := ⟨_, _, _, dtJBody, by leaf_facts⟩

theorem derefMalOk : MalOk derefTab := ⟨fun L hL ↦ by rw [List.mem_singleton.mp hL]; decide +kernel, derefPostLeaves⟩

/-- **The `DEREF` table's inline loop is the `XOR` table's**, its labels moved by `derefRelabel`. -/
theorem derefLoopCode : XLoopCode derefLoopSeg derefRelabel :=
  ⟨dtDeLHead.trans (by rw [dtXHead]; simp [Leaf.relabel, stopRelabel, derefRelabel]; same_walk),
    dtDeLRow.trans (by rw [dtXRow]; simp [Leaf.relabel, stopRelabel, derefRelabel]; same_walk),
    dtDeLNext.trans (by rw [dtXNext]; simp [Leaf.relabel, stopRelabel, derefRelabel]; same_walk)⟩

/-- **The `DEREF` table's dispatch's end is the `XOR` table's code**, its header `96` above the `RowSet`. -/
theorem derefFixCode : XFixCode xFC derefEndSeg derefColdSeg derefFixRelabel 96 := by
  refine ⟨dtDeE95.trans ?_, dtDeE98.trans ?_, dtDeE100.trans ?_, dtDeE101.trans rfl, dtDeE187.trans ?_, ?_, ?_, ?_⟩
  · rw [dtX95]; simp [Leaf.adapt, stopRelabel, derefFixRelabel]; same_walk
  · rw [dtX98]; simp [Leaf.relabel, stopRelabel]; same_walk
  · rw [dtX100]; simp [Leaf.relabel, stopRelabel]; same_walk
  · rw [dtX187]; simp [Leaf.relabel, stopRelabel, derefFixRelabel]; same_walk
  · simp [derefFixRelabel]; rfl
  · simp [derefFixRelabel]; rfl
  · simp [derefFixRelabel]; rfl

/-- **The `DEREF` table's frees are the `XOR` table's code** from the two tests. -/
theorem derefDropCode : XDropCode derefDropSeg :=
  ⟨by rw [dtDeD44, dtX44]; simp only [Option.some.injEq, List.cons.injEq, and_true]; same_walk,
    by rw [dtDeD103, dtX103]; simp only [Option.some.injEq, List.cons.injEq, and_true]; same_walk⟩

theorem jumpMalOk : MalOk jumpTab := ⟨fun L hL ↦ by rw [List.mem_singleton.mp hL]; decide +kernel, jumpPostLeaves⟩

/-- **The `JUMP` table's inline loop is the `XOR` table's**, its labels moved by `jumpRelabel`. -/
theorem jumpLoopCode : XLoopCode jumpLoopSeg jumpRelabel :=
  ⟨dtJuLHead.trans (by rw [dtXHead]; simp [Leaf.relabel, stopRelabel, jumpRelabel]; same_walk),
    dtJuLRow.trans (by rw [dtXRow]; simp [Leaf.relabel, stopRelabel, jumpRelabel]; same_walk),
    dtJuLNext.trans (by rw [dtXNext]; simp [Leaf.relabel, stopRelabel, jumpRelabel]; same_walk)⟩

/-- **The `JUMP` table's dispatch's end is the `XOR` table's code**, its header `128` above the `RowSet`. -/
theorem jumpFixCode : XFixCode xFC jumpEndSeg jumpColdSeg jumpFixRelabel 128 := by
  refine ⟨dtJuE95.trans ?_, dtJuE98.trans ?_, dtJuE100.trans ?_, dtJuE101.trans rfl, dtJuE187.trans ?_, ?_, ?_, ?_⟩
  · rw [dtX95]; simp [Leaf.adapt, stopRelabel, jumpFixRelabel]; same_walk
  · rw [dtX98]; simp [Leaf.relabel, stopRelabel]; same_walk
  · rw [dtX100]; simp [Leaf.relabel, stopRelabel]; same_walk
  · rw [dtX187]; simp [Leaf.relabel, stopRelabel, jumpFixRelabel]; same_walk
  · simp [jumpFixRelabel]; rfl
  · simp [jumpFixRelabel]; rfl
  · simp [jumpFixRelabel]; rfl

/-- **The `JUMP` table's frees are the `XOR` table's code** from the two tests. -/
theorem jumpDropCode : XDropCode jumpDropSeg :=
  ⟨by rw [dtJuD44, dtX44]; simp only [Option.some.injEq, List.cons.injEq, and_true]; same_walk,
    by rw [dtJuD103, dtX103]; simp only [Option.some.injEq, List.cons.injEq, and_true]; same_walk⟩

/-- **The `MUL` table's code meets `DrowTab.Ok`.** -/
theorem mulDT_ok : mulDT.Ok where
  kind := rfl
  nkec := by decide
  rPart := rfl
  H := rfl
  cb := rfl
  cbT := rfl
  inT := mulTSeg_in_code
  inP := mulPubSeg_in_code
  inI := mulInSeg_in_code
  inL := mulLoopSeg_in_code
  inE := mulEndSeg_in_code
  inE' := mul295Seg_in_code
  inD := mulDropSeg_in_code
  ne := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact List.cons_ne_nil _ _
  at_ := mulTab_at
  kJob := rfl
  kDrop := rfl
  kNext := rfl
  ent := mul_entCode
  loop := mul_loopCode
  rsz := mulTab_rszOk
  mal := mulMalOk
  copy := mulTab_copyOk
  job := rfl
  pub := mulPub_walk
  inl := mulIn_walk
  xl := mulLoopCode
  fix := mulFixCode
  drop := mulDropCode
  endT := ⟨_, rfl, rfl⟩
  inM := rfl
  endM := rfl
  endL := mulRelabel_end
  inIL := rfl
  headL := rfl
  endE := rfl

/-- **The `DEREF` table's code meets `DrowTab.Ok`.** -/
theorem derefDT_ok : derefDT.Ok where
  kind := rfl
  nkec := by decide
  rPart := rfl
  H := rfl
  cb := rfl
  cbT := rfl
  inT := derefTSeg_in_code
  inP := derefPubSeg_in_code
  inI := derefInSeg_in_code
  inL := derefLoopSeg_in_code
  inE := derefEndSeg_in_code
  inE' := derefColdSeg_in_code
  inD := derefDropSeg_in_code
  ne := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact List.cons_ne_nil _ _
  at_ := derefTab_at
  kJob := rfl
  kDrop := rfl
  kNext := rfl
  ent := deref_entCode
  loop := deref_loopCode
  rsz := derefTab_rszOk
  mal := derefMalOk
  copy := derefTab_copyOk
  job := dtDeJob.trans (by rw [dtMJob]; rfl)
  pub := dtDePub.trans (by rw [dtMPub]; simp [Leaf.relabel, stopRelabel, derefOfMul]; same_walk)
  inl := dtDeIn.trans (by rw [dtMIn]; simp [Leaf.relabel, stopRelabel, derefOfMul]; same_walk)
  xl := derefLoopCode
  fix := derefFixCode
  drop := derefDropCode
  endT := ⟨_, rfl, rfl⟩
  inM := by simp [derefOfMul]
  endM := by simp [derefOfMul]
  endL := by simp [derefRelabel]
  inIL := rfl
  headL := by simp [derefOfMul]; rfl
  endE := rfl

/-- **The `JUMP` table's code meets `DrowTab.Ok`.** -/
theorem jumpDT_ok : jumpDT.Ok where
  kind := rfl
  nkec := by decide
  rPart := rfl
  H := rfl
  cb := rfl
  cbT := rfl
  inT := jumpTSeg_in_code
  inP := jumpPubSeg_in_code
  inI := jumpInSeg_in_code
  inL := jumpLoopSeg_in_code
  inE := jumpEndSeg_in_code
  inE' := jumpColdSeg_in_code
  inD := jumpDropSeg_in_code
  ne := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact List.cons_ne_nil _ _
  at_ := jumpTab_at
  kJob := rfl
  kDrop := rfl
  kNext := rfl
  ent := jump_entCode
  loop := jump_loopCode
  rsz := jumpTab_rszOk
  mal := jumpMalOk
  copy := jumpTab_copyOk
  job := dtJuJob.trans (by rw [dtMJob]; rfl)
  pub := dtJuPub.trans (by rw [dtMPub]; simp [Leaf.relabel, stopRelabel, jumpOfMul]; same_walk)
  inl := dtJuIn.trans (by rw [dtMIn]; simp [Leaf.relabel, stopRelabel, jumpOfMul]; same_walk)
  xl := jumpLoopCode
  fix := jumpFixCode
  drop := jumpDropCode
  endT := ⟨_, rfl, rfl⟩
  inM := by simp [jumpOfMul]
  endM := by simp [jumpOfMul]
  endL := by simp [jumpRelabel]
  inIL := rfl
  headL := by simp [jumpOfMul]; rfl
  endE := rfl

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mulDT_ok
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.derefDT_ok
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.jumpDT_ok
