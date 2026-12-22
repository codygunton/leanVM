module

public import ProverX64V3Clmul.Trace.Append.Tbl
public import ProverX64V3Clmul.Runtime.Publish

/-!
# The tables' publications, by table (x86-64)

After its chunks' pointers, a table's dispatch hands its job to the pool (`Publish.lean`). The
`MUL`, `SET`, `DEREF` and `JUMP` tables' publications (`Tbl.PubStd`) are one code but for the job's
task count, which the `SET` table keeps in the frame word at `F + 24` and the others in R15
(`Tbl.nReg`), the frame word that keeps the dispatch lock's address (`Tbl.lockSlot`: `F + 160` for
`SET`, `F + 24` for the others), the closure's vtable (`Tbl.vtLabel`), the row layout (`Tbl.kind`)
and the labels. Their wake loops are one code.

This module holds each table's publication segment (`Tbl.pseg`) and wake loop (`Tbl.wseg`), their
directives and labels, and the walks' start states.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-! ## The segments -/

/-- The `MUL` table's publication, blocks 175 to 185. -/
def mulPSeg : List Directive :=
  b175 ++ (b176 ++ (b177 ++ (b178 ++ (b179 ++ (b180 ++ (b181 ++ (b182 ++ (b183 ++ (b184 ++ b185)))))))))

theorem mulPSeg_in_code : mulPSeg.IsInfixAt code b175Offset := by
  have h185 : b185.IsInfixAt code b185Offset := b185_in_code
  have h184 := isInfixAt_append_of' b184_in_code b184_next h185
  have h183 := isInfixAt_append_of' b183_in_code b183_next h184
  have h182 := isInfixAt_append_of' b182_in_code b182_next h183
  have h181 := isInfixAt_append_of' b181_in_code b181_next h182
  have h180 := isInfixAt_append_of' b180_in_code b180_next h181
  have h179 := isInfixAt_append_of' b179_in_code b179_next h180
  have h178 := isInfixAt_append_of' b178_in_code b178_next h179
  have h177 := isInfixAt_append_of' b177_in_code b177_next h178
  have h176 := isInfixAt_append_of' b176_in_code b176_next h177
  have h175 := isInfixAt_append_of' b175_in_code b175_next h176
  exact h175

/-- The `SET` table's publication, blocks 305 to 315. -/
def setPSeg : List Directive :=
  b305 ++ (b306 ++ (b307 ++ (b308 ++ (b309 ++ (b310 ++ (b311 ++ (b312 ++ (b313 ++ (b314 ++ b315)))))))))

theorem setPSeg_in_code : setPSeg.IsInfixAt code b305Offset := by
  have h315 : b315.IsInfixAt code b315Offset := b315_in_code
  have h314 := isInfixAt_append_of' b314_in_code b314_next h315
  have h313 := isInfixAt_append_of' b313_in_code b313_next h314
  have h312 := isInfixAt_append_of' b312_in_code b312_next h313
  have h311 := isInfixAt_append_of' b311_in_code b311_next h312
  have h310 := isInfixAt_append_of' b310_in_code b310_next h311
  have h309 := isInfixAt_append_of' b309_in_code b309_next h310
  have h308 := isInfixAt_append_of' b308_in_code b308_next h309
  have h307 := isInfixAt_append_of' b307_in_code b307_next h308
  have h306 := isInfixAt_append_of' b306_in_code b306_next h307
  have h305 := isInfixAt_append_of' b305_in_code b305_next h306
  exact h305

/-- The `DEREF` table's publication, blocks 436 to 446. -/
def derefPSeg : List Directive :=
  b436 ++ (b437 ++ (b438 ++ (b439 ++ (b440 ++ (b441 ++ (b442 ++ (b443 ++ (b444 ++ (b445 ++ b446)))))))))

theorem derefPSeg_in_code : derefPSeg.IsInfixAt code b436Offset := by
  have h446 : b446.IsInfixAt code b446Offset := b446_in_code
  have h445 := isInfixAt_append_of' b445_in_code b445_next h446
  have h444 := isInfixAt_append_of' b444_in_code b444_next h445
  have h443 := isInfixAt_append_of' b443_in_code b443_next h444
  have h442 := isInfixAt_append_of' b442_in_code b442_next h443
  have h441 := isInfixAt_append_of' b441_in_code b441_next h442
  have h440 := isInfixAt_append_of' b440_in_code b440_next h441
  have h439 := isInfixAt_append_of' b439_in_code b439_next h440
  have h438 := isInfixAt_append_of' b438_in_code b438_next h439
  have h437 := isInfixAt_append_of' b437_in_code b437_next h438
  have h436 := isInfixAt_append_of' b436_in_code b436_next h437
  exact h436

/-- The `JUMP` table's publication, blocks 566 to 576. -/
def jumpPSeg : List Directive :=
  b566 ++ (b567 ++ (b568 ++ (b569 ++ (b570 ++ (b571 ++ (b572 ++ (b573 ++ (b574 ++ (b575 ++ b576)))))))))

theorem jumpPSeg_in_code : jumpPSeg.IsInfixAt code b566Offset := by
  have h576 : b576.IsInfixAt code b576Offset := b576_in_code
  have h575 := isInfixAt_append_of' b575_in_code b575_next h576
  have h574 := isInfixAt_append_of' b574_in_code b574_next h575
  have h573 := isInfixAt_append_of' b573_in_code b573_next h574
  have h572 := isInfixAt_append_of' b572_in_code b572_next h573
  have h571 := isInfixAt_append_of' b571_in_code b571_next h572
  have h570 := isInfixAt_append_of' b570_in_code b570_next h571
  have h569 := isInfixAt_append_of' b569_in_code b569_next h570
  have h568 := isInfixAt_append_of' b568_in_code b568_next h569
  have h567 := isInfixAt_append_of' b567_in_code b567_next h568
  have h566 := isInfixAt_append_of' b566_in_code b566_next h567
  exact h566

/-- The `MUL` table's wake loop, blocks 213 to 220. -/
def mulWSeg : List Directive :=
  b213 ++ (b214 ++ (b215 ++ (b216 ++ (b217 ++ (b218 ++ (b219 ++ b220))))))

theorem mulWSeg_in_code : mulWSeg.IsInfixAt code b213Offset := by
  have h220 : b220.IsInfixAt code b220Offset := b220_in_code
  have h219 := isInfixAt_append_of' b219_in_code b219_next h220
  have h218 := isInfixAt_append_of' b218_in_code b218_next h219
  have h217 := isInfixAt_append_of' b217_in_code b217_next h218
  have h216 := isInfixAt_append_of' b216_in_code b216_next h217
  have h215 := isInfixAt_append_of' b215_in_code b215_next h216
  have h214 := isInfixAt_append_of' b214_in_code b214_next h215
  have h213 := isInfixAt_append_of' b213_in_code b213_next h214
  exact h213

/-- The `SET` table's wake loop, blocks 344 to 351. -/
def setWSeg : List Directive :=
  b344 ++ (b345 ++ (b346 ++ (b347 ++ (b348 ++ (b349 ++ (b350 ++ b351))))))

theorem setWSeg_in_code : setWSeg.IsInfixAt code b344Offset := by
  have h351 : b351.IsInfixAt code b351Offset := b351_in_code
  have h350 := isInfixAt_append_of' b350_in_code b350_next h351
  have h349 := isInfixAt_append_of' b349_in_code b349_next h350
  have h348 := isInfixAt_append_of' b348_in_code b348_next h349
  have h347 := isInfixAt_append_of' b347_in_code b347_next h348
  have h346 := isInfixAt_append_of' b346_in_code b346_next h347
  have h345 := isInfixAt_append_of' b345_in_code b345_next h346
  have h344 := isInfixAt_append_of' b344_in_code b344_next h345
  exact h344

/-- The `DEREF` table's wake loop, blocks 474 to 481. -/
def derefWSeg : List Directive :=
  b474 ++ (b475 ++ (b476 ++ (b477 ++ (b478 ++ (b479 ++ (b480 ++ b481))))))

theorem derefWSeg_in_code : derefWSeg.IsInfixAt code b474Offset := by
  have h481 : b481.IsInfixAt code b481Offset := b481_in_code
  have h480 := isInfixAt_append_of' b480_in_code b480_next h481
  have h479 := isInfixAt_append_of' b479_in_code b479_next h480
  have h478 := isInfixAt_append_of' b478_in_code b478_next h479
  have h477 := isInfixAt_append_of' b477_in_code b477_next h478
  have h476 := isInfixAt_append_of' b476_in_code b476_next h477
  have h475 := isInfixAt_append_of' b475_in_code b475_next h476
  have h474 := isInfixAt_append_of' b474_in_code b474_next h475
  exact h474

/-- The `JUMP` table's wake loop, blocks 604 to 611. -/
def jumpWSeg : List Directive :=
  b604 ++ (b605 ++ (b606 ++ (b607 ++ (b608 ++ (b609 ++ (b610 ++ b611))))))

theorem jumpWSeg_in_code : jumpWSeg.IsInfixAt code b604Offset := by
  have h611 : b611.IsInfixAt code b611Offset := b611_in_code
  have h610 := isInfixAt_append_of' b610_in_code b610_next h611
  have h609 := isInfixAt_append_of' b609_in_code b609_next h610
  have h608 := isInfixAt_append_of' b608_in_code b608_next h609
  have h607 := isInfixAt_append_of' b607_in_code b607_next h608
  have h606 := isInfixAt_append_of' b606_in_code b606_next h607
  have h605 := isInfixAt_append_of' b605_in_code b605_next h606
  have h604 := isInfixAt_append_of' b604_in_code b604_next h605
  exact h604

namespace Tbl

/-- The tables whose publication is the `SET` table's code, up to the task count's and the lock's
places (`MUL`, `SET`, `DEREF`, `JUMP`). -/
def PubStd (t : Tbl) : Prop := t = .mul ∨ t = .set ∨ t = .deref ∨ t = .jump

instance (t : Tbl) : Decidable t.PubStd := inferInstanceAs (Decidable (_ ∨ _))

/-- The publication's segment (`XOR`'s and `KECCAK`'s: none). -/
def pseg : Tbl → List Directive
  | mul => mulPSeg | set => setPSeg | deref => derefPSeg | jump => jumpPSeg | _ => []

/-- The publication's place in the function. -/
def pOff : Tbl → Nat
  | mul => b175Offset | set => b305Offset | deref => b436Offset | jump => b566Offset | _ => 0

/-- The wake loop's segment. -/
def wseg : Tbl → List Directive
  | mul => mulWSeg | set => setWSeg | deref => derefWSeg | jump => jumpWSeg | _ => []

/-- The wake loop's place in the function. -/
def wOff : Tbl → Nat
  | mul => b213Offset | set => b344Offset | deref => b474Offset | jump => b604Offset | _ => 0

theorem pseg_in_code : ∀ t : Tbl, t.PubStd → t.pseg.IsInfixAt code t.pOff
  | mul, _ => mulPSeg_in_code | set, _ => setPSeg_in_code | deref, _ => derefPSeg_in_code
  | jump, _ => jumpPSeg_in_code | xor, h | kec, h => by simp [PubStd] at h

theorem wseg_in_code : ∀ t : Tbl, t.PubStd → t.wseg.IsInfixAt code t.wOff
  | mul, _ => mulWSeg_in_code | set, _ => setWSeg_in_code | deref, _ => derefWSeg_in_code
  | jump, _ => jumpWSeg_in_code | xor, h | kec, h => by simp [PubStd] at h

theorem pseg_ne_nil : ∀ t : Tbl, t.PubStd → t.pseg ≠ []
  | mul, _ => append_ne_nil (ne_nil_of_length b175_length (by decide))
  | set, _ => append_ne_nil (ne_nil_of_length b305_length (by decide))
  | deref, _ => append_ne_nil (ne_nil_of_length b436_length (by decide))
  | jump, _ => append_ne_nil (ne_nil_of_length b566_length (by decide))
  | xor, h | kec, h => by simp [PubStd] at h

theorem wseg_ne_nil : ∀ t : Tbl, t.PubStd → t.wseg ≠ []
  | mul, _ => append_ne_nil (ne_nil_of_length b213_length (by decide))
  | set, _ => append_ne_nil (ne_nil_of_length b344_length (by decide))
  | deref, _ => append_ne_nil (ne_nil_of_length b474_length (by decide))
  | jump, _ => append_ne_nil (ne_nil_of_length b604_length (by decide))
  | xor, h | kec, h => by simp [PubStd] at h

/-- **The publication's segment, placed.** -/
theorem pseg_placed [Host] {t : Tbl} (ht : t.PubStd) {K : Nat} (hp : Placed code K) :
    Placed t.pseg (K + t.pOff) :=
  Placed.infix hp (t.pseg_in_code ht) (t.pseg_ne_nil ht)

/-- **The wake loop's segment, placed.** -/
theorem wseg_placed [Host] {t : Tbl} (ht : t.PubStd) {K : Nat} (hp : Placed code K) :
    Placed t.wseg (K + t.wOff) :=
  Placed.infix hp (t.wseg_in_code ht) (t.wseg_ne_nil ht)

/-! ## The directives, labels and places -/

/-- `POOL`'s read, the publication's cut. -/
def pPool : Tbl → Nat
  | set => 25 | _ => 24

/-- `drain`'s call's block (`.LBB507_264` for `SET`), the publication's cut. -/
def pCall : Tbl → Nat
  | set => 63 | _ => 61

/-- After `drain`'s call: its return address. -/
def pRet (t : Tbl) : Nat := t.pCall + 5

/-- The publication's cuts. -/
def cutsP (t : Tbl) : List Nat := [t.pPool, t.pCall]

/-- The inline path, fewer than two tasks or threads (`.LBB507_280` for `SET`). -/
def lInline : Tbl → Label
  | xor => ".LRowSetAppend_66" | mul => ".LRowSetAppend_172" | set => ".LRowSetAppend_280"
  | deref => ".LRowSetAppend_388" | jump => ".LRowSetAppend_496" | kec => ".LRowSetAppend_603"

/-- The wake loop (`.LBB507_289` for `SET`). -/
def lWake : Tbl → Label
  | xor => ".LRowSetAppend_75" | mul => ".LRowSetAppend_181" | set => ".LRowSetAppend_289"
  | deref => ".LRowSetAppend_397" | jump => ".LRowSetAppend_505" | kec => ".LRowSetAppend_612"

/-- `drain`'s call's block (`.LBB507_264` for `SET`). -/
def lCall : Tbl → Label
  | xor => ".LRowSetAppend_50" | mul => ".LRowSetAppend_156" | set => ".LRowSetAppend_264"
  | deref => ".LRowSetAppend_372" | jump => ".LRowSetAppend_480" | kec => ".LRowSetAppend_587"

/-- The dispatch closure's vtable. -/
def vtLabel : Tbl → Label
  | xor => ".Lanon.fa7bb112913a791c48da4d7d7df50f96.27"
  | mul => ".Lanon.fa7bb112913a791c48da4d7d7df50f96.28"
  | set => ".Lanon.fa7bb112913a791c48da4d7d7df50f96.26"
  | deref => ".Lanon.fa7bb112913a791c48da4d7d7df50f96.23"
  | jump => ".Lanon.fa7bb112913a791c48da4d7d7df50f96.24"
  | kec => ".Lanon.fa7bb112913a791c48da4d7d7df50f96.25"

/-- The table's row layout. -/
def kind : Tbl → RowKind
  | set => .srow | kec => .krow | _ => .drow

/-- The job's task count in R15 (`true`) or in the frame word at `F + 24` (`SET`). -/
def nReg : Tbl → Bool
  | set => false | _ => true

/-- The job's task count as the lock's walk reads it. -/
def nSym (t : Tbl) : Sym := if t.nReg then .reg .r15 else .load 0 32 8

/-- The frame word that keeps the dispatch lock's address. -/
def lockSlot : Tbl → Nat
  | set => 160 | _ => 24

end Tbl

/-! ## The walks' start states -/

/-- The job: region 0 the frame, region 1 `IN_TASK` (R12), region 2 `TOPOLOGY`'s 20 bytes. -/
def pubS : SState := initRo [2] [176, 1, 20] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)] [(topologyLabel, 2)]

/-- `POOL`: region 0 the frame, region 1 `POOL`'s 12 bytes, region 2 `GLOBAL_PANIC_COUNT`, region 3
the `Pool` (at `POOL`'s word). -/
def lockS : SState := initRo [1, 2] [176, 12, 8, 640] [(.rsp, .ptr 0 8)]
  [(poolLabel, 1), (globalPanicCountLabel, 2)] [] [(.load 1 0 8, 3, 0)]

/-- The wake loop's cuts: a worker's head (`.LBB507_291` for `SET`, 11), a parked started worker (18). -/
def cutsW : List Nat := [11, 18]

/-- The wake loop's setup: region 0 the `Pool` (R13), region 1 `syscall`'s GOT slot. -/
def wake0S : SState := initRo [0, 1] [640, 8] [(.r13, .ptr 0 0)] [(gotLabel "syscall", 1)]

/-- A worker's head, R12 `24 (j - 1)`: region 0 worker `j` (R14 the workers' array). -/
def wakeS : SState := initRo [0] [24] [] [] [] [(.bin .add .W64 (.reg .r14) (.reg .r12), 0, -24)]

/-- A parked started worker: region 0 the frame, region 1 worker `j`, region 2 its thread's
parker word. -/
def parkS : SState := initRo [1] [176, 24, 4] [(.rsp, .ptr 0 8)] [] []
  [(.bin .add .W64 (.reg .r14) (.reg .r12), 1, -24), (.load 1 0 8, 2, -40)]

end

end ProverX64V3Clmul.Trace.Append
