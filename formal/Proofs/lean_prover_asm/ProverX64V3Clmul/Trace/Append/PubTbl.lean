module

public import ProverX64V3Clmul.Trace.Append.Tbl
public import ProverX64V3Clmul.Runtime.Publish

/-!
# The tables' publications, by table (x86-64)

After its chunks' pointers, a table's dispatch hands its job to the pool (`Publish.lean`). The six
tables' publications are one code but for a few places: the job's task count (R15; the frame word at
`F + 24` for `SET`, at `F + 128` for `KECCAK`: `Tbl.nSlot`), the dispatch lock's address (a frame
word, `Tbl.lockSlot`; RBX for `KECCAK`), `IN_TASK`'s address (R12; the frame word at `F + 8` for
`KECCAK`; `XOR` calls `__tls_get_addr` for it), the chunks' count (`Tbl.rC`), the frame words written
(`Tbl.fws`), the wake loop's registers (`Tbl.rPool`, ...), the closure's vtable (`Tbl.vtLabel`), the
row layout (`Tbl.kind`) and the labels.

This module holds each table's publication segment (`Tbl.pseg`) and wake loop (`Tbl.wseg`), their
directives, registers and labels, and the walks' start states.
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

/-- The `XOR` table's publication, blocks 45 to 56. -/
def xorPSeg : List Directive :=
  b45 ++ (b46 ++ (b47 ++ (b48 ++ (b49 ++ (b50 ++ (b51 ++ (b52 ++ (b53 ++ (b54 ++ (b55 ++ b56))))))))))

theorem xorPSeg_in_code : xorPSeg.IsInfixAt code b45Offset := by
  have h56 : b56.IsInfixAt code b56Offset := b56_in_code
  have h55 := isInfixAt_append_of' b55_in_code b55_next h56
  have h54 := isInfixAt_append_of' b54_in_code b54_next h55
  have h53 := isInfixAt_append_of' b53_in_code b53_next h54
  have h52 := isInfixAt_append_of' b52_in_code b52_next h53
  have h51 := isInfixAt_append_of' b51_in_code b51_next h52
  have h50 := isInfixAt_append_of' b50_in_code b50_next h51
  have h49 := isInfixAt_append_of' b49_in_code b49_next h50
  have h48 := isInfixAt_append_of' b48_in_code b48_next h49
  have h47 := isInfixAt_append_of' b47_in_code b47_next h48
  have h46 := isInfixAt_append_of' b46_in_code b46_next h47
  have h45 := isInfixAt_append_of' b45_in_code b45_next h46
  exact h45

/-- The `KECCAK` table's publication, blocks 697 to 707. -/
def kecPSeg : List Directive :=
  b697 ++ (b698 ++ (b699 ++ (b700 ++ (b701 ++ (b702 ++ (b703 ++ (b704 ++ (b705 ++ (b706 ++ b707)))))))))

theorem kecPSeg_in_code : kecPSeg.IsInfixAt code b697Offset := by
  have h707 : b707.IsInfixAt code b707Offset := b707_in_code
  have h706 := isInfixAt_append_of' b706_in_code b706_next h707
  have h705 := isInfixAt_append_of' b705_in_code b705_next h706
  have h704 := isInfixAt_append_of' b704_in_code b704_next h705
  have h703 := isInfixAt_append_of' b703_in_code b703_next h704
  have h702 := isInfixAt_append_of' b702_in_code b702_next h703
  have h701 := isInfixAt_append_of' b701_in_code b701_next h702
  have h700 := isInfixAt_append_of' b700_in_code b700_next h701
  have h699 := isInfixAt_append_of' b699_in_code b699_next h700
  have h698 := isInfixAt_append_of' b698_in_code b698_next h699
  have h697 := isInfixAt_append_of' b697_in_code b697_next h698
  exact h697

/-- The `XOR` table's wake loop, blocks 84 to 91. -/
def xorWSeg : List Directive :=
  b84 ++ (b85 ++ (b86 ++ (b87 ++ (b88 ++ (b89 ++ (b90 ++ b91))))))

theorem xorWSeg_in_code : xorWSeg.IsInfixAt code b84Offset := by
  have h91 : b91.IsInfixAt code b91Offset := b91_in_code
  have h90 := isInfixAt_append_of' b90_in_code b90_next h91
  have h89 := isInfixAt_append_of' b89_in_code b89_next h90
  have h88 := isInfixAt_append_of' b88_in_code b88_next h89
  have h87 := isInfixAt_append_of' b87_in_code b87_next h88
  have h86 := isInfixAt_append_of' b86_in_code b86_next h87
  have h85 := isInfixAt_append_of' b85_in_code b85_next h86
  have h84 := isInfixAt_append_of' b84_in_code b84_next h85
  exact h84

/-- The `KECCAK` table's wake loop, blocks 736 to 743. -/
def kecWSeg : List Directive :=
  b736 ++ (b737 ++ (b738 ++ (b739 ++ (b740 ++ (b741 ++ (b742 ++ b743))))))

theorem kecWSeg_in_code : kecWSeg.IsInfixAt code b736Offset := by
  have h743 : b743.IsInfixAt code b743Offset := b743_in_code
  have h742 := isInfixAt_append_of' b742_in_code b742_next h743
  have h741 := isInfixAt_append_of' b741_in_code b741_next h742
  have h740 := isInfixAt_append_of' b740_in_code b740_next h741
  have h739 := isInfixAt_append_of' b739_in_code b739_next h740
  have h738 := isInfixAt_append_of' b738_in_code b738_next h739
  have h737 := isInfixAt_append_of' b737_in_code b737_next h738
  have h736 := isInfixAt_append_of' b736_in_code b736_next h737
  exact h736

namespace Tbl

/-- The tables whose resize and copy are the `SET` table's code (`MUL`, `SET`, `DEREF`, `JUMP`). -/
def Std (t : Tbl) : Prop := t = .mul ∨ t = .set ∨ t = .deref ∨ t = .jump

instance (t : Tbl) : Decidable t.Std := inferInstanceAs (Decidable (_ ∨ _))

/-- The publication's segment. -/
def pseg : Tbl → List Directive
  | xor => xorPSeg | mul => mulPSeg | set => setPSeg | deref => derefPSeg | jump => jumpPSeg | kec => kecPSeg

/-- The publication's place in the function. -/
def pOff : Tbl → Nat
  | xor => b45Offset | mul => b175Offset | set => b305Offset | deref => b436Offset | jump => b566Offset
  | kec => b697Offset

/-- The wake loop's segment. -/
def wseg : Tbl → List Directive
  | xor => xorWSeg | mul => mulWSeg | set => setWSeg | deref => derefWSeg | jump => jumpWSeg | kec => kecWSeg

/-- The wake loop's place in the function. -/
def wOff : Tbl → Nat
  | xor => b84Offset | mul => b213Offset | set => b344Offset | deref => b474Offset | jump => b604Offset
  | kec => b736Offset

theorem pseg_in_code : ∀ t : Tbl, t.pseg.IsInfixAt code t.pOff
  | xor => xorPSeg_in_code | mul => mulPSeg_in_code | set => setPSeg_in_code | deref => derefPSeg_in_code
  | jump => jumpPSeg_in_code | kec => kecPSeg_in_code

theorem wseg_in_code : ∀ t : Tbl, t.wseg.IsInfixAt code t.wOff
  | xor => xorWSeg_in_code | mul => mulWSeg_in_code | set => setWSeg_in_code | deref => derefWSeg_in_code
  | jump => jumpWSeg_in_code | kec => kecWSeg_in_code

theorem pseg_ne_nil : ∀ t : Tbl, t.pseg ≠ []
  | xor => append_ne_nil (ne_nil_of_length b45_length (by decide))
  | mul => append_ne_nil (ne_nil_of_length b175_length (by decide))
  | set => append_ne_nil (ne_nil_of_length b305_length (by decide))
  | deref => append_ne_nil (ne_nil_of_length b436_length (by decide))
  | jump => append_ne_nil (ne_nil_of_length b566_length (by decide))
  | kec => append_ne_nil (ne_nil_of_length b697_length (by decide))

theorem wseg_ne_nil : ∀ t : Tbl, t.wseg ≠ []
  | xor => append_ne_nil (ne_nil_of_length b84_length (by decide))
  | mul => append_ne_nil (ne_nil_of_length b213_length (by decide))
  | set => append_ne_nil (ne_nil_of_length b344_length (by decide))
  | deref => append_ne_nil (ne_nil_of_length b474_length (by decide))
  | jump => append_ne_nil (ne_nil_of_length b604_length (by decide))
  | kec => append_ne_nil (ne_nil_of_length b736_length (by decide))

/-- **The publication's segment, placed.** -/
theorem pseg_placed [Host] (t : Tbl) {K : Nat} (hp : Placed code K) : Placed t.pseg (K + t.pOff) :=
  Placed.infix hp t.pseg_in_code t.pseg_ne_nil

/-- **The wake loop's segment, placed.** -/
theorem wseg_placed [Host] (t : Tbl) {K : Nat} (hp : Placed code K) : Placed t.wseg (K + t.wOff) :=
  Placed.infix hp t.wseg_in_code t.wseg_ne_nil

/-! ## The directives, labels and places -/

/-- `POOL`'s read, the publication's cut. -/
def pPool : Tbl → Nat
  | xor => 28 | set => 25 | kec => 26 | _ => 24

/-- `drain`'s call's block (`.LBB507_264` for `SET`), the publication's cut. -/
def pCall : Tbl → Nat
  | xor => 65 | set => 63 | kec => 63 | _ => 61

/-- `XOR`'s publication: back from `__tls_get_addr`, the thread's `IN_TASK`'s address. -/
def xTls : Nat := 13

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

/-- The frame word that keeps the job's task count (`SET`'s at `F + 24`, `KECCAK`'s at `F + 128`), or
none: R15. -/
def nSlot : Tbl → Option Nat
  | set => some 24 | kec => some 128 | _ => none

/-- The job's task count as the lock's walk reads it. -/
def nSym (t : Tbl) : Sym := match t.nSlot with
  | some o => .load 0 (o + 8) 8
  | none => .reg .r15

/-- The frame word that keeps the dispatch lock's address (`KECCAK`: RBX, none). -/
def lockSlot : Tbl → Nat
  | set => 160 | _ => 24

/-- The frame's words the publication writes, as (offset, bytes): the job's words (`F + 96` to
`F + 152`; but for `KECCAK`, not the parts' end at `F + 128`, which the later tables read), the task
count's, the lock's address's, `IN_TASK`'s address's (`XOR`), a flag (`KECCAK`'s at `F + 88`). -/
def fws : Tbl → List (Nat × Nat)
  | xor => [(96, 32), (136, 16), (24, 8), (8, 8)] | set => [(96, 32), (136, 16), (24, 8), (160, 8)]
  | kec => [(96, 56), (88, 4)] | _ => [(96, 32), (136, 16), (24, 8)]

/-- The frame's bytes the job's head may write, offsets in the walks' frame region (8 past the frame
word's): the job's words (`KECCAK`'s with the parts' end), `SET`'s task count. -/
def headRanges : Tbl → List (Nat × Nat)
  | set => [(32, 40), (104, 136), (144, 160)] | kec => [(104, 160)] | _ => [(104, 136), (144, 160)]

/-- The frame's bytes the lock's walk writes, offsets in the walks' frame region: the lock's address's
word (`KECCAK`: a flag at `F + 88`). -/
def lockRange : Tbl → Nat × Nat
  | kec => (96, 100) | t => (t.lockSlot + 8, t.lockSlot + 16)

/-- The chunks' count's register at the job (`KECCAK`: RBX). -/
def rC : Tbl → Reg64
  | kec => .rbx | _ => .r13

/-- The wake loop's registers: the `Pool`, the counter's end, the workers' array, the counter,
`syscall`'s address. -/
def rPool : Tbl → Reg64
  | kec => .r12 | _ => .r13
def rWEnd : Tbl → Reg64
  | kec => .r14 | _ => .rbx
def rArr : Tbl → Reg64
  | kec => .r15 | _ => .r14
def rCnt : Tbl → Reg64
  | kec => .rbp | _ => .r12
def rSys : Tbl → Reg64
  | kec => .r13 | _ => .r15

end Tbl

/-! ## The walks' start states -/

/-- `IN_TASK`'s `@DTPOFF`, its offset in the thread's TLS block. -/
def inTaskDtpoff : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"

/-- The job: region 0 the frame, region 1 `IN_TASK` (R12; `KECCAK`: the frame's word at `F + 8`;
`XOR`: after `__tls_get_addr`, RAX plus `@DTPOFF`), region 2 `TOPOLOGY`'s 20 bytes. -/
def pubS : Tbl → SState
  | .kec => initRo [2] [176, 1, 20] [(.rsp, .ptr 0 8)] [(topologyLabel, 2)] [] [(.load 0 16 8, 1, 0)]
  | .xor => initRo [2] [176, 1, 20] [(.rsp, .ptr 0 8)] [(topologyLabel, 2)] []
      [(.bin .add .W64 (.reg .rax) (.label inTaskDtpoff), 1, 0)]
  | _ => initRo [2] [176, 1, 20] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)] [(topologyLabel, 2)]

/-- `POOL`: region 0 the frame, region 1 `POOL`'s 12 bytes, region 2 `GLOBAL_PANIC_COUNT`, region 3
the `Pool` (at `POOL`'s word). -/
def lockS : SState := initRo [1, 2] [176, 12, 8, 640] [(.rsp, .ptr 0 8)]
  [(poolLabel, 1), (globalPanicCountLabel, 2)] [] [(.load 1 0 8, 3, 0)]

/-- The wake loop's cuts: a worker's head (`.LBB507_291` for `SET`, 11), a parked started worker (18). -/
def cutsW : List Nat := [11, 18]

/-- The wake loop's setup: region 0 the `Pool`, region 1 `syscall`'s GOT slot. -/
def wake0S (t : Tbl) : SState := initRo [0, 1] [640, 8] [(t.rPool, .ptr 0 0)] [(gotLabel "syscall", 1)]

/-- A worker's head, the counter `24 (j - 1)`: region 0 worker `j` (in the workers' array). -/
def wakeS (t : Tbl) : SState :=
  initRo [0] [24] [] [] [] [(.bin .add .W64 (.reg t.rArr) (.reg t.rCnt), 0, -24)]

/-- A parked started worker: region 0 the frame, region 1 worker `j`, region 2 its thread's
parker word. -/
def parkS (t : Tbl) : SState := initRo [1] [176, 24, 4] [(.rsp, .ptr 0 8)] [] []
  [(.bin .add .W64 (.reg t.rArr) (.reg t.rCnt), 1, -24), (.load 1 0 8, 2, -40)]

end

end ProverX64V3Clmul.Trace.Append
