module

public import ProverX64V3Clmul.Trace.Append.Seg
public import Elf.X64.Sym.Walk

/-!
# The tables' dispatches, by table (x86-64)

`RowSet::append` dispatches its six tables in turn (`Tbl`: `XOR`, `MUL`, `SET`, `DEREF`, `JUMP`,
`KECCAK`), each by the same Rust code, `Rows::append`, which rustc compiled six times. The six copies
differ in the table's place in the `RowSet` (`Tbl.H`), the registers and frame word that hold a few
values, the order of the blocks and their labels.

A step's proof is stated once, for a table `t`, about `t`'s walks' leaves (`TasksLeaves.lean`,
written by `scripts/rowset-tbl-leaves.lean`); each fact a proof reads off a leaf is checked for each
table (`cases t <;> decide`).

This module holds what the walks need: each table's segment of the tasks' loop (`Tbl.tseg`, from the
dispatch's first block to the resize's), its directives, registers and frame word, and the walks'
start states.

- The entry (`Tbl.iEnt`, `.LBB507_213` for `SET`): the tasks' `Vec` emptied, `end` the table's
  length. `XOR`'s is in the function's prologue, not a block of its own: its loop starts at the
  parts' loop.
- A part (`Tbl.iOut`), a chunk's body (`Tbl.iBody`) and head (`Tbl.iHead`), after `grow_one`
  (`Tbl.iPost`), the end (`Tbl.iEnd`, the resize's first directive).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- `RowSet::append`'s tables, in the order it dispatches them. -/
inductive Tbl where
  | xor | mul | set | deref | jump | kec
  deriving DecidableEq, Repr

/-! ## The segments -/

/-- The `XOR` table's tasks' loop, blocks 0 to 11. -/
def xorTSeg : List Directive :=
  b0 ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ (b5 ++ (b6 ++ (b7 ++ (b8 ++ (b9 ++ (b10 ++ b11))))))))))

theorem xorTSeg_in_code : xorTSeg.IsInfixAt code b0Offset := by
  have h11 : b11.IsInfixAt code b11Offset := b11_in_code
  have h10 := isInfixAt_append_of' b10_in_code b10_next h11
  have h9 := isInfixAt_append_of' b9_in_code b9_next h10
  have h8 := isInfixAt_append_of' b8_in_code b8_next h9
  have h7 := isInfixAt_append_of' b7_in_code b7_next h8
  have h6 := isInfixAt_append_of' b6_in_code b6_next h7
  have h5 := isInfixAt_append_of' b5_in_code b5_next h6
  have h4 := isInfixAt_append_of' b4_in_code b4_next h5
  have h3 := isInfixAt_append_of' b3_in_code b3_next h4
  have h2 := isInfixAt_append_of' b2_in_code b2_next h3
  have h1 := isInfixAt_append_of' b1_in_code b1_next h2
  have h0 := isInfixAt_append_of' b0_in_code b0_next h1
  exact h0

/-- The `MUL` table's tasks' loop, blocks 129 to 141. -/
def mulTSeg : List Directive :=
  b129 ++ (b130 ++ (b131 ++ (b132 ++ (b133 ++ (b134 ++ (b135 ++ (b136 ++ (b137 ++ (b138 ++ (b139 ++ (b140 ++ b141)))))))))))

theorem mulTSeg_in_code : mulTSeg.IsInfixAt code b129Offset := by
  have h141 : b141.IsInfixAt code b141Offset := b141_in_code
  have h140 := isInfixAt_append_of' b140_in_code b140_next h141
  have h139 := isInfixAt_append_of' b139_in_code b139_next h140
  have h138 := isInfixAt_append_of' b138_in_code b138_next h139
  have h137 := isInfixAt_append_of' b137_in_code b137_next h138
  have h136 := isInfixAt_append_of' b136_in_code b136_next h137
  have h135 := isInfixAt_append_of' b135_in_code b135_next h136
  have h134 := isInfixAt_append_of' b134_in_code b134_next h135
  have h133 := isInfixAt_append_of' b133_in_code b133_next h134
  have h132 := isInfixAt_append_of' b132_in_code b132_next h133
  have h131 := isInfixAt_append_of' b131_in_code b131_next h132
  have h130 := isInfixAt_append_of' b130_in_code b130_next h131
  have h129 := isInfixAt_append_of' b129_in_code b129_next h130
  exact h129

/-- The `SET` table's tasks' loop, blocks 260 to 271. -/
def setTSeg : List Directive :=
  b260 ++ (b261 ++ (b262 ++ (b263 ++ (b264 ++ (b265 ++ (b266 ++ (b267 ++ (b268 ++ (b269 ++ (b270 ++ b271))))))))))

theorem setTSeg_in_code : setTSeg.IsInfixAt code b260Offset := by
  have h271 : b271.IsInfixAt code b271Offset := b271_in_code
  have h270 := isInfixAt_append_of' b270_in_code b270_next h271
  have h269 := isInfixAt_append_of' b269_in_code b269_next h270
  have h268 := isInfixAt_append_of' b268_in_code b268_next h269
  have h267 := isInfixAt_append_of' b267_in_code b267_next h268
  have h266 := isInfixAt_append_of' b266_in_code b266_next h267
  have h265 := isInfixAt_append_of' b265_in_code b265_next h266
  have h264 := isInfixAt_append_of' b264_in_code b264_next h265
  have h263 := isInfixAt_append_of' b263_in_code b263_next h264
  have h262 := isInfixAt_append_of' b262_in_code b262_next h263
  have h261 := isInfixAt_append_of' b261_in_code b261_next h262
  have h260 := isInfixAt_append_of' b260_in_code b260_next h261
  exact h260

/-- The `DEREF` table's tasks' loop, blocks 391 to 402. -/
def derefTSeg : List Directive :=
  b391 ++ (b392 ++ (b393 ++ (b394 ++ (b395 ++ (b396 ++ (b397 ++ (b398 ++ (b399 ++ (b400 ++ (b401 ++ b402))))))))))

theorem derefTSeg_in_code : derefTSeg.IsInfixAt code b391Offset := by
  have h402 : b402.IsInfixAt code b402Offset := b402_in_code
  have h401 := isInfixAt_append_of' b401_in_code b401_next h402
  have h400 := isInfixAt_append_of' b400_in_code b400_next h401
  have h399 := isInfixAt_append_of' b399_in_code b399_next h400
  have h398 := isInfixAt_append_of' b398_in_code b398_next h399
  have h397 := isInfixAt_append_of' b397_in_code b397_next h398
  have h396 := isInfixAt_append_of' b396_in_code b396_next h397
  have h395 := isInfixAt_append_of' b395_in_code b395_next h396
  have h394 := isInfixAt_append_of' b394_in_code b394_next h395
  have h393 := isInfixAt_append_of' b393_in_code b393_next h394
  have h392 := isInfixAt_append_of' b392_in_code b392_next h393
  have h391 := isInfixAt_append_of' b391_in_code b391_next h392
  exact h391

/-- The `JUMP` table's tasks' loop, blocks 521 to 532. -/
def jumpTSeg : List Directive :=
  b521 ++ (b522 ++ (b523 ++ (b524 ++ (b525 ++ (b526 ++ (b527 ++ (b528 ++ (b529 ++ (b530 ++ (b531 ++ b532))))))))))

theorem jumpTSeg_in_code : jumpTSeg.IsInfixAt code b521Offset := by
  have h532 : b532.IsInfixAt code b532Offset := b532_in_code
  have h531 := isInfixAt_append_of' b531_in_code b531_next h532
  have h530 := isInfixAt_append_of' b530_in_code b530_next h531
  have h529 := isInfixAt_append_of' b529_in_code b529_next h530
  have h528 := isInfixAt_append_of' b528_in_code b528_next h529
  have h527 := isInfixAt_append_of' b527_in_code b527_next h528
  have h526 := isInfixAt_append_of' b526_in_code b526_next h527
  have h525 := isInfixAt_append_of' b525_in_code b525_next h526
  have h524 := isInfixAt_append_of' b524_in_code b524_next h525
  have h523 := isInfixAt_append_of' b523_in_code b523_next h524
  have h522 := isInfixAt_append_of' b522_in_code b522_next h523
  have h521 := isInfixAt_append_of' b521_in_code b521_next h522
  exact h521

/-- The `KECCAK` table's tasks' loop, blocks 651 to 663. -/
def kecTSeg : List Directive :=
  b651 ++ (b652 ++ (b653 ++ (b654 ++ (b655 ++ (b656 ++ (b657 ++ (b658 ++ (b659 ++ (b660 ++ (b661 ++ (b662 ++ b663)))))))))))

theorem kecTSeg_in_code : kecTSeg.IsInfixAt code b651Offset := by
  have h663 : b663.IsInfixAt code b663Offset := b663_in_code
  have h662 := isInfixAt_append_of' b662_in_code b662_next h663
  have h661 := isInfixAt_append_of' b661_in_code b661_next h662
  have h660 := isInfixAt_append_of' b660_in_code b660_next h661
  have h659 := isInfixAt_append_of' b659_in_code b659_next h660
  have h658 := isInfixAt_append_of' b658_in_code b658_next h659
  have h657 := isInfixAt_append_of' b657_in_code b657_next h658
  have h656 := isInfixAt_append_of' b656_in_code b656_next h657
  have h655 := isInfixAt_append_of' b655_in_code b655_next h656
  have h654 := isInfixAt_append_of' b654_in_code b654_next h655
  have h653 := isInfixAt_append_of' b653_in_code b653_next h654
  have h652 := isInfixAt_append_of' b652_in_code b652_next h653
  have h651 := isInfixAt_append_of' b651_in_code b651_next h652
  exact h651

namespace Tbl

/-- The table's resize and copy (`Seg.lean`). -/
def tab : Tbl → Tab
  | xor => xorTab | mul => mulTab | set => setTab | deref => derefTab | jump => jumpTab | kec => kecTab

/-- The table's `Rows` in the `RowSet`: its chunks' `Vec` at `H`, its length at `H + 24`. -/
abbrev H (t : Tbl) : Nat := t.tab.H

/-- The tasks' loop's segment. -/
def tseg : Tbl → List Directive
  | xor => xorTSeg | mul => mulTSeg | set => setTSeg | deref => derefTSeg | jump => jumpTSeg
  | kec => kecTSeg

/-- The segment's place in the function. -/
def tOff : Tbl → Nat
  | xor => b0Offset | mul => b129Offset | set => b260Offset | deref => b391Offset
  | jump => b521Offset | kec => b651Offset

theorem tseg_in_code : ∀ t : Tbl, t.tseg.IsInfixAt code t.tOff
  | xor => xorTSeg_in_code | mul => mulTSeg_in_code | set => setTSeg_in_code
  | deref => derefTSeg_in_code | jump => jumpTSeg_in_code | kec => kecTSeg_in_code

theorem tseg_ne_nil : ∀ t : Tbl, t.tseg ≠ []
  | xor => append_ne_nil (ne_nil_of_length b0_length (by decide))
  | mul => append_ne_nil (ne_nil_of_length b129_length (by decide))
  | set => append_ne_nil (ne_nil_of_length b260_length (by decide))
  | deref => append_ne_nil (ne_nil_of_length b391_length (by decide))
  | jump => append_ne_nil (ne_nil_of_length b521_length (by decide))
  | kec => append_ne_nil (ne_nil_of_length b651_length (by decide))

/-- **The tasks' loop's segment, placed.** -/
theorem tseg_placed [Host] (t : Tbl) {K : Nat} (hp : Placed code K) : Placed t.tseg (K + t.tOff) :=
  Placed.infix hp t.tseg_in_code t.tseg_ne_nil

/-! ## The directives, registers and frame word -/

/-- The entry (`XOR`'s none: its entry is the function's prologue). -/
def iEnt : Tbl → Nat := fun _ ↦ 0

/-- A part's head. -/
def iOut : Tbl → Nat
  | xor => 30 | _ => 17

/-- A chunk's body. -/
def iBody : Tbl → Nat
  | xor => 47 | mul => 35 | kec => 36 | _ => 33

/-- A chunk's head, the push's capacity check. -/
def iHead : Tbl → Nat
  | xor => 60 | mul => 49 | kec => 50 | _ => 47

/-- After `grow_one`. -/
def iPost : Tbl → Nat
  | xor => 65 | mul => 55 | kec => 56 | _ => 53

/-- The end, the resize's first directive. -/
def iEnd : Tbl → Nat
  | xor => 67 | mul => 56 | kec => 57 | _ => 55

/-- The cuts of the tasks' walks. -/
def cutsT (t : Tbl) : List Nat := [t.iOut, t.iBody, t.iHead, t.iPost, t.iEnd]

/-- The register that holds a part's entry at its head (RSI for `XOR`, R14 else). -/
def rPart : Tbl → Reg64
  | xor => .rsi | _ => .r14

/-- The register that holds the chunk's `Vec` (R13 for `KECCAK`, R12 else). -/
def rVec : Tbl → Reg64
  | kec => .r13 | _ => .r12

/-- The register that holds the part's chunks' end (R15 for `KECCAK`, R13 else). -/
def rEnd : Tbl → Reg64
  | kec => .r15 | _ => .r13

/-- The register that holds the task's offset in the tasks' buffer, plus 24 (R12 for `KECCAK`, R15
else). -/
def rOff : Tbl → Reg64
  | kec => .r12 | _ => .r15

/-- The frame word that holds the part's entry (88 for `KECCAK`, 24 else). -/
def partSlot : Tbl → Nat
  | kec => 88 | _ => 24

/-! ## The walks' start states -/

/-- The entry: region 0 the frame, region 1 the table's `Rows`'s length (RBX the `RowSet`). -/
def entS (t : Tbl) : SState :=
  initRo [1] [176, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 (-((t.H + 24 : Nat) : Int)))]

/-- A part: region 0 the frame, region 1 the part's entry, region 2 the table's chunks' pointer and
count in the part's `RowSet` (from the entry's first word). -/
def outS (t : Tbl) : SState :=
  initRo [1, 2] [176, 24, 16] [(.rsp, .ptr 0 8), (t.rPart, .ptr 1 0)] [] []
    [(.load 1 0 8, 2, -((t.H + 8 : Nat) : Int))]

/-- The chunks' body: region 0 the frame, region 1 the task's 32 bytes, region 2 the chunk's length. -/
def bodyS (t : Tbl) : SState :=
  initRo [2] [176, 32, 8] [(.rsp, .ptr 0 8), (t.rVec, .ptr 2 (-16))] [] []
    [(.bin .add .W64 (.reg .rax) (.reg t.rOff), 1, 24)]

end Tbl

/-- A stop that is not a call: it claims no return address. -/
def _root_.NativeRustcX64.Sym.Stop.noRet : Stop → Bool
  | .call .. | .callAt .. => false
  | _ => true

theorem retOk_of_noRet [Host] {env : Env} {k : Nat} {s : Stop} (h : s.noRet = true) : s.RetOk env k := by
  cases s <;> simp_all [Stop.noRet, Stop.RetOk]

/-- The chunks' head, and after `grow_one`: the frame. -/
def headS : SState := init [176] [(.rsp, .ptr 0 8)]

end

/-- A table's leaf facts, a conjunction: each conjunct by `decide`, or by `rfl` where `decide` cannot
(a long label). -/
macro "leaf_facts" : tactic => `(tactic| ((repeat' apply And.intro) <;> first | decide | rfl))

/-- `leaf_facts`, `rfl` first: for a conjunction with a stop at a long label, which `decide` compares
character by character past the recursion limit. -/
macro "leaf_facts_rfl" : tactic => `(tactic| ((repeat' apply And.intro) <;> first | rfl | decide))

end ProverX64V3Clmul.Trace.Append
