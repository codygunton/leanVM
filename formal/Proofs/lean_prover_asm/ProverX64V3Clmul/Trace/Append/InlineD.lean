module

public import ProverX64V3Clmul.Trace.Append.Inline
public import ProverX64V3Clmul.Trace.Drow
public meta import ProverX64V3Clmul.Trace.Append.Inline
public meta import ProverX64V3Clmul.Trace.Drow

/-!
# The `Drow` tables' inline path, in `RowSet::append` (x86-64)

With fewer than two tasks or threads (`PInline`), `RowSet::append` runs `Rows<Drow>::append`'s
closure inline for the `XOR`, `MUL`, `DEREF` and `JUMP` tables: one loop, compiled four times with
the same instructions and registers, only the labels differ (`Tbl.iseg`, `Tbl.lInline` to
`Tbl.lEndD`). The task count is in R15, the environment's word at `F + 96` in RAX, task `t` in RDI;
a row's 24 bytes go through a 16-byte spill slot at `F + 32` (`vmovups`/`vmovaps`, 16-aligned as `F`
is). The blocks are the trampoline's (`Trace/Drow.lean`): the entry (`ind_pro`), a task's head
(directive 11, `ind_head`), a row (32, `ind_row`) and the tasks' loop's end (7, `ind_next`).

The walks run once per table (`sym_walk`); their leaves are one list for the four tables
(`Tbl.iProLv`, ...: `XOR`'s states, table `t`'s labels), so each block's proof is stated once. The
loop invariant is the trampoline's, `MemAt` with the spill slot as the scratch stack (`spillM`: RSP
`F + 48`).

**`drow_inline`**: from `PInline` with the job's invariant, the machine reaches `Tbl.lEndD`, the
label the `drain` path's join also ends at (with no panic payload), with the table's rows written
and every other byte as before but the spill slot's (`AppendBytes`), data memory kept and the pool
between two dispatches.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The `XOR` table's inline path, blocks 74 to 83. -/
def xorISeg : List Directive :=
  b74 ++ (b75 ++ (b76 ++ (b77 ++ (b78 ++ (b79 ++ (b80 ++ (b81 ++ (b82 ++ b83))))))))

theorem xorISeg_in_code : xorISeg.IsInfixAt code b74Offset := by
  have h82 := isInfixAt_append_of' b82_in_code b82_next b83_in_code
  have h81 := isInfixAt_append_of' b81_in_code b81_next h82
  have h80 := isInfixAt_append_of' b80_in_code b80_next h81
  have h79 := isInfixAt_append_of' b79_in_code b79_next h80
  have h78 := isInfixAt_append_of' b78_in_code b78_next h79
  have h77 := isInfixAt_append_of' b77_in_code b77_next h78
  have h76 := isInfixAt_append_of' b76_in_code b76_next h77
  have h75 := isInfixAt_append_of' b75_in_code b75_next h76
  exact isInfixAt_append_of' b74_in_code b74_next h75

/-- The `MUL` table's inline path, blocks 203 to 212. -/
def mulISeg : List Directive :=
  b203 ++ (b204 ++ (b205 ++ (b206 ++ (b207 ++ (b208 ++ (b209 ++ (b210 ++ (b211 ++ b212))))))))

theorem mulISeg_in_code : mulISeg.IsInfixAt code b203Offset := by
  have h211 := isInfixAt_append_of' b211_in_code b211_next b212_in_code
  have h210 := isInfixAt_append_of' b210_in_code b210_next h211
  have h209 := isInfixAt_append_of' b209_in_code b209_next h210
  have h208 := isInfixAt_append_of' b208_in_code b208_next h209
  have h207 := isInfixAt_append_of' b207_in_code b207_next h208
  have h206 := isInfixAt_append_of' b206_in_code b206_next h207
  have h205 := isInfixAt_append_of' b205_in_code b205_next h206
  have h204 := isInfixAt_append_of' b204_in_code b204_next h205
  exact isInfixAt_append_of' b203_in_code b203_next h204

/-- The `DEREF` table's inline path, blocks 464 to 473. -/
def derefISeg : List Directive :=
  b464 ++ (b465 ++ (b466 ++ (b467 ++ (b468 ++ (b469 ++ (b470 ++ (b471 ++ (b472 ++ b473))))))))

theorem derefISeg_in_code : derefISeg.IsInfixAt code b464Offset := by
  have h472 := isInfixAt_append_of' b472_in_code b472_next b473_in_code
  have h471 := isInfixAt_append_of' b471_in_code b471_next h472
  have h470 := isInfixAt_append_of' b470_in_code b470_next h471
  have h469 := isInfixAt_append_of' b469_in_code b469_next h470
  have h468 := isInfixAt_append_of' b468_in_code b468_next h469
  have h467 := isInfixAt_append_of' b467_in_code b467_next h468
  have h466 := isInfixAt_append_of' b466_in_code b466_next h467
  have h465 := isInfixAt_append_of' b465_in_code b465_next h466
  exact isInfixAt_append_of' b464_in_code b464_next h465

/-- The `JUMP` table's inline path, blocks 594 to 603. -/
def jumpISeg : List Directive :=
  b594 ++ (b595 ++ (b596 ++ (b597 ++ (b598 ++ (b599 ++ (b600 ++ (b601 ++ (b602 ++ b603))))))))

theorem jumpISeg_in_code : jumpISeg.IsInfixAt code b594Offset := by
  have h602 := isInfixAt_append_of' b602_in_code b602_next b603_in_code
  have h601 := isInfixAt_append_of' b601_in_code b601_next h602
  have h600 := isInfixAt_append_of' b600_in_code b600_next h601
  have h599 := isInfixAt_append_of' b599_in_code b599_next h600
  have h598 := isInfixAt_append_of' b598_in_code b598_next h599
  have h597 := isInfixAt_append_of' b597_in_code b597_next h598
  have h596 := isInfixAt_append_of' b596_in_code b596_next h597
  have h595 := isInfixAt_append_of' b595_in_code b595_next h596
  exact isInfixAt_append_of' b594_in_code b594_next h595

/-- The four tables whose rows are `Drow`s (24 bytes). -/
def Tbl.D (t : Tbl) : Prop := t = .xor ∨ t = .mul ∨ t = .deref ∨ t = .jump

namespace Tbl

/-- The inline path's segment of a `Drow` table (none for `SET` and `KECCAK`). -/
def iseg : Tbl → List Directive
  | xor => xorISeg | mul => mulISeg | deref => derefISeg | jump => jumpISeg | set => [] | kec => []

/-- The segment's place in the function. -/
def iOff : Tbl → Nat
  | xor => b74Offset | mul => b203Offset | deref => b464Offset | jump => b594Offset | set => 0 | kec => 0

/-- Where the inline path ends, `drain`'s join's end too. -/
def lEndD : Tbl → Label
  | xor => ".LRowSetAppend_95" | mul => ".LRowSetAppend_203" | deref => ".LRowSetAppend_419"
  | jump => ".LRowSetAppend_527" | _ => ""

/-- The task index's bounds check's panic. -/
def lPanicT : Tbl → Label
  | xor => ".LRowSetAppend_649" | mul => ".LRowSetAppend_652" | deref => ".LRowSetAppend_658"
  | jump => ".LRowSetAppend_661" | _ => ""

/-- The pc's bounds check's panic. -/
def lPanicPc : Tbl → Label
  | xor => ".LRowSetAppend_648" | mul => ".LRowSetAppend_651" | deref => ".LRowSetAppend_657"
  | jump => ".LRowSetAppend_660" | _ => ""

/-- The chunk's bounds check's panic. -/
def lPanicChunk : Tbl → Label
  | xor => ".LRowSetAppend_647" | mul => ".LRowSetAppend_650" | deref => ".LRowSetAppend_656"
  | jump => ".LRowSetAppend_659" | _ => ""

theorem iseg_in_code : ∀ t : Tbl, t.D → t.iseg.IsInfixAt code t.iOff
  | xor, _ => xorISeg_in_code | mul, _ => mulISeg_in_code | deref, _ => derefISeg_in_code
  | jump, _ => jumpISeg_in_code
  | set, h => absurd h (by unfold D; decide) | kec, h => absurd h (by unfold D; decide)

theorem iseg_ne_nil : ∀ t : Tbl, t.D → t.iseg ≠ []
  | xor, _ => append_ne_nil (ne_nil_of_length b74_length (by decide))
  | mul, _ => append_ne_nil (ne_nil_of_length b203_length (by decide))
  | deref, _ => append_ne_nil (ne_nil_of_length b464_length (by decide))
  | jump, _ => append_ne_nil (ne_nil_of_length b594_length (by decide))
  | set, h => absurd h (by unfold D; decide) | kec, h => absurd h (by unfold D; decide)

/-- **The inline path's segment, placed.** -/
theorem iseg_placed [Host] (t : Tbl) (ht : t.D) {K : Nat} (hp : Placed code K) :
    Placed t.iseg (K + t.iOff) :=
  Placed.infix hp (t.iseg_in_code ht) (t.iseg_ne_nil ht)

/-- The inline path's first directive is `Tbl.lInline`'s label. -/
theorem iseg_label : ∀ t : Tbl, t.D → t.iseg[0]? = some (.label t.lInline)
  | xor, _ => rfl | mul, _ => rfl | deref, _ => rfl | jump, _ => rfl
  | set, h => absurd h (by unfold D; decide) | kec, h => absurd h (by unfold D; decide)

end Tbl

/-- The cuts: the tasks' loop's end, a task's head, a row. -/
def cutsD : List Nat := [7, 11, 32]

/-- At a task's head: as `headI`, the task `t` in RDI, the environment's word in RAX. -/
abbrev headD : SState := headI

/-- The offset at the row's pc, the offsets in R10. -/
def offD : Sym := .bin .add .W64 (.reg .r10) (.bin .mul .W64 (.load 0 0 4) (.lit 4))
/-- The row's chunk's word in the chunk addresses, the row's index in R8. -/
def dpD : Sym :=
  .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.bin .shr .W64 (.reg .r8) (.lit 14)) (.lit 8))
/-- The row's index in its chunk. -/
def idxD : Sym := .bin .and .W32 (.un .trunc .W32 (.reg .r8)) (.lit 16383)
/-- The row: `3 · idx` 8-byte words into its chunk. -/
def rowD : Sym :=
  .bin .add .W64 (.load 3 0 8) (.bin .mul .W64 (.bin .add .W64 idxD (.bin .mul .W64 idxD (.lit 2)))
    (.lit 8))

/-- At a row: as the trampoline's (`Drow.rowS`), the source row at R11, the chunk addresses' `Vec`
at R9, the spill slot at `F + 32` (RSP `F`), 16-aligned. -/
def rowSD : SState := initRo [0, 1, 2, 3] [24, 16, 4, 8, 24, 16]
  [(.r11, .ptr 0 0), (.r9, .ptr 1 (-8)), (.rsp, .ptr 5 (-32))] [] [alignFact 5 16]
  [(offD, 2, 0), (dpD, 3, 0), (rowD, 4, 0)]

/-- The tasks' loop's end: no region. -/
def nextD : SState := init []

set_option Elab.async false

sym_walk xorIProW := run Tbl.xor.iseg (jumpTable Tbl.xor.iseg) cutsD 0 frameI
sym_walk xorIHeadW := run Tbl.xor.iseg (jumpTable Tbl.xor.iseg) cutsD 11 headD
sym_walk xorIRowW := run Tbl.xor.iseg (jumpTable Tbl.xor.iseg) cutsD 32 rowSD
sym_walk xorINextW := run Tbl.xor.iseg (jumpTable Tbl.xor.iseg) cutsD 7 nextD
sym_walk mulIProW := run Tbl.mul.iseg (jumpTable Tbl.mul.iseg) cutsD 0 frameI
sym_walk mulIHeadW := run Tbl.mul.iseg (jumpTable Tbl.mul.iseg) cutsD 11 headD
sym_walk mulIRowW := run Tbl.mul.iseg (jumpTable Tbl.mul.iseg) cutsD 32 rowSD
sym_walk mulINextW := run Tbl.mul.iseg (jumpTable Tbl.mul.iseg) cutsD 7 nextD
sym_walk derefIProW := run Tbl.deref.iseg (jumpTable Tbl.deref.iseg) cutsD 0 frameI
sym_walk derefIHeadW := run Tbl.deref.iseg (jumpTable Tbl.deref.iseg) cutsD 11 headD
sym_walk derefIRowW := run Tbl.deref.iseg (jumpTable Tbl.deref.iseg) cutsD 32 rowSD
sym_walk derefINextW := run Tbl.deref.iseg (jumpTable Tbl.deref.iseg) cutsD 7 nextD
sym_walk jumpIProW := run Tbl.jump.iseg (jumpTable Tbl.jump.iseg) cutsD 0 frameI
sym_walk jumpIHeadW := run Tbl.jump.iseg (jumpTable Tbl.jump.iseg) cutsD 11 headD
sym_walk jumpIRowW := run Tbl.jump.iseg (jumpTable Tbl.jump.iseg) cutsD 32 rowSD
sym_walk jumpINextW := run Tbl.jump.iseg (jumpTable Tbl.jump.iseg) cutsD 7 nextD

/-! ## The walks' leaves, one list for the four tables -/

/-- A walk's leaves, `XOR`'s states and table `t`'s labels. -/
def Tbl.iProLv (t : Tbl) : List Leaf := [
  ⟨[(NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.and)
            (Width.W64)
            (NativeRustcX64.Sym.reg (Reg64.r15))
            (NativeRustcX64.Sym.reg (Reg64.r15)))
          (NativeRustcX64.Sym.lit 0),
        true)],
    xorIProW.S0, .out t.lEndD⟩,
  ⟨[(NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.and)
            (Width.W64)
            (NativeRustcX64.Sym.reg (Reg64.r15))
            (NativeRustcX64.Sym.reg (Reg64.r15)))
          (NativeRustcX64.Sym.lit 0),
        false)],
    xorIProW.S1, .at 11⟩]


/-- A walk's leaves, `XOR`'s states and table `t`'s labels. -/
def Tbl.iHeadLv (t : Tbl) : List Leaf := [
  ⟨[(NativeRustcX64.SBool.not
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.ult)
            (Width.W64)
            (NativeRustcX64.Sym.reg (Reg64.rdi))
            (NativeRustcX64.Sym.load 1 8 8)),
        true)],
    xorIHeadW.S0, .out t.lPanicT⟩,
  ⟨[(NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.and)
            (Width.W64)
            (NativeRustcX64.Sym.load 3 8 8)
            (NativeRustcX64.Sym.load 3 8 8))
          (NativeRustcX64.Sym.lit 0),
        true),
       (NativeRustcX64.SBool.not
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.ult)
            (Width.W64)
            (NativeRustcX64.Sym.reg (Reg64.rdi))
            (NativeRustcX64.Sym.load 1 8 8)),
        false)],
    xorIHeadW.S1, .at 7⟩,
  ⟨[(NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.and)
            (Width.W64)
            (NativeRustcX64.Sym.load 3 8 8)
            (NativeRustcX64.Sym.load 3 8 8))
          (NativeRustcX64.Sym.lit 0),
        false),
       (NativeRustcX64.SBool.not
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.ult)
            (Width.W64)
            (NativeRustcX64.Sym.reg (Reg64.rdi))
            (NativeRustcX64.Sym.load 1 8 8)),
        false)],
    xorIHeadW.S2, .at 32⟩]


/-- A walk's leaves, `XOR`'s states and table `t`'s labels. -/
def Tbl.iRowLv (t : Tbl) : List Leaf := [
  ⟨[(NativeRustcX64.SBool.or
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.ult)
            (Width.W64)
            (NativeRustcX64.Sym.reg (Reg64.rsi))
            (NativeRustcX64.Sym.load 0 0 4))
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.eq)
            (Width.W64)
            (NativeRustcX64.Sym.reg (Reg64.rsi))
            (NativeRustcX64.Sym.load 0 0 4)),
        true)],
    xorIRowW.S0, .out t.lPanicPc⟩,
  ⟨[(NativeRustcX64.SBool.not
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.ult)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.shr)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.r8))
              (NativeRustcX64.Sym.lit 14))
            (NativeRustcX64.Sym.load 1 8 8)),
        true),
       (NativeRustcX64.SBool.or
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.ult)
            (Width.W64)
            (NativeRustcX64.Sym.reg (Reg64.rsi))
            (NativeRustcX64.Sym.load 0 0 4))
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.eq)
            (Width.W64)
            (NativeRustcX64.Sym.reg (Reg64.rsi))
            (NativeRustcX64.Sym.load 0 0 4)),
        false)],
    xorIRowW.S1, .out t.lPanicChunk⟩,
  ⟨[(NativeRustcX64.SBool.not
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.eq)
            (Width.W64)
            (NativeRustcX64.Sym.ptr 0 24)
            (NativeRustcX64.Sym.reg (Reg64.rbx))),
        true),
       (NativeRustcX64.SBool.not
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.ult)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.shr)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.r8))
              (NativeRustcX64.Sym.lit 14))
            (NativeRustcX64.Sym.load 1 8 8)),
        false),
       (NativeRustcX64.SBool.or
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.ult)
            (Width.W64)
            (NativeRustcX64.Sym.reg (Reg64.rsi))
            (NativeRustcX64.Sym.load 0 0 4))
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.eq)
            (Width.W64)
            (NativeRustcX64.Sym.reg (Reg64.rsi))
            (NativeRustcX64.Sym.load 0 0 4)),
        false)],
    xorIRowW.S2, .at 32⟩,
  ⟨[(NativeRustcX64.SBool.not
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.eq)
            (Width.W64)
            (NativeRustcX64.Sym.ptr 0 24)
            (NativeRustcX64.Sym.reg (Reg64.rbx))),
        false),
       (NativeRustcX64.SBool.not
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.ult)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.shr)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.r8))
              (NativeRustcX64.Sym.lit 14))
            (NativeRustcX64.Sym.load 1 8 8)),
        false),
       (NativeRustcX64.SBool.or
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.ult)
            (Width.W64)
            (NativeRustcX64.Sym.reg (Reg64.rsi))
            (NativeRustcX64.Sym.load 0 0 4))
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.eq)
            (Width.W64)
            (NativeRustcX64.Sym.reg (Reg64.rsi))
            (NativeRustcX64.Sym.load 0 0 4)),
        false)],
    xorIRowW.S2, .at 7⟩]


/-- A walk's leaves, `XOR`'s states and table `t`'s labels. -/
def Tbl.iNextLv (t : Tbl) : List Leaf := [
  ⟨[(NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.add)
            (Width.W64)
            (NativeRustcX64.Sym.reg (Reg64.rdi))
            (NativeRustcX64.Sym.lit 1))
          (NativeRustcX64.Sym.reg (Reg64.r15)),
        true)],
    xorINextW.S0, .out t.lEndD⟩,
  ⟨[(NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.add)
            (Width.W64)
            (NativeRustcX64.Sym.reg (Reg64.rdi))
            (NativeRustcX64.Sym.lit 1))
          (NativeRustcX64.Sym.reg (Reg64.r15)),
        false)],
    xorINextW.S0, .at 11⟩]


theorem Tbl.wIPro : ∀ t : Tbl, t.D →
    run t.iseg (jumpTable t.iseg) cutsD 0 frameI = some t.iProLv
  | .xor, _ => xorIProW.trans rfl | .mul, _ => mulIProW.trans rfl
  | .deref, _ => derefIProW.trans rfl | .jump, _ => jumpIProW.trans rfl
  | .set, h => absurd h (by unfold Tbl.D; decide) | .kec, h => absurd h (by unfold Tbl.D; decide)

theorem Tbl.wIHead : ∀ t : Tbl, t.D →
    run t.iseg (jumpTable t.iseg) cutsD 11 headD = some t.iHeadLv
  | .xor, _ => xorIHeadW.trans rfl | .mul, _ => mulIHeadW.trans rfl
  | .deref, _ => derefIHeadW.trans rfl | .jump, _ => jumpIHeadW.trans rfl
  | .set, h => absurd h (by unfold Tbl.D; decide) | .kec, h => absurd h (by unfold Tbl.D; decide)

theorem Tbl.wIRow : ∀ t : Tbl, t.D →
    run t.iseg (jumpTable t.iseg) cutsD 32 rowSD = some t.iRowLv
  | .xor, _ => xorIRowW.trans rfl | .mul, _ => mulIRowW.trans rfl
  | .deref, _ => derefIRowW.trans rfl | .jump, _ => jumpIRowW.trans rfl
  | .set, h => absurd h (by unfold Tbl.D; decide) | .kec, h => absurd h (by unfold Tbl.D; decide)

theorem Tbl.wINext : ∀ t : Tbl, t.D →
    run t.iseg (jumpTable t.iseg) cutsD 7 nextD = some t.iNextLv
  | .xor, _ => xorINextW.trans rfl | .mul, _ => mulINextW.trans rfl
  | .deref, _ => derefINextW.trans rfl | .jump, _ => jumpINextW.trans rfl
  | .set, h => absurd h (by unfold Tbl.D; decide) | .kec, h => absurd h (by unfold Tbl.D; decide)


/-! ## The loop's states -/

/-- The machine `m` with RSP `F + 48`: its scratch stack of 16 bytes is the spill slot at `F + 32`,
so the trampolines' loop invariant (`MemAt`) holds memory outside the slot. -/
def spillM (F : BitVec 64) (m : MachineData) : MachineData :=
  { m with regs := m.regs.set64 .rsp (F + 48#64) }

theorem spillM_scratch {F : BitVec 64} {m : MachineData} {q : BitVec 64} :
    scratch (spillM F m) 16 q ↔ InRange (slot F 32) 16 q := by
  unfold scratch rspOf spillM slot
  rw [get64_set64_self, show F + 48#64 - BitVec.ofNat 64 16 = F + BitVec.ofNat 64 32 by bv_omega]

theorem spillM_scratchRet {F : BitVec 64} {m : MachineData} {q : BitVec 64} :
    scratchRet (spillM F m) 16 q ↔ InRange (slot F 32) 24 q := by
  unfold scratchRet rspOf spillM slot
  rw [get64_set64_self, show F + 48#64 - BitVec.ofNat 64 16 = F + BitVec.ofNat 64 32 by bv_omega]

section
variable [Kraken.Labels]

/-- What a `Drow` table's inline path takes, at `Tbl.lInline` with memory `m0`'s: the job's layout
`L` and its invariant (`AppendInv`, its environment at `F + 96`), the tasks' ranges consecutive, the
frame data memory, 16-aligned and none of the job's bytes. -/
structure InCtxD (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) : Prop where
  hc : Consecutive L.pos L.len
  inv : AppendInv .drow L m0.dmem
  data : L.data = slot F 96
  frameMapped : Mapped m0.dmem (F - 8#64) 176
  frameNw : NoWrap (F - 8#64) 176
  align : F.toNat % 16 = 0
  frJ : ∀ q, InRange (F - 8#64) 176 q → ¬ L.J .drow q

/-- What the loops keep at task `t`: RSP the frame, the direction flag clear, RAX the environment's
word, RDI `t`, R15 the task count. -/
structure IRegsD (L : AppendLayout) (F : BitVec 64) (t : Nat) (m : MachineData) : Prop where
  rsp : reg m .rsp = F
  df : m.df = false
  rax : reg m .rax = L.e
  rdi : reg m .rdi = BitVec.ofNat 64 t
  r15 : reg m .r15 = BitVec.ofNat 64 L.n

end

section
variable [Host]

/-- Task `t`'s head, memory `m0`'s with the tasks before it, outside the spill slot. -/
def IOuterD (k : Nat) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (t : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 11) ∧ IRegsD L F t st.data ∧ Kept m0.dmem st.data.dmem ∧
    MemAt (spillM F m0) 16 (doneTo .drow L 0 t 0 m0.dmem) st.data.dmem

/-- Row `j` of task `t`: the chunk addresses' `Vec` in R9, the part's offsets in R10, their count in
RSI, the source row in R11, the source chunk's end in RBX, the row's index in R8. -/
def IInnerD (k : Nat) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (t j : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 32) ∧ IRegsD L F t st.data ∧ reg st.data .r9 = L.dv ∧
    reg st.data .r10 = L.offs t ∧ reg st.data .rsi = BitVec.ofNat 64 (L.m t) ∧
    reg st.data .r11 = L.srcRow .drow t j ∧
    reg st.data .rbx = L.src t + BitVec.ofNat 64 (24 * L.len t) ∧
    reg st.data .r8 = BitVec.ofNat 64 (L.pos t + j) ∧ Kept m0.dmem st.data.dmem ∧
    MemAt (spillM F m0) 16 (doneTo .drow L 0 t j m0.dmem) st.data.dmem

/-- Task `t`'s end. -/
def INextD (k : Nat) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (t : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 7) ∧ IRegsD L F t st.data ∧ Kept m0.dmem st.data.dmem ∧
    MemAt (spillM F m0) 16 (doneTo .drow L 0 (t + 1) 0 m0.dmem) st.data.dmem

end

section
variable [Kraken.Labels]

/-- At the inline path's end (`Tbl.lEndD`), the tasks done: RSP the frame, the direction flag clear,
memory `m0`'s kept mapped, with all the tasks' rows outside the spill slot. -/
def IDoneD (tb : Tbl) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (st : MachineState) :
    Prop :=
  st.pc = Kraken.label! tb.lEndD ∧ reg st.data .rsp = F ∧ st.data.df = false ∧
    Kept m0.dmem st.data.dmem ∧ MemAt (spillM F m0) 16 (doneTo .drow L 0 L.n 0 m0.dmem) st.data.dmem

omit [Kraken.Labels] in
/-- The spill slot holds none of the job's bytes. -/
theorem InCtxD.hJ {L : AppendLayout} {F : BitVec 64} {m0 : MachineData} (h : InCtxD L F m0) :
    ∀ p, scratchRet (spillM F m0) 16 p → ¬ L.J .drow p := fun p hp ↦ by
  rw [spillM_scratchRet, show slot F 32 = F - 8#64 + BitVec.ofNat 64 40 by unfold slot; bv_omega] at hp
  exact h.frJ p (inRange_shift hp (by decide) (by decide))
end

/-! ## The blocks -/

section
variable [Host] {k : Nat} {tb : Tbl} {L : AppendLayout} {F : BitVec 64} {m0 : MachineData}

/-- **The inline path's entry**: no task to the end, else to task `0`'s head. -/
theorem ind_pro (htb : tb.D) (hp : Placed tb.iseg k) (h : InCtxD L F m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 0)) (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false)
    (hr15 : reg st.data .r15 = BitVec.ofNat 64 L.n) (hn64 : L.n < 2 ^ 64)
    (hd : st.data.dmem = m0.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ if L.n = 0 then IDoneD tb L F m0 st'
      else IOuterD k L F m0 0 st') st := by
  have hwf := frameEnvI_wf (m := st.data) (by rw [hd]; exact h.frameMapped) h.frameNw
  have hmem : (frameEnvI F st.data).mem0 = m0.dmem := hd
  have hL96 : (frameEnvI F st.data).load 0 104 8 = L.e := by
    rw [frame_load rfl rfl (by rw [hmem, ← h.data]; exact h.inv.env.data), ofNat_toNat']
  have hc0 : CmpOp.eq.apply Width.W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 L.n) (BitVec.ofNat 64 L.n))
      (BitVec.ofNat 64 0) = decide (L.n = 0) := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    exact eq_apply hn64 (by decide)
  have hdone0 : ∀ d : DataMem, d = m0.dmem → MemAt (spillM F m0) 16 (doneTo .drow L 0 0 0 m0.dmem) d :=
    fun d e q _ ↦ by rw [e, show doneTo .drow L 0 0 0 m0.dmem = m0.dmem by simp [doneTo]]
  have hr15' : (frameEnvI F st.data).regs .r15 = BitVec.ofNat 64 L.n := hr15
  refine walk_then hp (Tbl.wIPro tb htb) hwf ⟨trivial, trivial, trivial⟩ hpc (frameEnvI_match hrsp)
    ⟨?_, ?_, trivial⟩
  · -- No task.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, hr15', hc0, and_true, decide_eq_true_eq] at hcs
    have hdm : d.dmem = m0.dmem := (hm'.dmem_eq_ro hwf rfl).trans hmem
    refine .done _ ?_
    simp only [hcs, ↓reduceIte]
    refine ⟨hpc', (hm'.regs .rsp (.ptr 0 8) rfl).trans (fb_add8 F), hm'.df.trans hdf,
      fun q hq ↦ by rw [hdm]; exact hq, ?_⟩
    rw [hcs]
    exact hdone0 _ hdm
  · -- Task `0`'s head.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, hr15', hc0, and_true] at hcs
    have hcs' : ¬ L.n = 0 := of_decide_eq_false hcs
    have hdm : d.dmem = m0.dmem := (hm'.dmem_eq_ro hwf rfl).trans hmem
    refine .done _ ?_
    simp only [hcs', ↓reduceIte]
    exact ⟨hpc', ⟨(hm'.regs .rsp (.ptr 0 8) rfl).trans (fb_add8 F), hm'.df.trans hdf,
      (hm'.regs .rax (.load 0 104 8) rfl).trans hL96, hm'.regs .rdi (.lit 0) rfl,
      (hm'.regs .r15 (.reg .r15) rfl).trans hr15⟩, fun q hq ↦ by rw [hdm]; exact hq, hdone0 _ hdm⟩


/-- **A task's head**, as `in_head`: to the task's end for an empty task, else to its first row. -/
theorem ind_head (htb : tb.D) (hp : Placed tb.iseg k) (h : InCtxD L F m0) {t : Nat} (ht : t < L.n)
    {st : MachineState} (hs : IOuterD k L F m0 t st) :
    Eventually (step1 Host.exe) (fun st' ↦ if L.len t = 0 then INextD k L F m0 t st'
      else IInnerD k L F m0 t 0 st') st := by
  obtain ⟨hpc, hx, hk, hm⟩ := hs
  have hd := envAt_of_memAt h.hc h.inv h.hJ hm
  have hf := h.inv.fits
  let env : Env := { Env.ofMachine st.data [(L.e, 16), (L.tv + 8#64, 16), (L.te t, 32),
    (L.cv t + 8#64, 16)] with roRegions := [0, 1, 2, 3] }
  have e8 : ∀ a : BitVec 64, a + 8#64 + 8#64 = a + 16#64 := fun a ↦ by
    rw [BitVec.add_assoc]; rfl
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨mapped16 hd.tasks.1 hd.dst.1, hf.e⟩,
      ⟨mapped16 hd.tasksBuf.1 (by rw [e8]; exact hd.tasksLen.1), hf.tv⟩,
      ⟨mapped32 (hd.taskChunk t ht).1 (hd.taskOffs t ht).1 (hd.taskM t ht).1
        (hd.taskPos t ht).1, hf.te t ht⟩,
      ⟨mapped16 (hd.srcBuf t ht).1 (by rw [e8]; exact (hd.srcLen t ht).1), hf.cv t ht⟩,
      trivial⟩ ?_
    intro r r' b b' n n' hr _ h1 _
    have : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (by simp only [env, List.mem_cons, List.not_mem_nil]; omega) hr
  have hb0 : env.base 0 = L.e := rfl
  have hb1 : env.base 1 = L.tv + 8#64 := rfl
  have hb2 : env.base 2 = L.te t := rfl
  have hb3 : env.base 3 = L.cv t + 8#64 := rfl
  have htv : env.load 0 0 8 = L.tv := by
    rw [eval_load (v := L.tv.toNat) (by rw [hb0, add_ofNat_zero]; exact hd.tasks), ofNat_toNat']
  have hdv : env.load 0 8 8 = L.dv := by
    rw [eval_load (v := L.dv.toNat) (by rw [hb0]; exact hd.dst), ofNat_toNat']
  have htp : env.load 1 0 8 = L.tp := by
    rw [eval_load (v := L.tp.toNat) (by rw [hb1, add_ofNat_zero]; exact hd.tasksBuf),
      ofNat_toNat']
  have hn : env.load 1 8 8 = BitVec.ofNat 64 L.n :=
    eval_load (by rw [hb1, show BitVec.ofNat 64 8 = 8#64 from rfl, e8]; exact hd.tasksLen)
  have hcv : env.load 2 0 8 = L.cv t := by
    rw [eval_load (v := (L.cv t).toNat) (by rw [hb2, add_ofNat_zero]; exact hd.taskChunk t ht),
      ofNat_toNat']
  have hoffs : env.load 2 8 8 = L.offs t := by
    rw [eval_load (v := (L.offs t).toNat) (by rw [hb2]; exact hd.taskOffs t ht), ofNat_toNat']
  have hmm : env.load 2 16 8 = BitVec.ofNat 64 (L.m t) :=
    eval_load (by rw [hb2]; exact hd.taskM t ht)
  have hpos : env.load 2 24 8 = BitVec.ofNat 64 (L.pos t) :=
    eval_load (by rw [hb2]; exact hd.taskPos t ht)
  have hsrc : env.load 3 0 8 = L.src t := by
    rw [eval_load (v := (L.src t).toNat) (by rw [hb3, add_ofNat_zero]; exact hd.srcBuf t ht),
      ofNat_toNat']
  have hlen : env.load 3 8 8 = BitVec.ofNat 64 (L.len t) :=
    eval_load (by rw [hb3, show BitVec.ofNat 64 8 = 8#64 from rfl, e8]; exact hd.srcLen t ht)
  have hn64 : L.n < 2 ^ 64 := lt_of_wordAt hd.tasksLen
  have hlen64 : L.len t < 2 ^ 64 := lt_of_wordAt (hd.srcLen t ht)
  have hrdi : env.regs .rdi = BitVec.ofNat 64 t := hx.rdi
  have ht64 : t < 2 ^ 64 := by omega
  have hm0 : Match env headD st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, trivial⟩
    · show reg st.data .rax = L.e + BitVec.ofInt 64 0
      rw [hx.rax, add_ofInt_zero]
    · show env.load 0 0 8 = L.tv + 8#64 + BitVec.ofInt 64 (-8)
      rw [htv, add_ofInt_neg8]
    · show teI.eval env = L.te t + BitVec.ofInt 64 0
      simp only [teI, Sym.eval]
      rw [htp, hrdi, shl_apply _ _ (by decide), add_apply, add_ofInt_zero]
      rfl
    · show env.load 2 0 8 = L.cv t + 8#64 + BitVec.ofInt 64 (-8)
      rw [hcv, add_ofInt_neg8]
  have keep : ∀ {d : MachineData} {S' : SState}, Match env S' d → S'.reg .rsp = some (.reg .rsp) →
      S'.reg .rdi = some (.reg .rdi) → S'.reg .rax = some (.ptr 0 0) →
      S'.reg .r15 = some (.reg .r15) → IRegsD L F t d :=
    fun hm' h1 h2 h3 h4 ↦ ⟨(hm'.regs .rsp _ h1).trans hx.rsp, hm'.df.trans hx.df,
      (hm'.regs .rax _ h3).trans (add_ofInt_zero _), (hm'.regs .rdi _ h2).trans hx.rdi,
      (hm'.regs .r15 _ h4).trans hx.r15⟩
  refine walk_then hp (Tbl.wIHead tb htb) hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨?_, ?_, ?_, trivial⟩
  · -- `t` past the task count: the bounds check's panic, unreachable.
    rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [hrdi, hn, ult_apply ht64 hn64, decide_eq_true ht] at hc1
    cases hc1
  · -- An empty task.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    have h0 : L.len t = 0 := by
      simp only [SBool.eval, Sym.eval] at hc1
      rw [hlen] at hc1
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, CmpOp.apply, beq_iff_eq] at hc1
      have := congrArg BitVec.toNat hc1
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64] at this
      exact this
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine .done _ ?_
    simp only [h0, ↓reduceIte]
    refine ⟨rfl, keep hm' rfl rfl rfl rfl, by rw [hdm]; exact hk, ?_⟩
    rw [hdm, ← doneTo_next (Nat.zero_le t) ht, h0]
    exact hm
  · -- A task with rows.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    have h0 : L.len t ≠ 0 := by
      intro h0
      simp only [SBool.eval, Sym.eval] at hc1
      rw [hlen, h0] at hc1
      exact absurd hc1 (by decide)
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine .done _ ?_
    simp only [h0, ↓reduceIte]
    refine ⟨rfl, keep hm' rfl rfl rfl rfl, (hm'.regs .r9 (.load 0 8 8) rfl).trans hdv,
      (hm'.regs .r10 (.load 2 8 8) rfl).trans hoffs, (hm'.regs .rsi (.load 2 16 8) rfl).trans hmm,
      ?_, ?_, ?_, by rw [hdm]; exact hk, by rw [hdm]; exact hm⟩
    · rw [show reg d .r11 = _ from hm'.regs .r11 (.load 3 0 8) rfl]
      show env.load 3 0 8 = _
      rw [hsrc]
      simp [AppendLayout.srcRow]
    · rw [show reg d .rbx = _ from hm'.regs .rbx (.bin .add .W64 (.load 3 0 8)
        (.bin .mul .W64 (.bin .add .W64 (.load 3 8 8) (.bin .mul .W64 (.load 3 8 8) (.lit 2)))
          (.lit 8))) rfl]
      simp only [Sym.eval]
      rw [hsrc, hlen, mul_apply, add_ofNat_apply, mul_apply, add_apply]
      congr 2
      omega
    · rw [show reg d .r8 = _ from hm'.regs .r8 (.load 2 24 8) rfl]
      show env.load 2 24 8 = _
      rw [hpos, Nat.add_zero]

/-- **The tasks' loop's end**: `t + 1` against the task count in R15; to the end past the last task,
else to the next task's head. -/
theorem ind_next (htb : tb.D) (hp : Placed tb.iseg k) (hn64 : L.n < 2 ^ 64) {t : Nat} (ht : t < L.n)
    {st : MachineState} (hs : INextD k L F m0 t st) :
    Eventually (step1 Host.exe) (fun st' ↦ if t + 1 = L.n then IDoneD tb L F m0 st'
      else IOuterD k L F m0 (t + 1) st') st := by
  obtain ⟨hpc, hx, hk, hm⟩ := hs
  have hwf := (Env.wf_nil st.data).toWFRo
  have hrdi1 : (Sym.bin .add .W64 (.reg .rdi) (.lit 1)).eval (Env.ofMachine st.data []) =
      BitVec.ofNat 64 (t + 1) := by
    simp only [Sym.eval, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .rdi = _ from hx.rdi, add_apply, BitVec.ofNat_add]
  have hcond : ∀ b : Bool, CondsOk (Env.ofMachine st.data [])
      [(SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.reg .r15), b)] →
      decide (t + 1 = L.n) = b := fun b hcs ↦ by
    simp only [CondsOk, AllOf, SBool.eval, and_true] at hcs
    rw [hrdi1] at hcs
    simp only [Sym.eval, Env.ofMachine_regs] at hcs
    rw [show st.data.regs.get64 .r15 = _ from hx.r15, eq_apply (by omega) hn64] at hcs
    exact hcs
  have hdm : ∀ {d : MachineData}, Match (Env.ofMachine st.data []) xorINextW.S0 d →
      d.dmem = st.data.dmem := fun hm' ↦ hm'.dmem_eq_ro hwf rfl
  refine walk_then hp (Tbl.wINext tb htb) hwf ⟨trivial, trivial, trivial⟩ hpc (match_nil st.data)
    ⟨?_, ?_, trivial⟩
  · -- Past the last task.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    have he : t + 1 = L.n := of_decide_eq_true (hcond true hcs)
    refine .done _ ?_
    simp only [he, ↓reduceIte]
    refine ⟨hpc', (hm'.regs .rsp (.reg .rsp) rfl).trans hx.rsp, hm'.df.trans hx.df,
      by rw [show d.dmem = _ from hdm hm']; exact hk, ?_⟩
    show MemAt _ 16 _ d.dmem
    rw [hdm hm', ← he]
    exact hm
  · -- The next task's head.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    have he : ¬ t + 1 = L.n := of_decide_eq_false (hcond false hcs)
    refine .done _ ?_
    simp only [he, ↓reduceIte]
    refine ⟨hpc', ⟨(hm'.regs .rsp (.reg .rsp) rfl).trans hx.rsp, hm'.df.trans hx.df,
      (hm'.regs .rax (.reg .rax) rfl).trans hx.rax, (hm'.regs .rdi _ rfl).trans hrdi1,
      (hm'.regs .r15 (.reg .r15) rfl).trans hx.r15⟩, by rw [show d.dmem = _ from hdm hm']; exact hk, ?_⟩
    show MemAt _ 16 _ d.dmem
    rw [hdm hm']
    exact hm


/-- **A row**, as the trampoline's (`Drow.row_spec`): source row `j` copied to the table's row
`pos t + j` through the spill slot at `F + 32`, both bounds checks passing; to the next row, or to
the task's end after its last. -/
theorem ind_row (htb : tb.D) (hp : Placed tb.iseg k) (h : InCtxD L F m0) {t j : Nat} (ht : t < L.n)
    (hj : j < L.len t) {st : MachineState} (hs : IInnerD k L F m0 t j st) :
    Eventually (step1 Host.exe) (fun st' ↦ if j + 1 = L.len t then INextD k L F m0 t st'
      else IInnerD k L F m0 t (j + 1) st') st := by
  obtain ⟨hpc, hx, hr9, hr10, hrsi, hr11, hrbx, hr8, hk, hm⟩ := hs
  have hc := h.hc
  have hJ := h.hJ
  have hd := envAt_of_memAt hc h.inv hJ hm
  have hf := h.inv.fits
  obtain ⟨pc, br, off, hpcw, hbrw, hlt, hoffw, hbytes⟩ := hd.rows t ht j hj
  have hle : L.pos t + L.len t ≤ L.pos L.n := hc.le ht
  have he : L.pos t + j < L.pos L.n := by omega
  have he0 : L.pos 0 ≤ L.pos t + j := Nat.le_trans (hc.pos_zero_le t) (Nat.le_add_right _ _)
  have he64 : L.pos t + j < 2 ^ 64 := Nat.lt_trans he hf.pos
  have hcf := hf.chunk _ he0 he
  have hm64 : L.m t < 2 ^ 64 := lt_of_wordAt (hd.taskM t ht)
  have hch64 : L.chunks < 2 ^ 64 := lt_of_wordAt hd.dstLen
  have hpc32 : pc < 2 ^ 32 := by rw [← hpcw.2]; exact wordOf_lt' _ _ 4
  have hsrcNW : (L.src t).toNat + 24 * L.len t ≤ 2 ^ 64 := hf.src t ht
  let e := L.pos t + j
  let c := e / 16384
  -- The spill slot, the scratch stack of `spillM`.
  have hslot : ∀ q, InRange (slot F 32) 16 q → scratch (spillM F m0) 16 q :=
    fun q hq ↦ spillM_scratch.mpr hq
  have hfnw := h.frameNw
  unfold NoWrap at hfnw
  have hs32 : slot F 32 = F - 8#64 + BitVec.ofNat 64 40 := by unfold slot; bv_omega
  have hslotNw : NoWrap (slot F 32) 16 := by
    unfold NoWrap
    rw [hs32, toNat_add_ofNat _ _ (by omega)]
    omega
  have hslotM : Mapped st.data.dmem (slot F 32) 16 := fun i hi ↦ by
    have := h.frameMapped (40 + i) (by omega)
    rw [hs32, add_ofNat_add_ofNat]
    exact hk _ this
  let env : Env := rowEnv .drow L st.data t j pc [(slot F 32, 16)]
  have hwf : env.WFRo := rowEnv_wf (rowRegs_ok hc h.inv hJ hm ht hj hoffw hlt he0 he hcf)
    (row_aparts h.inv ht hj hlt he0 he hcf) (.inr ⟨(slot F 32, 16), rfl, hslotM, hslotNw,
      fun y hy ↦ apart_of_not_inRange (Nat.succ_pos _) (rowRegs_pos y hy) fun i hi hin ↦
        hJ _ (scratchRet_of_scratch (hslot _ hin)) (rowRegs_J h.inv ht hj hlt he0 he hcf y hy i hi)⟩)
  obtain ⟨hdp, hchunks, hcp⟩ := rowEnv_loads (L := L) (pc := pc) (extra := [(slot F 32, 16)]) hd hcf
  have hb5 : env.base 5 = slot F 32 := rfl
  have hl0 : env.load 0 0 4 = BitVec.ofNat 64 pc := eval_load hpcw
  have hr10' : env.regs .r10 = L.offs t := hr10
  have hrsi' : env.regs .rsi = BitVec.ofNat 64 (L.m t) := hrsi
  have hr8' : env.regs .r8 = BitVec.ofNat 64 e := hr8
  have hrbx' : env.regs .rbx = L.src t + BitVec.ofNat 64 (24 * L.len t) := hrbx
  have hshr : BinOp.apply .shr .W64 (BitVec.ofNat 64 e) (BitVec.ofNat 64 14) = BitVec.ofNat 64 c :=
    shr_apply he64 14 (by decide)
  have hidx : (idxD.eval env) = BitVec.ofNat 64 (e % 16384) := by
    simp only [idxD, Sym.eval]
    rw [hr8']
    exact and32_eval he64
  have hm0 : Match env rowSD st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ trivial
      ⟨?_, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
    · show reg st.data .r11 = L.srcRow .drow t j + BitVec.ofInt 64 0
      rw [hr11, add_ofInt_zero]
    · show reg st.data .r9 = L.dv + 8#64 + BitVec.ofInt 64 (-8)
      rw [hr9, add_ofInt_neg8]
    · show reg st.data .rsp = slot F 32 + BitVec.ofInt 64 (-32)
      rw [hx.rsp]
      unfold slot
      bv_omega
    · show (BinOp.apply .and .W64 (env.base 5 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
      rw [hb5, add_ofInt_zero]
      have hal := h.align
      have h32 : (slot F 32).toNat = F.toNat + 32 := by
        unfold slot
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hfnw
        omega
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
      rw [show 15 % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, h32]
      omega
    · show offD.eval env = L.offs t + BitVec.ofNat 64 (4 * pc) + BitVec.ofInt 64 0
      simp only [offD, Sym.eval]
      rw [hr10', hl0, mul_apply, add_apply, add_ofInt_zero, Nat.mul_comm]
    · show dpD.eval env = L.dp + BitVec.ofNat 64 (8 * c) + BitVec.ofInt 64 0
      simp only [dpD, Sym.eval]
      rw [hdp, hr8', hshr, mul_apply, add_apply, add_ofInt_zero, Nat.mul_comm]
    · show rowD.eval env = rowAddr .drow L.chunkPtr e + BitVec.ofInt 64 0
      simp only [rowD, Sym.eval]
      rw [hcp, hidx, mul_apply, add_ofNat_apply, mul_apply, add_apply, add_ofInt_zero]
      show _ = L.chunkPtr c + BitVec.ofNat 64 (24 * (e % 16384))
      congr 2
      omega
  -- The step's writes: the row's bytes and the slot's.
  have post : ∀ (S' : SState) (st' : MachineState), Match env S' st'.data →
      rowOk .drow S'.mem = true → writesIn [4, 5] S' = true →
      (∀ r ∈ [Reg64.rax, .rdi, .r15], S'.reg r = some (.reg r)) →
      S'.reg .rsp = some (.ptr 5 (-32)) →
      IRegsD L F t st'.data ∧ Kept m0.dmem st'.data.dmem ∧
        MemAt (spillM F m0) 16 (doneTo .drow L 0 t (j + 1) m0.dmem) st'.data.dmem := by
    intro S' st' hm' hok hwi hkeep hrsp
    have hk' : ∀ r ∈ [Reg64.rax, .rdi, .r15], reg st'.data r = reg st.data r :=
      fun r hr ↦ hm'.regs r (.reg r) (hkeep r hr)
    refine ⟨⟨(hm'.regs .rsp _ hrsp).trans ?_, hm'.df.trans hx.df, (hk' .rax (by simp)).trans hx.rax,
      (hk' .rdi (by simp)).trans hx.rdi, (hk' .r15 (by simp)).trans hx.r15⟩,
      fun p hp ↦ hm'.kept_ro hwf p (hk p hp),
      row_post hm' hwf he hm hok hwi (fun r hr h4 b sz hb ↦ ?_) hbrw hoffw hbytes⟩
    · show slot F 32 + BitVec.ofInt 64 (-32) = F
      unfold slot
      bv_omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact absurd rfl h4
      · change (rowRegs .drow L t j pc ++ [(slot F 32, 16)])[5]? = some (b, sz) at hb
        simp only [rowRegs, List.cons_append, List.nil_append, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact hslot
  have hsrc1 : L.srcRow .drow t j + BitVec.ofInt 64 24 =
      L.src t + BitVec.ofNat 64 (24 * (j + 1)) := by
    show L.src t + BitVec.ofNat 64 (24 * j) + BitVec.ofInt 64 24 = _
    rw [show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 by decide, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.mul_succ]
  have hend : (SBool.cmp .eq .W64 (.ptr 0 24) (.reg .rbx)).eval env = decide (j + 1 = L.len t) := by
    have hlhs : (Sym.ptr 0 24).eval env = BitVec.ofNat 64 ((L.src t).toNat + 24 * (j + 1)) := by
      show env.base 0 + BitVec.ofInt 64 24 = _
      rw [show env.base 0 = L.srcRow .drow t j from rfl, hsrc1, ← ofNat_toNat' (L.src t),
        ← BitVec.ofNat_add, ofNat_toNat']
    have hrhs : (Sym.reg .rbx).eval env = BitVec.ofNat 64 ((L.src t).toNat + 24 * L.len t) := by
      show env.regs .rbx = _
      rw [hrbx', ← ofNat_toNat' (L.src t), ← BitVec.ofNat_add, ofNat_toNat']
    show CmpOp.apply .eq .W64 ((Sym.ptr 0 24).eval env) ((Sym.reg .rbx).eval env) = _
    have hlt1 : 24 * (j + 1) ≤ 24 * L.len t := Nat.mul_le_mul_left 24 (by omega)
    rw [hlhs, hrhs, eq_apply_le (by omega) (by omega) (by omega) (by omega)]
    simp only [decide_eq_decide]
    omega
  refine walk_then hp (Tbl.wIRow tb htb) hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- The pc past the part's offsets: the bounds check's panic, unreachable.
    rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [hrsi', hl0, ult_apply hm64 (by omega), eq_apply hm64 (by omega)] at hc1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc1
    omega
  · -- The row's chunk past the table's chunks: the bounds check's panic, unreachable.
    rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [hr8', hshr, hchunks, ult_apply (by omega) hch64, decide_eq_true hcf] at hc1
    cases hc1
  · -- The next row.
    rintro ⟨d, pc'⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [show (SBool.not (.cmp .eq .W64 (.ptr 0 24) (.reg .rbx))).eval env =
      !decide (j + 1 = L.len t) by rw [SBool.eval, hend]] at hc1
    have hne : ¬ j + 1 = L.len t := by simpa using hc1
    obtain ⟨hx', hk', hm''⟩ := post _ ⟨d, _⟩ hm' (by decide) (by decide) (by decide) rfl
    refine .done _ ?_
    simp only [hne, ↓reduceIte]
    refine ⟨rfl, hx', (hm'.regs .r9 (.ptr 1 (-8)) rfl).trans (add_ofInt_neg8 _),
      (hm'.regs .r10 (.reg .r10) rfl).trans hr10, (hm'.regs .rsi (.reg .rsi) rfl).trans hrsi, ?_,
      (hm'.regs .rbx (.reg .rbx) rfl).trans hrbx, ?_, hk', hm''⟩
    · rw [show reg d .r11 = _ from hm'.regs .r11 (.ptr 0 24) rfl]
      exact hsrc1
    · rw [show reg d .r8 = _ from hm'.regs .r8 (.bin .add .W64 (.reg .r8) (.lit 1)) rfl]
      simp only [Sym.eval]
      rw [hr8', add_apply, ← BitVec.ofNat_add]
      rfl
  · -- The task's last row.
    rintro ⟨d, pc'⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [show (SBool.not (.cmp .eq .W64 (.ptr 0 24) (.reg .rbx))).eval env =
      !decide (j + 1 = L.len t) by rw [SBool.eval, hend]] at hc1
    have he1 : j + 1 = L.len t := by simpa using hc1
    obtain ⟨hx', hk', hm''⟩ := post _ ⟨d, _⟩ hm' (by decide) (by decide) (by decide) rfl
    refine .done _ ?_
    simp only [he1, ↓reduceIte]
    refine ⟨rfl, hx', hk', ?_⟩
    rw [← doneTo_next (Nat.zero_le t) ht, ← he1]
    exact hm''

end


/-! ## The loop -/

section
variable [Host] {k : Nat} {tb : Tbl} {L : AppendLayout} {F : BitVec 64} {m0 : MachineData}

/-- **A `Drow` table's inline loops**: from the inline path's entry, every task's rows copied, to
its end. -/
theorem ind_loop (htb : tb.D) (hp : Placed tb.iseg k) (h : InCtxD L F m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 0)) (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false)
    (hr15 : reg st.data .r15 = BitVec.ofNat 64 L.n) (hn64 : L.n < 2 ^ 64)
    (hd : st.data.dmem = m0.dmem) : Eventually (step1 Host.exe) (IDoneD tb L F m0) st := by
  refine Eventually.bind (ind_pro htb hp h hpc hrsp hdf hr15 hn64 hd) fun st1 h1 ↦ ?_
  by_cases h0 : L.n = 0
  · rw [ite_eq_left h0] at h1
    exact .done _ h1
  rw [ite_eq_right h0] at h1
  exact claim_loop (len := L.len) (Outer := IOuterD k L F m0) (Inner := IInnerD k L F m0)
    (Next := INextD k L F m0) (fun t _ ht st hs ↦ ind_head htb hp h ht hs)
    (fun t j _ ht hj st hs ↦ ind_row htb hp h ht hj hs) (fun t _ ht st hs ↦ ind_next htb hp hn64 ht hs)
    0 (Nat.le_refl _) (by omega) st1 h1

end

/-- A `Drow` table keeps its task count in R15 at the inline path (`PNAt`). -/
theorem Tbl.pnAt_d [Kraken.Labels] {tb : Tbl} (htb : tb.D) {F : BitVec 64} {n : Nat} {m : MachineData}
    (h : PNAt tb F n m) : reg m .r15 = BitVec.ofNat 64 n ∧ n < 2 ^ 64 := by
  rcases htb with rfl | rfl | rfl | rfl <;> exact h

section
variable [Host]

/-- **A `Drow` table's inline path** (`XOR`, `MUL`, `DEREF`, `JUMP`; fewer than two tasks or threads,
`PInline`, memory `d0`): with the job's layout `L` (its environment at `F + 96`, its `n` tasks) and
its invariant in memory, the tasks' ranges consecutive and the rows apart, the frame data memory,
16-aligned and none of the job's bytes, and the pool `PoolAt` with its bytes, the workers' array and
the statics in no row and off the frame, the row-copy loops reach `Tbl.lEndD`, where the table's
`drain` path's join ends too: RSP `F`, the direction flag clear, the table's rows `pos 0` to `pos n`
their bytes and every other byte as before but the spill slot's 16 bytes at `F + 32` (`AppendBytes`),
data memory kept, and the pool between two dispatches. -/
theorem drow_inline (tb : Tbl) (htb : tb.D) {K0 : Nat} (hcode : Placed code K0) {F it : BitVec 64}
    {n C : Nat} {dp : BitVec 64} {T : Nat} {d0 : DataMem} {L : AppendLayout} {p wp : BitVec 64}
    {cell : BitVec 64} (hc : Consecutive L.pos L.len) (hr : RowsApart .drow L.chunkPtr (L.pos L.n) cell)
    (hL : L.data = slot F 96) (hLn : L.n = n) {st : MachineState}
    (h : PInline tb F it n C dp T d0 st) (hinv : AppendInv .drow L st.data.dmem)
    (hfm : Mapped st.data.dmem (F - 8#64) 176) (hfnw : NoWrap (F - 8#64) 176) (hal : F.toNat % 16 = 0)
    (hfr : ∀ q, InRange (F - 8#64) 176 q → ¬ L.J .drow q)
    (hpool : PoolAt p wp T st.data.dmem)
    (hpr : ∀ q, (InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨ Statics q) →
      OffRows .drow L q ∧ ¬ InRange (F - 8#64) 176 q) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! tb.lEndD ∧
      reg st'.data .rsp = F ∧ st'.data.df = false ∧
      AppendBytes .drow L.chunkPtr L.bytes L.pos L.n (InRange (slot F 32) 16) st.data.dmem
        st'.data.dmem ∧
      Kept st.data.dmem st'.data.dmem ∧ PoolAt p wp T st'.data.dmem) st := by
  obtain ⟨hpc, -, ⟨hrsp, hdf, -⟩, hpn⟩ := h
  obtain ⟨hr15, hn64⟩ := Tbl.pnAt_d htb hpn
  have hp := tb.iseg_placed htb hcode
  have hx : InCtxD L F st.data := ⟨hc, hinv, hL, hfm, hfnw, hal, hfr⟩
  refine Eventually.mono (ind_loop htb hp hx (hpc.trans (hp.label (tb.iseg_label htb))) hrsp hdf
    (hLn ▸ hr15) (hLn ▸ hn64) rfl) fun st' ⟨hpc', hrsp', hdf', hk, hm⟩ ↦ ?_
  -- Memory is the tasks in order, outside the spill slot.
  have hrun : ∀ q, ¬ InRange (slot F 32) 16 q → st'.data.dmem.get? q =
      (tasksRun (appendTask .drow L.chunkPtr L.bytes L.pos L.len L.n) L.n st.data.dmem).get? q :=
    fun q hq ↦ by
      rw [hm q (fun h ↦ hq (spillM_scratch.mp h)), doneTo_eff 0 L.n 0, appendEff, regionsEff_whole]
  have hab := appendBytes_of_tasksRun hc hr hrun
  have hs32 : slot F 32 = F - 8#64 + BitVec.ofNat 64 40 := by unfold slot; bv_omega
  have hag : ∀ q, (InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨ Statics q) →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    (hab q fun hs ↦ (hpr q hq).2 (inRange_shift (hs32 ▸ hs) (by decide) (by decide))).2 (hpr q hq).1
  exact ⟨hpc', hrsp', hdf', hab, hk, PoolAt.of_agree hpool hk (fun q hq ↦ hag q (.inl hq))
    (fun q hq ↦ hag q (.inr (.inl hq))) (fun q hq ↦ hag q (.inr (.inr hq)))⟩

end

end

end ProverX64V3Clmul.Trace.Append
