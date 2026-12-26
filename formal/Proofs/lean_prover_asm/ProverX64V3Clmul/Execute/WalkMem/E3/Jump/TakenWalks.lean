module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.States
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.IdxLook
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.States
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.IdxLook
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Jump` handler (x86-64): the jump's walks

From 4053 (`c` nonzero, the row pushed), `GPow::log_below` twice, inlined:

| walk | from | what |
|---|---|---|
| `jA` | 4053 | the program's size in RDX, `d`'s (RBP) home slot, its bounds check (8370), the tag byte (4070) |
| `jT1`, `jL1` | 4070, 4079 | the tag bit, then the slots: a miss (4090), `d` found with its exponent in EBX below the size (4098) or not (7872), the next slot |
| `jM1`, `jR1` | 4090, 4095 | `GPow::log_miss(g, d, size)`, then its `Some` (4098, EBX the value) or `None` (7872) |
| `jB` | 4098 | `f`'s (`128(%rsp)`) home slot, its bounds check (8279), the tag byte (4114) |
| `jT2`, `jL2` | 4114, 4122 | the tag bit, then the slots: a miss (4133), `f` found, its exponent at `92(%rsp)` (the new `fp`), AL its test against `MAX_CELLS`, to 4141 |
| `jM2`, `jR2` | 4133, 4139 | `GPow::log_miss(g, f, MAX_CELLS)`, its result's value at `92(%rsp)` |
| `jH` | 4141 | AL `1`: the loop's head 126 (EDI the new pc, RCX the steps one more); else 7885 |
| `jN1`, `jN2` | 7872, 7885 | `ExecError::new` for `NotAGPower` (`d`, `f`), then (`jN1r`, `jN2r`) the error exit |
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (execErrorNewLabel)
open ProverX64V3Clmul.Hints (gpowLogMissLabel)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (sTag sSlot errRetS errRetLeaf ErrCallLeaf boundC
  clearC zeroC emptyC keyC nextS smallX none2C Quiet QuietAs homeR shR)

@[expose] public section

/-- At 4053: region `5` the program's ops slice (`program + 8`, its pointer and its length, 16
bytes, read-only), the program's pointer at `40(%rsp)`. -/
def sProg : SState := handlerS [16] [5] [] [] [(.load 0 48 8, 5, -8)]

/-- `d`'s exponent (region `5`'s `8`) below the program's size (RDX), as `seta` leaves it. -/
def ltC : SBool :=
  .cmp .eq .W32
    (.bin .merge .W8 (.lit 0)
      (.ite ((SBool.cmp .ult .W64 (.reg .rdx) (.load 5 8 4)).not.and
        (SBool.cmp .eq .W64 (.reg .rdx) (.load 5 8 4)).not) (.lit 1) (.lit 0)))
    (.lit 1)

/-- `f`'s low lane, at `128(%rsp)`. -/
def fS : Sym := .load 0 136 8

/-- `NotAGPower`'s spills for `d`: the value, the fault's location. -/
def dLim : List (Nat × Nat × Nat) := [(0, 480, 504)]

/-- `NotAGPower`'s spills for `f`: the fault's location. -/
def fLim : List (Nat × Nat × Nat) := [(0, 488, 504)]

end

set_option Elab.async false

/-! ## The walks -/

sym_walk jA := run code jt [4070, 8370] 4053 sProg
sym_walk jT1 := run code jt [4079, 4090, 8291] 4070 (sTag .rdi .r12)
sym_walk jL1 := run code jt [4079, 4090, 4098, 7872] 4079 (sSlot .rcx .r12)
sym_walk jM1 := run code jt [] 4090 sNone
sym_walk jR1 := run code jt [4098, 7872] 4095 sNone
sym_walk jB := run code jt [4114, 8279] 4098 sNone
sym_walk jT2 := run code jt [4122, 4133, 8291] 4114 (sTag .rsi .r12 [(.rbp, .ptr 2 0)])
sym_walk jL2 := run code jt [4122, 4133, 4141] 4122 (sSlot .rcx .r12)
sym_walk jM2 := run code jt [] 4133 sNone
sym_walk jR2 := run code jt [4141] 4139 sNone
sym_walk jH := run code jt [126, 7885] 4141 sNone
sym_walk jN1 := run code jt [] 7872 sNone
sym_walk jN1r := run code jt [7658] 7879 (errRetS true)
sym_walk jN2 := run code jt [] 7885 sNone
sym_walk jN2r := run code jt [7658] 7893 (errRetS true)

/-! ## Their leaves -/

/-- **The program's size and `d`'s home slot** (4053): the bounds panic, or the tag byte (4070)
with RAX the mask, RCX the slot count, RDX the size, RSI the tag bit's shift, RDI the tags, R12
`d`'s home slot. -/
public theorem a_leaves :
    run code jt [4070, 8370] 4053 sProg = some
      [⟨[(boundC (.reg .rbp), true)], jA.S0, .at 8370⟩,
       ⟨[(boundC (.reg .rbp), false)], jA.S1, .at 4070⟩] ∧
    Quiet jA.S1 [.rbp] ∧ jA.S1.reg .rax = some E4.Deref.Modes.maskS ∧
    jA.S1.reg .rcx = some (.load 2 88 8) ∧ jA.S1.reg .rdx = some (.load 5 8 8) ∧
    jA.S1.reg .rsi = some (shR (.reg .rbp)) ∧ jA.S1.reg .rdi = some (.load 2 104 8) ∧
    jA.S1.reg .r12 = some (homeR (.reg .rbp)) := by
  refine ⟨jA, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`d`'s tag byte** (4070): the bit clear to the miss (4090), no slots the panic, else the loop
(4079) with RCX the slots. -/
public theorem t1_leaves :
    run code jt [4079, 4090, 8291] 4070 (sTag .rdi .r12) = some
      [⟨[(clearC .rsi, true)], jT1.S0, .at 4090⟩,
       ⟨[(zeroC, true), (clearC .rsi, false)], jT1.S1, .at 8291⟩,
       ⟨[(zeroC, false), (clearC .rsi, false)], jT1.S2, .at 4079⟩] ∧
    QuietAs jT1.S0 [] [.rdx, .rbp] ∧ QuietAs jT1.S2 [] [.rax, .r12, .rdx, .rbp] ∧
    jT1.S2.reg .rcx = some (.load 2 80 8) := by
  refine ⟨jT1, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`d`'s probe loop** (4079): an empty slot to the miss (4090); `d` found, its exponent in EBX,
below the size (4098) or not (7872, `NotAGPower`'s spills); else the next slot. -/
public theorem l1_leaves :
    run code jt [4079, 4090, 4098, 7872] 4079 (sSlot .rcx .r12) = some
      [⟨[(emptyC, true)], jL1.S0, .at 4090⟩,
       ⟨[(ltC, true), (keyC (.reg .rbp), true), (emptyC, false)], jL1.S1, .at 4098⟩,
       ⟨[(ltC, false), (keyC (.reg .rbp), true), (emptyC, false)], jL1.S2, .at 7872⟩,
       ⟨[(keyC (.reg .rbp), false), (emptyC, false)], jL1.S3, .at 4079⟩] ∧
    Quiet jL1.S0 [.rdx, .rbp] ∧ Quiet jL1.S3 [.rax, .rcx, .rdx, .rbp] ∧
    jL1.S3.reg .r12 = some nextS ∧
    (Quiet jL1.S1 [] ∧ jL1.S1.reg .rbx = some (.load 5 8 4)) ∧
    (writesWithin jL1.S2 dLim = true ∧ jL1.S2.reg .rsp = some (.ptr 0 8)) := by
  refine ⟨jL1, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> decide +kernel

/-- **`GPow::log_miss` for `d`** (4090): the return address at `R - 8`; RDI the `Mem`'s `48`, RSI
`d`, RDX the size. Back (4095): `None` to 7872 (`NotAGPower`'s spills), else 4098 with EBX the
value. -/
public theorem m1_leaves :
    run code jt [] 4090 sNone = some [⟨[], jM1.S0, .call gpowLogMissLabel 4095⟩] ∧
    writesWithin jM1.S0 [(0, 0, 8)] = true ∧ jM1.S0.reg .rsp = some (.ptr 0 0) ∧
    jM1.S0.reg .rdi = some (.ptr 2 48) ∧ jM1.S0.reg .rsi = some (.reg .rbp) ∧
    jM1.S0.reg .rdx = some (.reg .rdx) ∧
    run code jt [4098, 7872] 4095 sNone = some
      [⟨[(none2C, true)], jR1.S0, .at 7872⟩, ⟨[(none2C, false)], jR1.S1, .at 4098⟩] ∧
    (writesWithin jR1.S0 dLim = true ∧ jR1.S0.reg .rsp = some (.ptr 0 8)) ∧
    Quiet jR1.S1 [] ∧ jR1.S1.reg .rbx = some (.un .trunc .W32 (.reg .rdx)) := by
  refine ⟨jM1, ?_, ?_, ?_, ?_, ?_, jR1, ⟨?_, ?_⟩, ?_, ?_⟩ <;> decide +kernel

/-- **`f`'s home slot** (4098): the bounds panic, or the tag byte (4114) with RAX the mask, RCX the
slot count, RDX the tag bit's shift, RSI the tags, RBP the `Mem`, R12 `f`'s home slot. -/
public theorem b_leaves :
    run code jt [4114, 8279] 4098 sNone = some
      [⟨[(boundC fS, true)], jB.S0, .at 8279⟩, ⟨[(boundC fS, false)], jB.S1, .at 4114⟩] ∧
    Quiet jB.S1 [.rbx] ∧ jB.S1.reg .rax = some E4.Deref.Modes.maskS ∧
    jB.S1.reg .rcx = some (.load 2 88 8) ∧ jB.S1.reg .rdx = some (shR fS) ∧
    jB.S1.reg .rsi = some (.load 2 104 8) ∧ jB.S1.reg .rbp = some (.ptr 2 0) ∧
    jB.S1.reg .r12 = some (homeR fS) := by
  refine ⟨jB, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`f`'s tag byte** (4114): the bit clear to the miss (4133), no slots the panic, else the loop
(4122) with RCX the slots. -/
public theorem t2_leaves :
    run code jt [4122, 4133, 8291] 4114 (sTag .rsi .r12 [(.rbp, .ptr 2 0)]) = some
      [⟨[(clearC .rdx, true)], jT2.S0, .at 4133⟩,
       ⟨[(zeroC, true), (clearC .rdx, false)], jT2.S1, .at 8291⟩,
       ⟨[(zeroC, false), (clearC .rdx, false)], jT2.S2, .at 4122⟩] ∧
    QuietAs jT2.S0 [(.rbp, .ptr 2 0)] [.rbx, .rbp] ∧
    QuietAs jT2.S2 [(.rbp, .ptr 2 0)] [.rax, .r12, .rbx, .rbp] ∧
    jT2.S2.reg .rcx = some (.load 2 80 8) := by
  refine ⟨jT2, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`f`'s probe loop** (4122): an empty slot to the miss (4133); `f` found, its exponent at
`92(%rsp)`, AL its test against `MAX_CELLS`, to 4141; else the next slot. -/
public theorem l2_leaves :
    run code jt [4122, 4133, 4141] 4122 (sSlot .rcx .r12) = some
      [⟨[(emptyC, true)], jL2.S0, .at 4133⟩,
       ⟨[(keyC fS, true), (emptyC, false)], jL2.S1, .at 4141⟩,
       ⟨[(keyC fS, false), (emptyC, false)], jL2.S2, .at 4122⟩] ∧
    Quiet jL2.S0 [.rbx, .rbp] ∧ Quiet jL2.S2 [.rax, .rcx, .rbx, .rbp] ∧
    jL2.S2.reg .r12 = some nextS ∧
    (writesWithin jL2.S1 [(0, 100, 104)] = true ∧ jL2.S1.reg .rsp = some (.ptr 0 8) ∧
      (∀ i < 4, findWrite 0 (100 + i) jL2.S1.mem = some (.load 5 8 4, i)) ∧
      jL2.S1.reg .rax = some smallX ∧ jL2.S1.reg .rbx = some (.reg .rbx) ∧
      jL2.S1.reg .rbp = some (.reg .rbp)) := by
  refine ⟨jL2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`GPow::log_miss` for `f`** (4133): the return address at `R - 8`; RDI the `Mem`'s `48`, RSI
`f`, RDX `MAX_CELLS`. Back (4139): the value at `92(%rsp)`, RBP the `Mem`, to 4141. -/
public theorem m2_leaves :
    run code jt [] 4133 sNone = some [⟨[], jM2.S0, .call gpowLogMissLabel 4139⟩] ∧
    writesWithin jM2.S0 [(0, 0, 8)] = true ∧ jM2.S0.reg .rsp = some (.ptr 0 0) ∧
    jM2.S0.reg .rdi = some (.ptr 2 48) ∧ jM2.S0.reg .rsi = some fS ∧
    jM2.S0.reg .rdx = some (.lit 268435456) ∧ jM2.S0.reg .rbx = some (.reg .rbx) ∧
    run code jt [4141] 4139 sNone = some [⟨[], jR2.S0, .at 4141⟩] ∧
    (writesWithin jR2.S0 [(0, 100, 104)] = true ∧ jR2.S0.reg .rsp = some (.ptr 0 8) ∧
      (∀ i < 4, findWrite 0 (100 + i) jR2.S0.mem = some (.un .trunc .W32 (.reg .rdx), i)) ∧
      jR2.S0.reg .rax = some (.reg .rax) ∧ jR2.S0.reg .rbx = some (.reg .rbx) ∧
      jR2.S0.reg .rbp = some (.ptr 2 0)) := by
  refine ⟨jM2, ?_, ?_, ?_, ?_, ?_, ?_, jR2, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The jump** (4141): AL not `1` to 7885 (`NotAGPower`'s spills); else the loop's head (126)
with EDI the new pc (EBX), EDX `ending_pc`, RCX the steps one more, RAX the lists' count, R14 the
`Run`, RBP kept. -/
public theorem h_leaves :
    run code jt [126, 7885] 4141 sNone = some
      [⟨[(none2C, true)], jH.S0, .at 7885⟩, ⟨[(none2C, false)], jH.S1, .at 126⟩] ∧
    (writesWithin jH.S0 fLim = true ∧ jH.S0.reg .rsp = some (.ptr 0 8)) ∧
    Quiet jH.S1 [.rbp] ∧ jH.S1.reg .rdi = some (.un .trunc .W32 (.reg .rbx)) ∧
    jH.S1.reg .rdx = some (.load 0 452 4) ∧
    jH.S1.reg .rcx = some (.bin .add .W64 (.load 0 1240 8) (.lit 1)) ∧
    jH.S1.reg .rax = some (.load 0 1000 8) ∧ jH.S1.reg .r14 = some (.ptr 3 0) := by
  refine ⟨jH, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`NotAGPower` for `d`** (7872, tag `3`): `ExecError::new`'s call. -/
public theorem n1_leaves :
    run code jt [] 7872 sNone = some [⟨[], jN1.S0, .call execErrorNewLabel 7879⟩] ∧
    ErrCallLeaf jN1.S0 40 3 [(0, 0, 8), (0, 472, 476)] := by
  refine ⟨jN1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The return from `ExecError::new` for `d` (7879): its leaves `errRetLeaf`s. -/
public theorem n1r_leaves : ((run code jt [7658] 7879 (errRetS true)).getD []).all errRetLeaf = true := by
  rw [jN1r]; decide +kernel

/-- **`NotAGPower` for `f`** (7885, tag `3`, `f` at `472(%rsp)`'s `8`): `ExecError::new`'s
call. -/
public theorem n2_leaves :
    run code jt [] 7885 sNone = some [⟨[], jN2.S0, .call execErrorNewLabel 7893⟩] ∧
    ErrCallLeaf jN2.S0 40 3 [(0, 0, 8), (0, 472, 476), (0, 480, 488)] := by
  refine ⟨jN2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The return from `ExecError::new` for `f` (7893): its leaves `errRetLeaf`s. -/
public theorem n2r_leaves : ((run code jt [7658] 7893 (errRetS true)).getD []).all errRetLeaf = true := by
  rw [jN2r]; decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
