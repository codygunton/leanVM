module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.WalkProd
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.IdxLook
public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Kit
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.WalkProd
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.GetWord
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `AllocFrames` hint (x86-64): the walks

`RHint::AllocFrames { ptr, size, end, start_inverse, tail }` (`execute.rs:1068`):
`span = in_k(m.get(at(fp, end)?))? · start_inverse`, `NotAGPower` if `0`,
`n = g_log_below(span, MAX_CELLS)` or `NotAGPower`, then the allocation of `size · n + tail` cells
(`.LBB484_405`, 2450), `OutOfMemory` if that overflows 32 bits. From the dispatch (`.LBB484_29`,
278), R15 `ptr`, R13 `size`; the handler loads `tail` into R14 (281), so `Mem::get` runs with R14
not the hint (`E2.GetWalks`'s `nh`). Every fault writes `ExecError::new`'s result to slot `144`,
the fault at slot `464`.

| walk | from | what |
|---|---|---|
| `fE` | 278 | the cell `fp + end`, R14 `tail`, RBX `start_inverse`: below `MAX_CELLS` to `Mem::get` (298), else 286 |
| `fO`, `fOr` | 286, 293 | `OutOfMemory`, then the error exit; the `Ok` niche to 298 |
| `fG0`, `fGH`, `fGM` | 298, 302, 1563 | `Mem::get` (`nh`), to the `cmove`'s cut 1569 |
| `fW` | 1569 | `in_k`: not in `K` to 7152; else 1575, RCX the word's lane `0` |
| `fP` | 1575 | the product `span` (`Field.Inv.mulT`) to RBX: `0` to 7196, else 1587 |
| `fH` | 1587 | `span`'s home slot: its bounds panic (8279), else its tag byte (1601) |
| `fN`, `fNr` | 7152, 7166 | `NotInK`: `ExecError::new`, then the error exit (`.LBB484_1092`) |
| `fZ`, `fZr` | 7196, 7208 | `NotAGPower(0)`: `ExecError::new`, then the error exit |
| `fT`, `fL` | 1601, 1609 | the index's probe: a miss (1620); `span` found, its exponent (EDX) below `MAX_CELLS` to 1628, else 7272 |
| `fM`, `fR` | 1620, 1626 | `GPow::log_miss(g, span, MAX_CELLS)`: `None` to 7272; else 1628, EDX the value |
| `fX`, `fXr` | 7272, 7284 | `NotAGPower`: `ExecError::new`, then the error exit (`.LBB484_1028`) |
| `fV` | 1628 | `size · n` (`mull`) and `+ tail` (`addl`): an overflow to 6987, else the allocation (2450), R13 the sum |
| `fV1`, `fV1r` | 6987, 6995 | `OutOfMemory`: `ExecError::new`, then the error exit |
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.AllocFrames

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (execErrorNewLabel)
open ProverX64V3Clmul.Hints (gpowLogMissLabel)
open ProverX64V3Clmul.Execute.WalkMem.E2 (CallWalk FaultCallD)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (sNone)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase (exitLeafOk)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp (sAlign notKC)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (sTag sSlot sMul boundC clearC zeroC emptyC keyC
  nextS small2C none2C homeR shR Quiet QuietAs)
open ProverX64V3Clmul.Field.Inv (mulT)

@[expose] public section

/-- The cell `fp + end` (`movl 12(%r14), %eax; addq 48(%rsp), %rax`). -/
def cellFS : Sym := .bin .add .W64 (.load 0 56 8) (.load 5 12 4)

/-- `jb` below `MAX_CELLS`. -/
def cellFC : SBool := .cmp .ult .W64 cellFS (.lit 268435456)

/-- At 1569, past `Mem::get`'s `cmove`: region `5` the word's 24 bytes (RAX), read-only. -/
def sWordF : SState := handlerS [24] [5] [(.rax, .ptr 5 0), (.rbp, .ptr 2 0)] []

/-- At 1587: RBP the `Mem`. -/
def sKey : SState := handlerS [] [] [(.rbp, .ptr 2 0)] []

/-- `span`, the word's lane `0` (RCX) times `start_inverse` (RBX). -/
def prodF : Sym := mulT (.reg .rcx) (.reg .rbx)

/-- `testq %rbx, %rbx; je`: `span` is `0`. -/
def zeroPC : SBool := .cmp .eq .W64 (.bin .and .W64 prodF prodF) (.lit 0)

/-- `size · n` at 32 bits (`mull %edx`, EAX `size`). -/
def mulS : Sym := .bin .mul .W32 (.un .trunc .W32 (.reg .r13)) (.reg .rdx)

/-- `size · n + tail` at 32 bits (`addl %r14d, %r13d`). -/
def sumS : Sym := .bin .add .W32 (.reg .r14) mulS

/-- The overflow test: `setb` (the addition's carry) or `seto` (the product's high half). -/
def ovfC : SBool :=
  (SBool.cmp .eq .W8
    (.bin .or .W8 (.bin .merge .W8 mulS (.ite (.cmp .addC .W32 (.reg .r14) mulS) (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.reg .rcx)
        (.ite (.cmp .mulC .W32 (.un .trunc .W32 (.reg .r13)) (.reg .rdx)) (.lit 1) (.lit 0))))
    (.lit 0)).not

/-- The registers the probe keeps: the key, the `Mem`, `size`, `tail`, `ptr`. -/
def ks : List Reg64 := [.rbx, .rbp, .r13, .r14, .r15]

/-- A fault's writes before `ExecError::new`: the return address, the fault at slot `464`. -/
def lim : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 472, 544)]

end

set_option Elab.async false

sym_walk fE := run code jt [286, 298] 278 hintS
sym_walk fO := run code jt [] 286 sNone
sym_walk fOr := run code jt [7658, 298] 293 sNone
sym_walk fG0 := run code jt [302, 1563] 298 hintSN
sym_walk fGH := run code jt [1569] 302 (sHitG [] false true)
sym_walk fGM := run code jt [1569] 1563 hintSN
sym_walk fW := run code jt [1575, 7152] 1569 sWordF
sym_walk fP := run code jt [1587, 7196] 1575 sMul
sym_walk fH := run code jt [1601, 8279] 1587 sKey
sym_walk fN := run code jt [] 7152 sNone
sym_walk fNr := run code jt [7658] 7166 sAlign
sym_walk fZ := run code jt [] 7196 sNone
sym_walk fZr := run code jt [7658] 7208 sNone
sym_walk fT := run code jt [1609, 1620, 8291] 1601 (sTag .rsi .r12 [(.rbp, .ptr 2 0)])
sym_walk fL := run code jt [1609, 1620, 1628, 7272] 1609 (sSlot .rcx .r12)
sym_walk fM := run code jt [] 1620 sNone
sym_walk fR := run code jt [1628, 7272] 1626 sNone
sym_walk fX := run code jt [] 7272 sNone
sym_walk fXr := run code jt [7658] 7284 sNone
sym_walk fV := run code jt [6987, 2450] 1628 sNone
sym_walk fV1 := run code jt [] 6987 sNone
sym_walk fV1r := run code jt [7658] 6995 sNone

public section

/-- **The cell** (278): below `MAX_CELLS` to 298, else 286; nothing written, RAX the cell, RBX
`start_inverse`'s lane, R14 `tail`, RBP the `Mem`, RSP, R13 and R15 kept. -/
theorem e_leaves :
    run code jt [286, 298] 278 hintS = some
      [⟨[(cellFC, true)], fE.S0, .at 298⟩, ⟨[(cellFC, false)], fE.S0, .at 286⟩] ∧
    fE.S0.mem = [] ∧ fE.S0.reg .rax = some cellFS ∧ fE.S0.reg .rbx = some (.load 5 24 8) ∧
    fE.S0.reg .rbp = some (.ptr 2 0) ∧ fE.S0.reg .r14 = some (.load 5 16 4) ∧
    fE.S0.reg .rsp = some (.ptr 0 8) ∧ fE.S0.reg .r13 = some (.reg .r13) ∧
    fE.S0.reg .r15 = some (.reg .r15) := by
  refine ⟨fE, ?_⟩; decide +kernel

/-- **`OutOfMemory`'s call** (286): into slot `144`, the fault (tag `6`) at slot `464`, the program
from slot `72`. -/
theorem o_leaf : run code jt [] 286 sNone = some [⟨[], fO.S0, .call execErrorNewLabel 293⟩] ∧
    FaultCallD fO.S0 144 464 72 6 [(0, 0, 8), (0, 472, 476)] := by
  refine ⟨fO, ?_⟩; unfold FaultCallD; decide +kernel

/-- **`OutOfMemory`'s return** (293): slot `144` to the result, or the `Ok` niche (298). -/
theorem or_leaves : ∃ lv, run code jt [7658, 298] 293 sNone = some lv ∧
    lv.all (exitLeafOk 144 []) = true :=
  ⟨_, fOr, by decide +kernel⟩

/-- **`Mem::get`'s walks** (`E2.get_wordG`, R14 not the hint), to the `cmove`'s cut at 1569,
RBX, R13 and R15 kept. -/
theorem get_walks : GetWalks 298 302 1563 1569 (kr := [.rbx, .r13, .r15]) (nh := true) :=
  ⟨⟨_, fG0, by decide +kernel⟩, ⟨_, _, _, _, _, fGH, by decide +kernel⟩,
    ⟨_, fGM, by decide +kernel⟩⟩

/-- **`in_k`** (1569): not in `K` to 7152; else 1575 with RCX the word's lane `0`; nothing
written, RBX, R13, R14, R15 and RBP kept. -/
theorem w_leaves :
    run code jt [1575, 7152] 1569 sWordF = some
      [⟨[(notKC, true)], fW.S0, .at 7152⟩, ⟨[(notKC, false)], fW.S0, .at 1575⟩] ∧
    Quiet fW.S0 [.rbx, .r13, .r14, .r15] ∧ fW.S0.reg .rbp = some (.ptr 2 0) ∧
    fW.S0.reg .rcx = some (.load 5 0 8) := by
  refine ⟨fW, ?_⟩; decide +kernel

/-- **The product** (1575): `span` in RBX; `0` to 7196, else 1587; nothing written, RBP, R13, R14
and R15 kept. -/
theorem p_leaves :
    run code jt [1587, 7196] 1575 sMul = some
      [⟨[(zeroPC, true)], fP.S0, .at 7196⟩, ⟨[(zeroPC, false)], fP.S0, .at 1587⟩] ∧
    Quiet fP.S0 [.rbp, .r13, .r14, .r15] ∧ fP.S0.reg .rbx = some prodF := by
  refine ⟨fP, ?_⟩; decide +kernel

/-- **`span`'s home slot** (1587): the bounds panic (8279); else the tag byte (1601) with RAX the
mask, RCX the slot count, RDX the tag bit's shift, RSI the tags, R12 the home slot; nothing
written. -/
theorem h_leaves :
    run code jt [1601, 8279] 1587 sKey = some
      [⟨[(boundC (.reg .rbx), true)], fH.S0, .at 8279⟩,
       ⟨[(boundC (.reg .rbx), false)], fH.S1, .at 1601⟩] ∧
    Quiet fH.S1 [.rbx, .r13, .r14, .r15] ∧ fH.S1.reg .rbp = some (.ptr 2 0) ∧
    fH.S1.reg .rax = some E4.Deref.Modes.maskS ∧ fH.S1.reg .rcx = some (.load 2 88 8) ∧
    fH.S1.reg .rdx = some (shR (.reg .rbx)) ∧ fH.S1.reg .rsi = some (.load 2 104 8) ∧
    fH.S1.reg .r12 = some (homeR (.reg .rbx)) := by
  refine ⟨fH, ?_⟩; decide +kernel

/-- **`NotInK`'s call** (7152): tag `2`. -/
theorem n_leaf : run code jt [] 7152 sNone = some [⟨[], fN.S0, .call execErrorNewLabel 7166⟩] ∧
    FaultCallD fN.S0 144 464 40 2 lim := by
  refine ⟨fN, ?_⟩; unfold FaultCallD lim; decide +kernel

/-- **`NotInK`'s return** (`.LBB484_1092`, from 7166). -/
theorem nr_leaves : ∃ lv, run code jt [7658] 7166 sAlign = some lv ∧
    lv.all (exitLeafOk 144 []) = true :=
  ⟨_, fNr, by decide +kernel⟩

/-- **`NotAGPower(0)`'s call** (7196): tag `3`. -/
theorem z_leaf : run code jt [] 7196 sNone = some [⟨[], fZ.S0, .call execErrorNewLabel 7208⟩] ∧
    FaultCallD fZ.S0 144 464 40 3 lim := by
  refine ⟨fZ, ?_⟩; unfold FaultCallD lim; decide +kernel

/-- **`NotAGPower(0)`'s return** (`.LBB484_1056`, from 7208). -/
theorem zr_leaves : ∃ lv, run code jt [7658] 7208 sNone = some lv ∧
    lv.all (exitLeafOk 144 []) = true :=
  ⟨_, fZr, by decide +kernel⟩

/-- **The key's tag byte** (1601): the bit clear to the miss (1620), no slots the panic, else the
loop (1609) with RCX the slots. -/
theorem t_leaves :
    run code jt [1609, 1620, 8291] 1601 (sTag .rsi .r12 [(.rbp, .ptr 2 0)]) = some
      [⟨[(clearC .rdx, true)], fT.S0, .at 1620⟩,
       ⟨[(zeroC, true), (clearC .rdx, false)], fT.S1, .at 8291⟩,
       ⟨[(zeroC, false), (clearC .rdx, false)], fT.S2, .at 1609⟩] ∧
    QuietAs fT.S0 [(.rbp, .ptr 2 0)] ks ∧ QuietAs fT.S2 [(.rbp, .ptr 2 0)] (.rax :: .r12 :: ks) ∧
    fT.S2.reg .rcx = some (.load 2 80 8) := by
  refine ⟨fT, ?_⟩; unfold ks; decide +kernel

/-- **The probe loop** (1609): an empty slot to the miss (1620); the key found, its exponent in
EDX, below `MAX_CELLS` (1628) or not (7272); else the next slot. -/
theorem l_leaves :
    run code jt [1609, 1620, 1628, 7272] 1609 (sSlot .rcx .r12) = some
      [⟨[(emptyC, true)], fL.S0, .at 1620⟩,
       ⟨[(small2C, true), (keyC (.reg .rbx), true), (emptyC, false)], fL.S1, .at 1628⟩,
       ⟨[(small2C, false), (keyC (.reg .rbx), true), (emptyC, false)], fL.S1, .at 7272⟩,
       ⟨[(keyC (.reg .rbx), false), (emptyC, false)], fL.S2, .at 1609⟩] ∧
    Quiet fL.S0 ks ∧ (Quiet fL.S1 ks ∧ fL.S1.reg .rdx = some (.load 5 8 4)) ∧
    Quiet fL.S2 (.rax :: .rcx :: ks) ∧ fL.S2.reg .r12 = some nextS := by
  refine ⟨fL, ?_⟩; unfold ks; decide +kernel

/-- **`GPow::log_miss`'s call** (1620): RDI `704(%rsp)` (the `Mem`'s `48`), RSI the key, RDX
`MAX_CELLS`. -/
theorem m_walk : CallWalk 1620 gpowLogMissLabel 1626 [.rbx, .r13, .r14, .r15] fM.S0 ∧
    fM.S0.reg .rdi = some (.ptr 2 48) ∧ fM.S0.reg .rsi = some (.reg .rbx) ∧
    fM.S0.reg .rdx = some (.lit 268435456) := by
  refine ⟨⟨fM, ?_⟩, ?_⟩ <;> decide +kernel

/-- **`GPow::log_miss`'s return** (1626): `None` to 7272, else 1628; nothing written. -/
theorem r_leaves :
    run code jt [1628, 7272] 1626 sNone = some
      [⟨[(none2C, true)], fR.S0, .at 7272⟩, ⟨[(none2C, false)], fR.S0, .at 1628⟩] ∧
    Quiet fR.S0 [.rbx, .rdx, .r13, .r14, .r15] := by
  refine ⟨fR, ?_⟩; decide +kernel

/-- **`NotAGPower`'s call** (7272): tag `3`. -/
theorem x_leaf : run code jt [] 7272 sNone = some [⟨[], fX.S0, .call execErrorNewLabel 7284⟩] ∧
    FaultCallD fX.S0 144 464 40 3 lim := by
  refine ⟨fX, ?_⟩; unfold FaultCallD lim; decide +kernel

/-- **`NotAGPower`'s return** (`.LBB484_1028`, from 7284). -/
theorem xr_leaves : ∃ lv, run code jt [7658] 7284 sNone = some lv ∧
    lv.all (exitLeafOk 144 []) = true :=
  ⟨_, fXr, by decide +kernel⟩

/-- **The size's checks** (1628): an overflow to 6987; else the allocation (2450) with R13 the sum,
RBP the `Mem` (`8(%rsp)`); nothing written. -/
theorem v_leaves :
    run code jt [6987, 2450] 1628 sNone = some
      [⟨[(ovfC, true)], fV.S0, .at 6987⟩, ⟨[(ovfC, false)], fV.S0, .at 2450⟩] ∧
    Quiet fV.S0 [.r15] ∧ fV.S0.reg .r13 = some sumS ∧ fV.S0.reg .rbp = some (.ptr 2 0) := by
  refine ⟨fV, ?_⟩; decide +kernel

/-- **`OutOfMemory`'s call** (6987): tag `6`. -/
theorem v1_leaf : run code jt [] 6987 sNone = some [⟨[], fV1.S0, .call execErrorNewLabel 6995⟩] ∧
    FaultCallD fV1.S0 144 464 40 6 lim := by
  refine ⟨fV1, ?_⟩; unfold FaultCallD lim; decide +kernel

/-- **`OutOfMemory`'s return** (`.LBB484_1028`, from 6995). -/
theorem v1r_leaves : ∃ lv, run code jt [7658] 6995 sNone = some lv ∧
    lv.all (exitLeafOk 144 []) = true :=
  ⟨_, fV1r, by decide +kernel⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E2.AllocFrames
