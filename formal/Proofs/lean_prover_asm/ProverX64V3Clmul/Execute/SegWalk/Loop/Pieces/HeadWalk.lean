module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Env
public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public meta import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public meta import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Env
public meta import ProverX64V3Clmul.Execute.SegWalk.Callees
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s loop head: its walks (x86-64)

The head's tests, directives 123 to 256, as walks cut where a test's alias (region `5`) changes:

- `hwA` (`.LBB520_1`, 123): the halt (`pc = ending_pc` and `fp = 0`, to the write-back 9971 with
  `ending_pc` in EAX, ECX and BL zero), `HaltOutsideMain` (`pc > ending_pc`, `ExecError::new` with
  the fault's tag `7` at slot `528`), else on to `.LBB520_4` (131);
- `hwB` (131): the pc to slots `12` and `184`; its bound against `at`'s length (slot `1480`, a
  panic); `at[pc]` (region `5`, the plan's `at` entry) into EAX; no list, to the step limit (175);
  else the stop's tag (slot `1392`): `At` (163), `First` (146), `Never` (175);
- `hwC` (146), `hwC2` (157): `Stop::First`: the list's mark (region `5`, the list's 28 bytes), none
  to 175; the mark's stream's `next` (region `5`, the stream's 40 bytes), `0` to the write-back
  (EAX the pc, ECX `fp`, BL `1`), else 175;
- `hwD` (163), `hwD2` (170): `Stop::At`: its pc (slot `1088`) not the pc, to 175; its stream's
  `next` (region `5`, at the slot `1832`'s address) its pops (slot `1840`) to the write-back (EAX
  the stop's pc), else 175;
- `hwE` (175): the step limit (slot `1384` past `2^27 - 1`) or the segment's `abandoned`
  (`264(%r10)`): `ExecError::new` with the fault's tag `8`; else the iteration's locals, then the
  dispatch (4470) without a list, or on to 208;
- `hwF` (208): the list (region `5`, its 28 bytes), its count `min(streams - first, len)` to slot
  `792`, none to the dispatch, else its hints' pointers to slots `472` and `512`, RSI `0`, to the
  hint loop's body (256). Its streams' bound's panic (`.LBB520_1675`, 10517) is a cut: the list
  fits.
- `hwE1` (10533), `hwE2` (10477): after `ExecError::new`, the error (slot `192`) copied to the
  result and on to the error exit (10251).

The panics' calls are stops.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsSegment (code)

@[expose] public section

/-- The head's branches: `jcc`/`jmp` directives to their labels' (`seg.lst`'s numbers plus one). -/
def headJt : List (Nat × Nat) :=
  [(125, 128), (127, 9655), (130, 10524), (9659, 9971),
   (136, 10620), (140, 175), (143, 163), (145, 175), (148, 10653), (154, 175), (156, 10670),
   (160, 175), (161, 9909), (9912, 9969), (166, 175), (169, 10674), (173, 9966),
   (177, 9542), (9545, 181), (9546, 10469), (180, 10469), (187, 198), (191, 10644), (196, 200),
   (207, 4470), (211, 10638), (217, 10517), (224, 4470), (231, 256),
   (10533, 9807), (10477, 9807), (9818, 10251),
   (10624, 10678), (10643, 10678), (10656, 10603), (10673, 10603)]

/-- `core::panicking::panic_bounds_check`. -/
def panicBounds : Label := "_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check"

/-- `at[pc]`'s address: `at`'s pointer (slot `1488`) plus `4 pc`. -/
def hAt : Sym := .bin .add .W64 (.load 0 1496 8) (.bin .mul .W64 (.un .trunc .W32 (.reg .rbp)) (.lit 4))

/-- The list's address from `at[pc]` in RAX: the lists' pointer (slot `1472`) plus `32 (j - 1)`. -/
def hLsA : Sym := .bin .add .W64 (.load 0 1480 8)
  (.bin .shl .W64 (.bin .add .W64 (.reg .rax) (.lit 18446744073709551615)) (.lit 5))

/-- The mark's stream's address: the taken streams' pointer (slot `824`) plus `40 mark`. -/
def hMsA : Sym := .bin .add .W64 (.load 0 832 8)
  (.bin .mul .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .rdi) (.lit 4))) (.lit 8))

/-- `32 (j - 1)`, `j` at RAX's low half. -/
def hLsI : Sym := .bin .shl .W64 (.bin .sub .W64 (.un .trunc .W32 (.reg .rax)) (.lit 1)) (.lit 5)

/-- `pc > ending_pc` (`ja`). -/
def hcAGt : SBool :=
  (SBool.cmp .ult .W32 (.reg .rbp) (.load 0 528 4)).not.and
    (SBool.cmp .eq .W32 (.reg .rbp) (.load 0 528 4)).not

/-- `pc = ending_pc`. -/
def hcAEq : SBool := .cmp .eq .W32 (.reg .rbp) (.load 0 528 4)

/-- `fp ≠ 0`. -/
def hcAFp : SBool := (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0)).not

/-- `at`'s length at most the pc. -/
def hcBSz : SBool :=
  (SBool.cmp .ult .W64 (.load 0 1488 8) (.un .trunc .W32 (.reg .rbp))).or
    (SBool.cmp .eq .W64 (.load 0 1488 8) (.un .trunc .W32 (.reg .rbp)))

/-- `at[pc] = 0`: no list. -/
def hcBAt0 : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 5 0 4) (.load 5 0 4)) (.lit 0)

/-- The stop's tag `2` (`At`). -/
def hcBT2 : SBool := .cmp .eq .W32 (.load 0 1400 4) (.lit 2)

/-- The stop's tag not `1` (`First`). -/
def hcBT1 : SBool := (SBool.cmp .eq .W32 (.load 0 1400 4) (.lit 1)).not

/-- `j - 1` at least the lists' count. -/
def hcCJ : SBool :=
  (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rax) (.lit 18446744073709551615)) (.load 0 1104 8)).not

/-- The mark `None` (`u32::MAX`). -/
def hcCMx : SBool := .cmp .eq .W64 (.load 5 24 4) (.lit 4294967295)

/-- The taken streams' length at most the mark. -/
def hcCSz : SBool :=
  (SBool.cmp .ult .W64 (.load 0 488 8) (.load 5 24 4)).or
    (SBool.cmp .eq .W64 (.load 0 488 8) (.load 5 24 4))

/-- The mark's stream's `next` not `0`. -/
def hcC2 : SBool := (SBool.cmp .eq .W64 (.load 5 32 8) (.lit 0)).not

/-- The stop's pc not the pc. -/
def hcDPc : SBool := (SBool.cmp .eq .W32 (.load 0 20 4) (.load 0 1096 4)).not

/-- The taken streams' length at most the stop's stream. -/
def hcDSz : SBool :=
  (SBool.cmp .ult .W64 (.load 0 488 8) (.load 0 1464 8)).or
    (SBool.cmp .eq .W64 (.load 0 488 8) (.load 0 1464 8))

/-- The stop's stream's `next` its pops. -/
def hcD2 : SBool := .cmp .eq .W64 (.load 5 32 8) (.load 0 1848 8)

/-- `at[pc] = 0` (EAX). -/
def hcEA : SBool := .cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0)

/-- The `movb $1, %cl` path's test, never zero. -/
def hcEM : SBool :=
  .cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 (.reg .rcx) (.lit 1))
    (.bin .merge .W8 (.reg .rcx) (.lit 1))) (.lit 0)

/-- The step count past `2^27 - 1`. -/
def hcEL : SBool :=
  (SBool.cmp .ult .W64 (.load 0 1392 8) (.lit 134217727)).not.and
    (SBool.cmp .eq .W64 (.load 0 1392 8) (.lit 134217727)).not

/-- The segment given up (`abandoned`, `264(%r10)`). -/
def hcEB : SBool :=
  (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 4 264 1))
    (.un (.zext .W8) .W32 (.load 4 264 1))) (.lit 0)).not

/-- `j - 1` at least the lists' count. -/
def hcFJ : SBool :=
  (SBool.cmp .ult .W64 (.bin .sub .W64 (.un .trunc .W32 (.reg .rax)) (.lit 1)) (.load 0 1104 8)).not

/-- The streams' count below the list's first stream. -/
def hcFF : SBool := .cmp .ult .W64 (.load 0 1472 8) (.load 5 16 8)

/-- The list's count: `min(streams - first, len)`. -/
def hFCnt : Sym :=
  .ite (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 0 1472 8) (.load 5 16 8)) (.load 5 8 8))
    (.bin .sub .W64 (.load 0 1472 8) (.load 5 16 8)) (.load 5 8 8)

/-- The list's count zero. -/
def hcFZ : SBool := .cmp .eq .W64 (.bin .and .W64 hFCnt hFCnt) (.lit 0)

/-- The hints' streams' pointer: the streams' (slot `1848`) plus `4 first`. -/
def hFSp : Sym := .bin .add .W64 (.load 0 1856 8) (.bin .mul .W64 (.load 5 16 8) (.lit 4))

/-- The walks' states. -/
def hSA : SState := handlerS [] [] [] []
def hSB : SState := handlerS [4] [5] [] [] [(hAt, 5, 0)]
def hSC : SState := handlerS [28] [5] [] [] [(hLsA, 5, 0)]
def hSC2 : SState := handlerS [40] [5] [] [] [(hMsA, 5, 0)]
def hSD2 : SState := handlerS [40] [5] [] [] [(.load 0 1840 8, 5, 0)]
def hSE : SState := handlerS [] [] [(.r10, .ptr 4 0)] [] [] [] [(.bin .and .W64 (.ptr 0 104) (.lit 15), 1)]
def hSF : SState := handlerS [28] [5] [] []
  [(.bin .add .W64 (.load 0 1480 8) hLsI, 5, 0), (.bin .add .W64 hLsI (.load 0 1480 8), 5, 0)]

end

set_option Elab.async false

sym_walk hwA := run code headJt [9971, 131] 123 hSA
sym_walk hwB := run code headJt [175, 163, 146] 131 hSB
sym_walk hwC := run code headJt [175, 157] 146 hSC
sym_walk hwC2 := run code headJt [175, 9971] 157 hSC2
sym_walk hwD := run code headJt [175, 170] 163 hSA
sym_walk hwD2 := run code headJt [175, 9971] 170 hSD2
sym_walk hwE := run code headJt [4470, 208] 175 hSE
sym_walk hwF := run code headJt [4470, 256, 10517] 208 hSF
sym_walk hwE1 := run code headJt [10251] 10533 hSA
sym_walk hwE2 := run code headJt [10251] 10477 hSA

public section

theorem hwA_leaves : run code headJt [9971, 131] 123 hSA = some
    [⟨[(hcAGt, true), (hcAFp, true)], hwA.S0, .call execErrorNewLabel 10533⟩,
     ⟨[(hcAGt, false), (hcAFp, true)], hwA.S1, .at 131⟩,
     ⟨[(hcAEq, true), (hcAFp, false)], hwA.S2, .at 9971⟩,
     ⟨[(hcAGt, true), (hcAEq, false), (hcAFp, false)], hwA.S0, .call execErrorNewLabel 10533⟩,
     ⟨[(hcAGt, false), (hcAEq, false), (hcAFp, false)], hwA.S1, .at 131⟩] := by
  rw [hwA]; rfl

theorem hwB_leaves : run code headJt [175, 163, 146] 131 hSB = some
    [⟨[(hcBSz, true)], hwB.S0, .call panicBounds 10686⟩,
     ⟨[(hcBAt0, true), (hcBSz, false)], hwB.S1, .at 175⟩,
     ⟨[(hcBT2, true), (hcBAt0, false), (hcBSz, false)], hwB.S2, .at 163⟩,
     ⟨[(hcBT1, true), (hcBT2, false), (hcBAt0, false), (hcBSz, false)], hwB.S3, .at 175⟩,
     ⟨[(hcBT1, false), (hcBT2, false), (hcBAt0, false), (hcBSz, false)], hwB.S3, .at 146⟩] := by
  rw [hwB]; rfl

theorem hwC_leaves : run code headJt [175, 157] 146 hSC = some
    [⟨[(hcCJ, true)], hwC.S0, .call panicBounds 10606⟩,
     ⟨[(hcCMx, true), (hcCJ, false)], hwC.S1, .at 175⟩,
     ⟨[(hcCSz, true), (hcCMx, false), (hcCJ, false)], hwC.S2, .call panicBounds 10606⟩,
     ⟨[(hcCSz, false), (hcCMx, false), (hcCJ, false)], hwC.S3, .at 157⟩] := by
  rw [hwC]; rfl

theorem hwC2_leaves : run code headJt [175, 9971] 157 hSC2 = some
    [⟨[(hcC2, true)], hwC2.S0, .at 175⟩, ⟨[(hcC2, false)], hwC2.S1, .at 9971⟩] := by
  rw [hwC2]; rfl

theorem hwD_leaves : run code headJt [175, 170] 163 hSA = some
    [⟨[(hcDPc, true)], hwD.S0, .at 175⟩,
     ⟨[(hcDSz, true), (hcDPc, false)], hwD.S1, .call panicBounds 10686⟩,
     ⟨[(hcDSz, false), (hcDPc, false)], hwD.S2, .at 170⟩] := by
  rw [hwD]; rfl

theorem hwD2_leaves : run code headJt [175, 9971] 170 hSD2 = some
    [⟨[(hcD2, true)], hwD2.S0, .at 9971⟩, ⟨[(hcD2, false)], hwD2.S1, .at 175⟩] := by
  rw [hwD2]; rfl

theorem hwE_leaves : run code headJt [4470, 208] 175 hSE = some
    [⟨[(hcEA, true), (hcEM, true), (hcEL, true)], hwE.S0, .at 4470⟩,
     ⟨[(hcEA, false), (hcEM, true), (hcEL, true)], hwE.S0, .at 208⟩,
     ⟨[(hcEM, false), (hcEL, true)], hwE.S1, .call execErrorNewLabel 10477⟩,
     ⟨[(hcEB, true), (hcEL, false)], hwE.S2, .call execErrorNewLabel 10477⟩,
     ⟨[(hcEA, true), (hcEB, false), (hcEL, false)], hwE.S0, .at 4470⟩,
     ⟨[(hcEA, false), (hcEB, false), (hcEL, false)], hwE.S0, .at 208⟩] := by
  rw [hwE]; rfl

theorem hwF_leaves : run code headJt [4470, 256, 10517] 208 hSF = some
    [⟨[(hcFJ, true)], hwF.S0, .call panicBounds 10686⟩,
     ⟨[(hcFF, true), (hcFJ, false)], hwF.S1, .at 10517⟩,
     ⟨[(hcFZ, true), (hcFF, false), (hcFJ, false)], hwF.S2, .at 4470⟩,
     ⟨[(hcFZ, false), (hcFF, false), (hcFJ, false)], hwF.S3, .at 256⟩] := by
  rw [hwF]; rfl

theorem hwE1_leaves : run code headJt [10251] 10533 hSA = some [⟨[], hwE1.S0, .at 10251⟩] := by
  rw [hwE1]

theorem hwE2_leaves : run code headJt [10251] 10477 hSA = some [⟨[], hwE2.S0, .at 10251⟩] := by
  rw [hwE2]

/-! ## The leaves' states -/

/-- `ExecError::new`'s call with the fault's tag `t` at slot `528`, out slot `192`. -/
abbrev ErrCallS (S : SState) (t : Nat) (lim : List (Nat × Nat × Nat)) : Prop :=
  S.reg .rdi = some (.ptr 0 200) ∧ S.reg .rcx = some (.ptr 0 536) ∧
    S.reg .rsi = some (.load 0 96 8) ∧ S.reg .rsp = some (.ptr 0 0) ∧
    S.reg .r15 = some (.reg .r15) ∧ writesWithin S lim = true ∧ frameFree true [] lim = true ∧
    (List.range 4).all (fun i ↦ findWrite 0 (536 + i) S.mem == some (.lit t, i)) = true

/-- A leaf that wrote nothing, RSP, R15, R10 and RAX kept. -/
abbrev QuietS (S : SState) : Prop :=
  S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r15 = some (.reg .r15) ∧
    S.reg .r10 = some (.reg .r10) ∧ S.reg .rax = some (.reg .rax)

/-- After `ExecError::new`: the error copied to the result. -/
abbrev CopyS (S : SState) : Prop :=
  WalkMem.copiesAt S.mem 1 0 104 200 = true ∧ writesWithin S [(1, 0, 104)] = true ∧
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r15 = some (.reg .r15)

theorem hwA_S0 : ErrCallS hwA.S0 7 [(0, 0, 8), (0, 536, 544)] := by decide +kernel
theorem hwE_S1 : ErrCallS hwE.S1 8 [(0, 0, 8), (0, 536, 540)] := by decide +kernel
theorem hwE_S2 : ErrCallS hwE.S2 8 [(0, 0, 8), (0, 536, 540)] := by decide +kernel
theorem hwE1_S0 : CopyS hwE1.S0 := by decide +kernel
theorem hwE2_S0 : CopyS hwE2.S0 := by decide +kernel

theorem hwA_S1 : QuietS hwA.S1 ∧ hwA.S1.reg .rbp = some (.reg .rbp) := by decide +kernel

theorem hwA_S2 : hwA.S2.mem = [] ∧ hwA.S2.reg .rax = some (.load 0 528 4) ∧
    hwA.S2.reg .rbx = some (.lit 0) ∧ hwA.S2.reg .rcx = some (.lit 0) ∧
    hwA.S2.reg .rsp = some (.ptr 0 8) ∧ hwA.S2.reg .r15 = some (.reg .r15) := by
  decide +kernel

/-- `hwB`'s writes: the pc to slots `184` and `12`. -/
@[expose] def hBMem : List Write := [⟨0, 192, 8, .un .trunc .W32 (.reg .rbp)⟩, ⟨0, 20, 4, .un .trunc .W32 (.reg .rbp)⟩]

/-- `hwB`'s writes' ranges. -/
@[expose] def hBLim : List (Nat × Nat × Nat) := [(0, 192, 200), (0, 20, 24)]

/-- A `hwB` leaf: its writes, RAX `at[pc]`; RSP, R15, R10 kept. -/
abbrev BLeaf (S : SState) : Prop :=
  S.mem = hBMem ∧ S.reg .rax = some (.load 5 0 4) ∧ S.reg .rsp = some (.ptr 0 8) ∧
    S.reg .r15 = some (.reg .r15) ∧ S.reg .r10 = some (.reg .r10) ∧
    writesWithin S hBLim = true

theorem hB_free : frameFree true [5] hBLim = true := by decide +kernel
theorem hwB_S1 : BLeaf hwB.S1 := by decide +kernel
theorem hwB_S2 : BLeaf hwB.S2 ∧ hwB.S2.reg .rcx = some (.load 0 1400 4) := by decide +kernel
theorem hwB_S3 : BLeaf hwB.S3 := by decide +kernel

theorem hwC_S1 : QuietS hwC.S1 := by decide +kernel
theorem hwC_S3 : QuietS hwC.S3 ∧ hwC.S3.reg .rdi = some (.load 5 24 4) := by decide +kernel
theorem hwC2_S0 : QuietS hwC2.S0 := by decide +kernel
theorem hwC2_S1 : hwC2.S1.mem = [] ∧ hwC2.S1.reg .rax = some (.load 0 20 4) ∧
    hwC2.S1.reg .rbx = some (.bin .merge .W8 (.reg .rbx) (.lit 1)) ∧
    hwC2.S1.reg .rcx = some (.load 0 132 4) ∧ hwC2.S1.reg .rsp = some (.ptr 0 8) ∧
    hwC2.S1.reg .r15 = some (.reg .r15) := by
  decide +kernel
theorem hwD_S0 : QuietS hwD.S0 := by decide +kernel
theorem hwD_S2 : QuietS hwD.S2 := by decide +kernel
theorem hwD2_S0 : hwD2.S0.mem = [] ∧ hwD2.S0.reg .rax = some (.load 0 1096 4) ∧
    hwD2.S0.reg .rbx = some (.bin .merge .W8 (.reg .rbx) (.lit 1)) ∧
    hwD2.S0.reg .rcx = some (.load 0 132 4) ∧ hwD2.S0.reg .rsp = some (.ptr 0 8) ∧
    hwD2.S0.reg .r15 = some (.reg .r15) := by
  decide +kernel
theorem hwD2_S1 : QuietS hwD2.S1 := by decide +kernel

/-- `hwE`'s writes: the iteration's locals. -/
@[expose] def hEMem : List Write :=
  [⟨0, 112, 8, .lit 0⟩, ⟨0, 104, 8, .lit 27⟩, ⟨0, 72, 8, .load 0 132 4⟩, ⟨0, 144, 4, .load 0 20 4⟩,
    ⟨0, 136, 8, .load 0 96 8⟩]

/-- `hwE`'s writes' ranges. -/
@[expose] def hELim : List (Nat × Nat × Nat) :=
  [(0, 112, 120), (0, 104, 112), (0, 72, 80), (0, 144, 148), (0, 136, 144)]

theorem hwE_S0 : hwE.S0.mem = hEMem ∧ hwE.S0.reg .rax = some (.reg .rax) ∧
    hwE.S0.reg .r10 = some (.ptr 4 0) ∧ hwE.S0.reg .rsp = some (.ptr 0 8) ∧
    hwE.S0.reg .r15 = some (.reg .r15) ∧ writesWithin hwE.S0 hELim = true ∧
    frameFree true [] hELim = true := by
  decide +kernel

/-- `hwF`'s writes' ranges. -/
@[expose] def hFLim : List (Nat × Nat × Nat) := [(0, 520, 528), (0, 480, 488), (0, 800, 808)]

theorem hwF_S2 : hwF.S2.mem = [⟨0, 800, 8, hFCnt⟩] ∧ hwF.S2.reg .r10 = some (.reg .r10) ∧
    hwF.S2.reg .rsp = some (.ptr 0 8) ∧ hwF.S2.reg .r15 = some (.reg .r15) ∧
    writesWithin hwF.S2 hFLim = true ∧ frameFree true [5] hFLim = true := by
  decide +kernel

theorem hwF_S3 : hwF.S3.mem = [⟨0, 520, 8, hFSp⟩, ⟨0, 480, 8, .load 5 0 8⟩, ⟨0, 800, 8, hFCnt⟩] ∧
    hwF.S3.reg .rsi = some (.lit 0) ∧ hwF.S3.reg .r10 = some (.reg .r10) ∧
    hwF.S3.reg .rsp = some (.ptr 0 8) ∧ hwF.S3.reg .r15 = some (.reg .r15) ∧
    writesWithin hwF.S3 hFLim = true := by
  decide +kernel

theorem hOut_free : frameFree true [] [(0, 200, 304)] = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
