module

public import ProverX64V3Clmul.Execute.WalkMem.HeadKit
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public meta import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public meta import ProverX64V3Clmul.Execute.WalkMem.Bridge
public meta import ProverX64V3Clmul.Execute.WalkMem.HeadKit
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s loop head: its walks (x86-64)

The loop's head (`.LBB484_1`, 126, to the hint loop's body `.LBB484_27`, 249, or the dispatch
`.LBB484_544`, 3251), walked in stages cut where the next stage loads from a region the previous
one could not name:

- `wA` (126): the halt test; `.LBB484_5` (138), the halt's write-back (7396), or `ExecError::new`
  of `HaltOutsideMain` (returning to 8018);
- `wB` (138, `at[pc]`): `at[pc]` zero (`.LBB484_16`, 182), the stop's tag `At` (`.LBB484_13`, 170),
  `First` up to the list's mark (157), or `panic_bounds_check`;
- `wC` (157, the list): no mark (182), or up to the marked stream's cursor (166);
- `wC2` (166, the stream): not at its start (182), or `Stop::First` reached (7396);
- `wD` (170): another pc (182), or up to the stop's stream's cursor (179);
- `wD2` (179, the stop's stream): not the stop's pops (182), or `Stop::At` reached (7390);
- `wE` (182): the step limit (`ExecError::new` of `StepLimit`, returning to 7951), or the pc, step
  count, program and the `Mem`'s pc written (`.LBB484_20`, 198);
- `wF` (198, `at[pc]`): no hints (3251), or up to the list (213);
- `wG` (213, the list): its hints' count, pointer and streams written; none (3251) or the body
  (249);
- `wErrS` (7951) and `wErrH` (8018), back from the head's `ExecError::new`: the error copied to
  the result, then the error exit (7658).

A list's region is its 28 bytes the plan's reads cover (`shared_lists`): the hints' pointer and
count, the first stream, the mark.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- `at[pc]`'s address, the pc in EDI. -/
def atA : Sym := .bin .add .W64 (.load 0 1832 8) (.bin .mul .W64 (.un .trunc .W32 (.reg .rdi)) (.lit 4))

/-- `at[pc]`'s address, the pc in RCX. -/
def atB : Sym := .bin .add .W64 (.load 0 1832 8) (.bin .mul .W64 (.reg .rcx) (.lit 4))

/-- `32 (at[pc] - 1)`, the list's offset. -/
def lsI : Sym := .bin .shl .W64 (.bin .sub .W64 (.load 5 0 4) (.lit 1)) (.lit 5)

/-- The list's address. -/
def lsA : Sym := .bin .add .W64 (.load 0 1816 8) lsI

/-- `5 mark`. -/
def mk5 : Sym := .bin .add .W64 (.load 6 24 4) (.bin .mul .W64 (.load 6 24 4) (.lit 4))

/-- The marked stream's address. -/
def msA : Sym := .bin .add .W64 (.load 0 1280 8) (.bin .mul .W64 mk5 (.lit 8))

/-- The registers every stage knows: RBP the `Mem`, R14 the `Run`. -/
def hdR : List (Reg64 × Sym) := [(.rbp, .ptr 2 0), (.r14, .ptr 3 0)]

/-- The frame's offset `136` (the slot `128`) 16-aligned. -/
def al128 : Sym × Nat := (.bin .and .W64 (.ptr 0 136) (.lit 15), 1)

/-- The streams past the list's first: `streams.len() - first`. -/
abbrev nsF : Sym := .bin .sub .W64 (.load 0 1808 8) (.load 6 16 8)

/-- The hints' count, `min(streams.len() - first, hints.len())`. -/
abbrev cntS : Sym := .ite (.cmp .ult .W64 nsF (.load 6 8 8)) nsF (.load 6 8 8)

/-- The hints' streams' pointer, `streams + 4 first`. -/
abbrev spS : Sym := .bin .add .W64 (.load 0 2128 8) (.bin .mul .W64 (.load 6 16 8) (.lit 4))

end

set_option Elab.async false

sym_walk wA := run ExecuteMem.code jt [7396, 138] 126 (handlerS [] [] hdR [])
sym_walk wB := run ExecuteMem.code jt [182, 170, 157, 8089] 138 (handlerS [4] [5] hdR [] [(atA, 5, 0)])
sym_walk wC := run ExecuteMem.code jt [182, 166] 157
  (handlerS [4, 28] [5, 6] (hdR ++ [(.rax, .load 0 1816 8), (.r12, lsI)]) [] [(atA, 5, 0), (lsA, 6, 0)])
sym_walk wC2 := run ExecuteMem.code jt [182, 7396] 166
  (handlerS [4, 28, 40] [5, 6, 7] (hdR ++ [(.rax, mk5), (.rcx, .load 0 1280 8)]) []
    [(atA, 5, 0), (lsA, 6, 0), (msA, 7, 0)])
sym_walk wD := run ExecuteMem.code jt [182, 179] 170 (handlerS [] [] hdR [])
sym_walk wD2 := run ExecuteMem.code jt [182, 7390] 179 (handlerS [40] [5] hdR [] [(.reg .rdx, 5, 0)])
sym_walk wE := run ExecuteMem.code jt [198] 182 (handlerS [] [] hdR [])
sym_walk wF := run ExecuteMem.code jt [3251, 213] 198 (handlerS [4] [5] hdR [] [(atB, 5, 0)] [] [al128])
sym_walk wG := run ExecuteMem.code jt [3251, 249] 213
  (handlerS [4, 28] [5, 6] (hdR ++ [(.rax, lsI), (.rdx, .load 0 1816 8)]) [] [(lsA, 6, 0)])
sym_walk wErrS := run ExecuteMem.code jt [7658] 7951 (handlerS [] [] [] [])
sym_walk wErrH := run ExecuteMem.code jt [7658] 8018 (handlerS [] [] [] [])

public section

theorem wA_S0 : wA.S0.mem = [⟨0, 28, 4, .un .trunc .W32 (.reg .rdi)⟩] ∧
    wA.S0.reg .rdi = some (.reg .rdi) ∧ wA.S0.reg .rcx = some (.reg .rcx) ∧
    wA.S0.reg .rax = some (.reg .rax) ∧ wA.S0.reg .rsp = some (.ptr 0 8) ∧
    wA.S0.reg .rbp = some (.ptr 2 0) ∧ wA.S0.reg .r14 = some (.ptr 3 0) ∧
    writesWithin wA.S0 [(0, 28, 32)] = true ∧ headFree [] [(0, 28, 32)] = true := by decide +kernel

theorem wA_S2 : wA.S2.mem = [⟨0, 28, 4, .un .trunc .W32 (.reg .rdi)⟩] ∧
    wA.S2.reg .rdi = some (.un .trunc .W32 (.reg .rdi)) ∧ wA.S2.reg .rcx = some (.reg .rcx) ∧
    wA.S2.reg .rax = some (.reg .rax) ∧ wA.S2.reg .rsp = some (.ptr 0 8) ∧
    wA.S2.reg .rbp = some (.ptr 2 0) ∧ wA.S2.reg .r14 = some (.ptr 3 0) ∧
    writesWithin wA.S2 [(0, 28, 32)] = true ∧ headFree [] [(0, 28, 32)] = true := by decide +kernel

theorem wA_S3 : wA.S3.mem = [⟨0, 28, 4, .un .trunc .W32 (.reg .rdi)⟩] ∧
    wA.S3.reg .rax = some (.lit 0) ∧ wA.S3.reg .rbx = some (.lit 0) ∧
    wA.S3.reg .rcx = some (.reg .rcx) ∧ wA.S3.reg .rdx = some (.reg .rdx) ∧
    wA.S3.reg .rsp = some (.ptr 0 8) ∧ wA.S3.reg .rbp = some (.ptr 2 0) ∧
    wA.S3.reg .r14 = some (.ptr 3 0) ∧
    writesWithin wA.S3 [(0, 28, 32)] = true ∧ headFree [] [(0, 28, 32)] = true := by decide +kernel

theorem wB_S1 : wB.S1.mem = [⟨0, 440, 8, .un .trunc .W32 (.reg .rdi)⟩] ∧
    wB.S1.reg .rcx = some (.reg .rcx) ∧ wB.S1.reg .rsp = some (.ptr 0 8) ∧
    wB.S1.reg .rbp = some (.ptr 2 0) ∧ wB.S1.reg .r14 = some (.ptr 3 0) ∧
    writesWithin wB.S1 [(0, 440, 448)] = true ∧ headFree [5] [(0, 440, 448)] = true := by decide +kernel

theorem wB_S2 : wB.S2.mem = [⟨0, 440, 8, .un .trunc .W32 (.reg .rdi)⟩] ∧
    wB.S2.reg .rcx = some (.reg .rcx) ∧ wB.S2.reg .rsp = some (.ptr 0 8) ∧
    wB.S2.reg .rbp = some (.ptr 2 0) ∧ wB.S2.reg .r14 = some (.ptr 3 0) ∧
    writesWithin wB.S2 [(0, 440, 448)] = true ∧ headFree [5] [(0, 440, 448)] = true := by decide +kernel

theorem wB_S3 : wB.S3.mem = [⟨0, 440, 8, .un .trunc .W32 (.reg .rdi)⟩] ∧
    wB.S3.reg .rcx = some (.reg .rcx) ∧ wB.S3.reg .rsp = some (.ptr 0 8) ∧
    wB.S3.reg .rbp = some (.ptr 2 0) ∧ wB.S3.reg .r14 = some (.ptr 3 0) ∧
    writesWithin wB.S3 [(0, 440, 448)] = true ∧ headFree [5] [(0, 440, 448)] = true := by decide +kernel

theorem wB_S5 : wB.S5.mem = [⟨0, 440, 8, .un .trunc .W32 (.reg .rdi)⟩] ∧
    wB.S5.reg .rcx = some (.reg .rcx) ∧ wB.S5.reg .rdi = some (.reg .rdi) ∧
    wB.S5.reg .rax = some (.load 0 1816 8) ∧ wB.S5.reg .r12 = some lsI ∧
    wB.S5.reg .rsp = some (.ptr 0 8) ∧
    wB.S5.reg .rbp = some (.ptr 2 0) ∧ wB.S5.reg .r14 = some (.ptr 3 0) ∧
    writesWithin wB.S5 [(0, 440, 448)] = true ∧ headFree [5] [(0, 440, 448)] = true := by decide +kernel

/-- `HaltOutsideMain`'s call: `out` the slot `144`, the fault the slot `464` (its tag `7`, `fp`). -/
theorem wA_S1 : wA.S1.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 7⟩, ⟨0, 476, 4, .load 0 100 4⟩,
      ⟨0, 28, 4, .un .trunc .W32 (.reg .rdi)⟩] ∧
    wA.S1.reg .rdi = some (.ptr 0 152) ∧ wA.S1.reg .rcx = some (.ptr 0 472) ∧
    wA.S1.reg .rsi = some (.load 0 48 8) ∧ wA.S1.reg .rdx = some (.reg .rdx) ∧
    wA.S1.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wA.S1 [(0, 0, 8), (0, 28, 32), (0, 472, 480)] = true ∧
    headFree [] [(0, 0, 8), (0, 28, 32), (0, 472, 480)] = true := by decide +kernel

theorem wC_S0 : wC.S0.mem = [] ∧ writesWithin wC.S0 [] = true ∧ wC.S0.reg .rcx = some (.reg .rcx) ∧
    wC.S0.reg .rsp = some (.ptr 0 8) ∧ wC.S0.reg .rbp = some (.ptr 2 0) ∧
    wC.S0.reg .r14 = some (.ptr 3 0) := by decide +kernel

theorem wC_S2 : wC.S2.mem = [] ∧ writesWithin wC.S2 [] = true ∧ wC.S2.reg .rax = some mk5 ∧
    wC.S2.reg .rdi = some (.reg .rdi) ∧
    wC.S2.reg .rcx = some (.load 0 1280 8) ∧ wC.S2.reg .rdx = some (.reg .rcx) ∧
    wC.S2.reg .rsp = some (.ptr 0 8) ∧ wC.S2.reg .rbp = some (.ptr 2 0) ∧
    wC.S2.reg .r14 = some (.ptr 3 0) := by decide +kernel

theorem wC2_S0 : wC2.S0.mem = [] ∧ writesWithin wC2.S0 [] = true ∧ wC2.S0.reg .rcx = some (.reg .rdx) ∧
    wC2.S0.reg .rsp = some (.ptr 0 8) ∧ wC2.S0.reg .rbp = some (.ptr 2 0) ∧
    wC2.S0.reg .r14 = some (.ptr 3 0) := by decide +kernel

theorem wC2_S1 : wC2.S1.mem = [] ∧ writesWithin wC2.S1 [] = true ∧ wC2.S1.reg .rax = some (.load 0 100 4) ∧
    wC2.S1.reg .rbx = some (.bin .merge .W8 (.reg .rbx) (.lit 1)) ∧
    wC2.S1.reg .rcx = some (.reg .rdx) ∧ wC2.S1.reg .rdx = some (.load 0 28 4) ∧
    wC2.S1.reg .rsp = some (.ptr 0 8) ∧ wC2.S1.reg .rbp = some (.ptr 2 0) ∧
    wC2.S1.reg .r14 = some (.ptr 3 0) := by decide +kernel

theorem wD_S0 : wD.S0.mem = [] ∧ writesWithin wD.S0 [] = true ∧ wD.S0.reg .rcx = some (.reg .rcx) ∧
    wD.S0.reg .rsp = some (.ptr 0 8) ∧ wD.S0.reg .rbp = some (.ptr 2 0) ∧
    wD.S0.reg .r14 = some (.ptr 3 0) := by decide +kernel

theorem wD_S2 : wD.S2.mem = [] ∧ writesWithin wD.S2 [] = true ∧ wD.S2.reg .rax = some (.load 0 2120 8) ∧
    wD.S2.reg .rdx = some (.load 0 2112 8) ∧ wD.S2.reg .rcx = some (.reg .rcx) ∧
    wD.S2.reg .rsp = some (.ptr 0 8) ∧ wD.S2.reg .rbp = some (.ptr 2 0) ∧
    wD.S2.reg .r14 = some (.ptr 3 0) := by decide +kernel

theorem wD2_S0 : wD2.S0.mem = [] ∧ writesWithin wD2.S0 [] = true ∧ wD2.S0.reg .rcx = some (.reg .rcx) ∧
    wD2.S0.reg .rsp = some (.ptr 0 8) ∧ wD2.S0.reg .rbp = some (.ptr 2 0) ∧
    wD2.S0.reg .r14 = some (.ptr 3 0) := by decide +kernel

/-- `StepLimit`'s call: `out` the slot `144`, the fault the slot `464` (its tag `8`). -/
theorem wE_S0 : wE.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 8⟩] ∧
    wE.S0.reg .rdi = some (.ptr 0 152) ∧ wE.S0.reg .rcx = some (.ptr 0 472) ∧
    wE.S0.reg .rsi = some (.load 0 48 8) ∧ wE.S0.reg .rdx = some (.load 0 28 4) ∧
    wE.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wE.S0 [(0, 0, 8), (0, 472, 476)] = true ∧
    headFree [] [(0, 0, 8), (0, 472, 476)] = true := by decide +kernel

/-- The pc (`80`), the program (`72`), the step count (`1232`) and the `Mem`'s pc written. -/
theorem wE_S1 : wE.S1.mem = [⟨0, 88, 4, .load 0 28 4⟩, ⟨0, 80, 8, .load 0 48 8⟩,
      ⟨2, 764, 4, .load 0 28 4⟩, ⟨0, 1240, 8, .reg .rcx⟩] ∧
    wE.S1.reg .rcx = some (.load 0 440 8) ∧
    wE.S1.reg .rsp = some (.ptr 0 8) ∧ wE.S1.reg .rbp = some (.ptr 2 0) ∧
    wE.S1.reg .r14 = some (.ptr 3 0) ∧
    writesWithin wE.S1 [(0, 80, 92), (0, 1240, 1248), (2, 764, 768)] = true ∧
    headFree [] [(0, 80, 92), (0, 1240, 1248), (2, 764, 768)] = true := by decide +kernel

/-- `fp` (`48`), the reduction constant (`128`) and `136` written. -/
theorem wF_S0 : wF.S0.mem = [⟨0, 144, 8, .lit 0⟩, ⟨0, 136, 8, .lit 27⟩, ⟨0, 56, 8, .load 0 100 4⟩] ∧
    wF.S0.reg .rsp = some (.ptr 0 8) ∧ wF.S0.reg .rbp = some (.ptr 2 0) ∧
    wF.S0.reg .r14 = some (.ptr 3 0) ∧
    writesWithin wF.S0 [(0, 56, 64), (0, 136, 152)] = true ∧
    slotFree [5] [(0, 56, 64), (0, 136, 152)] = true := by decide +kernel

theorem wF_S2 : wF.S2.mem = [⟨0, 144, 8, .lit 0⟩, ⟨0, 136, 8, .lit 27⟩, ⟨0, 56, 8, .load 0 100 4⟩] ∧
    wF.S2.reg .rax = some lsI ∧ wF.S2.reg .rdx = some (.load 0 1816 8) ∧
    wF.S2.reg .rsp = some (.ptr 0 8) ∧ wF.S2.reg .rbp = some (.ptr 2 0) ∧
    wF.S2.reg .r14 = some (.ptr 3 0) ∧
    writesWithin wF.S2 [(0, 56, 64), (0, 136, 152)] = true ∧
    slotFree [5] [(0, 56, 64), (0, 136, 152)] = true := by decide +kernel

/-- No hints: the count (`1016`) written. -/
theorem wG_S1 : wG.S1.mem = [⟨0, 1024, 8, cntS⟩] ∧
    wG.S1.reg .rsp = some (.ptr 0 8) ∧ wG.S1.reg .rbp = some (.ptr 2 0) ∧
    wG.S1.reg .r14 = some (.ptr 3 0) ∧
    writesWithin wG.S1 [(0, 1024, 1032)] = true ∧ slotFree [5, 6] [(0, 1024, 1032)] = true := by
  decide +kernel

/-- The hint loop's locals written: the count (`1016`), the hints' pointer (`744`), the streams'
(`968`); RDX the index `0`. -/
theorem wG_S2 : wG.S2.mem = [⟨0, 976, 8, spS⟩, ⟨0, 752, 8, .load 6 0 8⟩, ⟨0, 1024, 8, cntS⟩] ∧
    wG.S2.reg .rdx = some (.lit 0) ∧
    wG.S2.reg .rsp = some (.ptr 0 8) ∧ wG.S2.reg .rbp = some (.ptr 2 0) ∧
    wG.S2.reg .r14 = some (.ptr 3 0) ∧
    writesWithin wG.S2 [(0, 752, 760), (0, 976, 984), (0, 1024, 1032)] = true ∧
    slotFree [5, 6] [(0, 752, 760), (0, 976, 984), (0, 1024, 1032)] = true := by decide +kernel

/-- **After `StepLimit`'s `ExecError::new`** (7951): the error's 104 bytes copied from the slot
`144` (region `0`'s `152`) to the result (`.LBB484_1056`), then the error exit (7658). -/
theorem wErrS_leaf : copiesAt wErrS.S0.mem 1 0 104 152 = true ∧
    writesWithin wErrS.S0 [(1, 0, 104)] = true ∧ wErrS.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **After `HaltOutsideMain`'s `ExecError::new`** (8018): as `wErrS_leaf`. -/
theorem wErrH_leaf : copiesAt wErrH.S0.mem 1 0 104 152 = true ∧
    writesWithin wErrH.S0 [(1, 0, 104)] = true ∧ wErrH.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.WalkMem
