module

public import ProverX64V3Clmul.Execute.WalkMem.HeadKit
public import ProverX64V3Clmul.Execute.WalkMem.Jt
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
  (249).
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

end

set_option Elab.async false

sym_walk wA := run ExecuteMem.code jt [7396, 138] 126 (handlerS [] [] hdR [])
sym_walk wB := run ExecuteMem.code jt [182, 170, 157, 8089] 138 (handlerS [4] [5] hdR [] [(atA, 5, 0)])
sym_walk wC := run ExecuteMem.code jt [182, 166] 157
  (handlerS [4, 32] [5, 6] (hdR ++ [(.rax, .load 0 1816 8), (.r12, lsI)]) [] [(atA, 5, 0), (lsA, 6, 0)])
sym_walk wC2 := run ExecuteMem.code jt [182, 7396] 166
  (handlerS [4, 32, 40] [5, 6, 7] (hdR ++ [(.rax, mk5), (.rcx, .load 0 1280 8)]) []
    [(atA, 5, 0), (lsA, 6, 0), (msA, 7, 0)])
sym_walk wD := run ExecuteMem.code jt [182, 179] 170 (handlerS [] [] hdR [])
sym_walk wD2 := run ExecuteMem.code jt [182, 7390] 179 (handlerS [40] [5] hdR [] [(.reg .rdx, 5, 0)])
sym_walk wE := run ExecuteMem.code jt [198] 182 (handlerS [] [] hdR [])
sym_walk wF := run ExecuteMem.code jt [3251, 213] 198 (handlerS [4] [5] hdR [] [(atB, 5, 0)] [] [al128])
sym_walk wG := run ExecuteMem.code jt [3251, 249] 213
  (handlerS [4, 32] [5, 6] (hdR ++ [(.rax, lsI), (.rdx, .load 0 1816 8)]) [] [(atB, 5, 0), (lsA, 6, 0)])

public section

theorem wA_S0 : wA.S0.mem = [⟨0, 28, 4, .un .trunc .W32 (.reg .rdi)⟩] ∧
    wA.S0.reg .rdi = some (.reg .rdi) ∧ wA.S0.reg .rcx = some (.reg .rcx) ∧
    wA.S0.reg .rax = some (.reg .rax) ∧ wA.S0.reg .rsp = some (.ptr 0 8) ∧
    wA.S0.reg .rbp = some (.ptr 2 0) ∧ wA.S0.reg .r14 = some (.ptr 3 0) ∧
    writesWithin wA.S0 [(0, 28, 32)] = true ∧ headFree [] [(0, 28, 32)] = true := by heavy_decide

theorem wA_S2 : wA.S2.mem = [⟨0, 28, 4, .un .trunc .W32 (.reg .rdi)⟩] ∧
    wA.S2.reg .rdi = some (.un .trunc .W32 (.reg .rdi)) ∧ wA.S2.reg .rcx = some (.reg .rcx) ∧
    wA.S2.reg .rax = some (.reg .rax) ∧ wA.S2.reg .rsp = some (.ptr 0 8) ∧
    wA.S2.reg .rbp = some (.ptr 2 0) ∧ wA.S2.reg .r14 = some (.ptr 3 0) ∧
    writesWithin wA.S2 [(0, 28, 32)] = true ∧ headFree [] [(0, 28, 32)] = true := by heavy_decide

theorem wA_S3 : wA.S3.mem = [⟨0, 28, 4, .un .trunc .W32 (.reg .rdi)⟩] ∧
    wA.S3.reg .rax = some (.lit 0) ∧ wA.S3.reg .rbx = some (.lit 0) ∧
    wA.S3.reg .rcx = some (.reg .rcx) ∧ wA.S3.reg .rdx = some (.reg .rdx) ∧
    wA.S3.reg .rsp = some (.ptr 0 8) ∧ wA.S3.reg .rbp = some (.ptr 2 0) ∧
    wA.S3.reg .r14 = some (.ptr 3 0) ∧
    writesWithin wA.S3 [(0, 28, 32)] = true ∧ headFree [] [(0, 28, 32)] = true := by heavy_decide

theorem wB_S1 : wB.S1.mem = [⟨0, 440, 8, .un .trunc .W32 (.reg .rdi)⟩] ∧
    wB.S1.reg .rcx = some (.reg .rcx) ∧ wB.S1.reg .rsp = some (.ptr 0 8) ∧
    wB.S1.reg .rbp = some (.ptr 2 0) ∧ wB.S1.reg .r14 = some (.ptr 3 0) ∧
    writesWithin wB.S1 [(0, 440, 448)] = true ∧ headFree [5] [(0, 440, 448)] = true := by heavy_decide

theorem wB_S2 : wB.S2.mem = [⟨0, 440, 8, .un .trunc .W32 (.reg .rdi)⟩] ∧
    wB.S2.reg .rcx = some (.reg .rcx) ∧ wB.S2.reg .rsp = some (.ptr 0 8) ∧
    wB.S2.reg .rbp = some (.ptr 2 0) ∧ wB.S2.reg .r14 = some (.ptr 3 0) ∧
    writesWithin wB.S2 [(0, 440, 448)] = true ∧ headFree [5] [(0, 440, 448)] = true := by heavy_decide

theorem wB_S3 : wB.S3.mem = [⟨0, 440, 8, .un .trunc .W32 (.reg .rdi)⟩] ∧
    wB.S3.reg .rcx = some (.reg .rcx) ∧ wB.S3.reg .rsp = some (.ptr 0 8) ∧
    wB.S3.reg .rbp = some (.ptr 2 0) ∧ wB.S3.reg .r14 = some (.ptr 3 0) ∧
    writesWithin wB.S3 [(0, 440, 448)] = true ∧ headFree [5] [(0, 440, 448)] = true := by heavy_decide

theorem wB_S5 : wB.S5.mem = [⟨0, 440, 8, .un .trunc .W32 (.reg .rdi)⟩] ∧
    wB.S5.reg .rcx = some (.reg .rcx) ∧ wB.S5.reg .rdi = some (.reg .rdi) ∧
    wB.S5.reg .rax = some (.load 0 1816 8) ∧ wB.S5.reg .r12 = some lsI ∧
    wB.S5.reg .rsp = some (.ptr 0 8) ∧
    wB.S5.reg .rbp = some (.ptr 2 0) ∧ wB.S5.reg .r14 = some (.ptr 3 0) ∧
    writesWithin wB.S5 [(0, 440, 448)] = true ∧ headFree [5] [(0, 440, 448)] = true := by heavy_decide

end

end ProverX64V3Clmul.Execute.WalkMem
