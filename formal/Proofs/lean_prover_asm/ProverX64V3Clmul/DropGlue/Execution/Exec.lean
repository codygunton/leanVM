module

public import ProverX64V3Clmul.DropGlue.RowSet.Exec
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecutionExecution
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceTraceTrace2

/-!
# `drop_glue::<Execution>`'s blocks, run by the symbolic executor (x86-64)

`core::ptr::drop_glue::<cpu::execute::Execution>`, ingested as `Execute.ExecuteExecutionExecution`
(39 directives). It pushes RBX and R12 to R15 (`RowSet.tF`), keeps the `Execution` in RBX, and drops:

- `mem.pages: Vec<Box<[Cell; PAGE]>>` at `0`: R14 its buffer, R15 its length (`0` to `10`, the end
  if none); R12 the index from `0`, R13 `free` (`11`); per page, its box loaded and the index moved
  on (`14`: `movq (%r14,%r12,8), %rdi`, `incq %r12`), the call of `free` (`17`), the test of the
  index against the length (`18`); then the test of the capacity (`20`: `cmpq $0, (%rbx)`) and the
  call of `free` on the buffer (`23`: `movq %r14, %rdi`);
- `unconstrained_reads: Vec<u32>` at `32` (`25`: `cmpq $0, 32(%rbx)`; `28`: `movq 40(%rbx), %rdi`);
- the `Trace` at `56`: the tail call of `drop_glue::<Trace>` (`30`: `addq $56, %rbx`, the pops,
  `jmp`), its pinned copy `Execute.TraceTraceTrace2`.

The layout is the assembly's (`.Lfunc_begin15`); the `Execution` is 264 bytes, as
`ExecutionDropSpec` reads it. `ExecChk` checks what each block's run does, by the kernel.
-/

namespace ProverX64V3Clmul.DropGlue.Execution

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Shim.Drop
open ProverX64V3Clmul.DropGlue.RowSet (tF nS Runs Same cz tz)
open ProverX64V3Clmul.Execute.ExecuteExecutionExecution (entryLabel label_2 label_3 label_5 label_7)

@[expose] public section

/-- `drop_glue::<Trace>`'s pinned copy's label. -/
abbrev traceLabel : Label := ProverX64V3Clmul.Execute.TraceTraceTrace2.entryLabel

/-- The function's code. -/
abbrev xCode : List Directive := ProverX64V3Clmul.Execute.ExecuteExecutionExecution.code

/-- The `n` directives of the code from `a`. -/
def sl (a n : Nat) : List Directive := (xCode.drop a).take n

/-- The entry: region 0 the frame, region 1 the `Execution`, at RDI. -/
def eS : SState := init [56, 264] [(.rsp, .ptr 0 ((tF.P + 8 : Nat) : Int)), (.rdi, .ptr 1 0)]

/-- After the pushes: region 1 the `Execution`, at RBX, region 2 `free`'s GOT slot. -/
def tS : SState :=
  (init [56, 264, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] [] [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "free")

/-- A page's box's address in the buffer, `r14 + 8 r12`. -/
abbrev pA : Sym := .bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r12) (.lit 8))

/-- A page's slot: region 1 the 8 bytes at `pA`. -/
def pS : SState := init [56, 8] [(.rsp, .ptr 0 8)] [] [] [(pA, 1, 0)]

/-- The call of a page's `free`: R13 `free`. -/
def cS : SState := init [56] [(.rsp, .ptr 0 8), (.r13, .label "free")]

/-- The registers the pages' loop keeps. -/
abbrev lRegs : List Reg64 := [.rsp, .rbx, .rbp, .r13, .r14, .r15]

/-- The registers the tests after the pages' loop keep. -/
abbrev xRegs : List Reg64 := [.rsp, .rbx, .rbp, .r14]

/-- **What each block of the drop does.** -/
abbrev ExecChk : Prop :=
  xCode.length = 39 ∧ xCode[0]? = some (.label entryLabel) ∧ xCode[14]? = some (.label label_2) ∧
  xCode[20]? = some (.label label_3) ∧ xCode[25]? = some (.label label_5) ∧
  xCode[30]? = some (.label label_7) ∧
  Runs (sl 0 11) eS (fun S' x ↦ x = .cond (tz 16) label_3 ∧
    (∀ x ∈ tF.saved, ∀ j < 8, findWrite 0 (x.2 + j) S'.mem = some (.reg x.1, j)) ∧
    (∀ w ∈ S'.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ tF.P + 8) ∧ S'.reg .rsp = some (.ptr 0 8) ∧
    S'.reg .rbx = some (.ptr 1 0) ∧ S'.reg .rbp = some (.reg .rbp) ∧ S'.reg .r14 = some (.load 1 8 8) ∧
    S'.reg .r15 = some (.load 1 16 8)) ∧
  Runs (sl 11 3) tS (fun S' x ↦ x = .fall ∧ S'.mem = [] ∧ Same [.rsp, .rbx, .rbp, .r14, .r15] tS S' ∧
    S'.reg .r12 = some (.lit 0) ∧ S'.reg .r13 = some (.label "free")) ∧
  Runs (sl 14 3) pS (fun S' x ↦ x = .fall ∧ S'.mem = [] ∧ Same lRegs pS S' ∧
    S'.reg .rdi = some (.load 1 0 8) ∧ S'.reg .r12 = some (.bin .add .W64 (.reg .r12) (.lit 1))) ∧
  Runs (sl 17 1) cS (fun S' x ↦ x = .call "free" ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ keeps cS S' = true ∧ S'.reg .rdi = some (.reg .rdi)) ∧
  Runs (sl 18 2) nS (fun S' x ↦ x = .cond (.not (.cmp .eq .W64 (.reg .r15) (.reg .r12))) label_2 ∧
    S'.mem = [] ∧ Same [.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15] nS S') ∧
  Runs (sl 20 3) tS (fun S' x ↦ x = .cond (cz 0) label_5 ∧ S'.mem = [] ∧ Same xRegs tS S') ∧
  Runs (sl 23 2) tS (fun S' x ↦ x = .call "free" ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ keeps tS S' = true ∧ S'.reg .rdi = some (.reg .r14)) ∧
  Runs (sl 25 3) tS (fun S' x ↦ x = .cond (cz 32) label_7 ∧ S'.mem = [] ∧ Same xRegs tS S') ∧
  Runs (sl 28 2) tS (fun S' x ↦ x = .call "free" ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ keeps tS S' = true ∧ S'.reg .rdi = some (.load 1 40 8)) ∧
  Runs (sl 30 9) tS (fun S' x ↦ x = .jump traceLabel ∧ S'.mem = [] ∧
    S'.reg .rsp = some (.ptr 0 ((tF.P + 8 + 0 : Nat) : Int)) ∧
    (∀ x ∈ tF.saved, S'.reg x.1 = some (.load 0 x.2 8)) ∧ S'.reg .rbp = some (.reg .rbp) ∧
    S'.reg .rdi = some (.ptr 1 56))

end

public section

theorem execChk : ExecChk := by and_intros <;> decide +kernel

end

end ProverX64V3Clmul.DropGlue.Execution
