module

public import ProverX64V3Clmul.DropGlue.RowSet.Exec
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunRun

/-!
# `drop_glue::<Run>`'s blocks, run by the symbolic executor (x86-64)

`core::ptr::drop_glue::<cpu::execute::Run>`, ingested as `Execute.ExecuteRunRun` (23 directives). It
pushes RBX (`rF`), keeps the `Run` in RBX, and drops in turn:

- the `Vec` at `0` (`0` to `4`: the pushes and the test of its capacity, `cmpq $0, (%rdi)`; `5`: the
  call of `free` on its buffer, `movq 8(%rbx), %rdi`);
- the `Vec` at `24` (`7`: `cmpq $0, 24(%rbx)`; `10`: `movq 32(%rbx), %rdi`, the call);
- the `RowSet` at `48` (`12`: `leaq 48(%rbx), %rdi`, the call of `drop_glue::<RowSet>`);
- `prof: Option<Vec<u64>>` at `240` (`15`: `cmpq $0, 240(%rbx)`, `jle`, the capacity as a signed
  number, `None` the niche `2 ^ 63`; `17`: the tail call of `free` on `248(%rbx)`; `20`: the return).

The layout is the assembly's (`.Lfunc_begin521`); the `Run` is 256 bytes, as `RunDropSpec` reads it.
`RunChk` checks what each block's run does, by the kernel.
-/

namespace ProverX64V3Clmul.DropGlue.Run

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Shim.Drop
open ProverX64V3Clmul.DropGlue.RowSet (Runs Same cz)
open ProverX64V3Clmul.Execute.ExecuteRunRun (entryLabel label_2 label_4 label_5)

@[expose] public section

/-- The drop's frame: one push (RBX at `8`), no locals. -/
abbrev rF : Fr := ⟨8, 0, [(.rbx, 8)]⟩

/-- `drop_glue::<RowSet>`'s label. -/
abbrev rowSetLabel : Label := ProverX64V3Clmul.Execute.TraceRowSetRowSet.entryLabel

/-- The function's code. -/
abbrev rCode : List Directive := ProverX64V3Clmul.Execute.ExecuteRunRun.code

/-- The `n` directives of the code from `a`. -/
def sl (a n : Nat) : List Directive := (rCode.drop a).take n

/-- The entry: region 0 the frame, region 1 the `Run`, at RDI. -/
def eS : SState := init [24, 256] [(.rsp, .ptr 0 ((rF.P + 8 : Nat) : Int)), (.rdi, .ptr 1 0)]

/-- After the push: region 1 the `Run`, at RBX, region 2 `free`'s GOT slot. -/
def tS : SState :=
  (init [24, 256, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] [] [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "free")

/-- The callee-saved registers the drop does not push. -/
abbrev kRegs : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

/-- The registers a test keeps. -/
abbrev tRegs : List Reg64 := [.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15]

/-- `prof`'s test, `cmpq $0, 240(%rbx)` and `jle`: its capacity at most `0` as a signed number. -/
abbrev sle : SBool :=
  .or (.not (.beq (.msb .W64 (.load 1 240 8)) (.cmp .subV .W64 (.load 1 240 8) (.lit 0))))
    (.cmp .eq .W64 (.load 1 240 8) (.lit 0))

/-- **What each block of the drop does.** -/
abbrev RunChk : Prop :=
  rCode.length = 23 ∧ rCode[0]? = some (.label entryLabel) ∧ rCode[7]? = some (.label label_2) ∧
  rCode[12]? = some (.label label_4) ∧ rCode[20]? = some (.label label_5) ∧
  Runs (sl 0 5) eS (fun S' x ↦ x = .cond (cz 0) label_2 ∧
    (∀ x ∈ rF.saved, ∀ j < 8, findWrite 0 (x.2 + j) S'.mem = some (.reg x.1, j)) ∧
    (∀ w ∈ S'.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ rF.P + 8) ∧ S'.reg .rsp = some (.ptr 0 8) ∧
    S'.reg .rbx = some (.ptr 1 0) ∧ ∀ r ∈ kRegs, S'.reg r = some (.reg r)) ∧
  Runs (sl 5 2) tS (fun S' x ↦ x = .call "free" ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ keeps tS S' = true ∧ S'.reg .rdi = some (.load 1 8 8)) ∧
  Runs (sl 7 3) tS (fun S' x ↦ x = .cond (cz 24) label_4 ∧ S'.mem = [] ∧ Same tRegs tS S') ∧
  Runs (sl 10 2) tS (fun S' x ↦ x = .call "free" ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ keeps tS S' = true ∧ S'.reg .rdi = some (.load 1 32 8)) ∧
  Runs (sl 12 3) tS (fun S' x ↦ x = .call rowSetLabel ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ keeps tS S' = true ∧ S'.reg .rdi = some (.ptr 1 48)) ∧
  Runs (sl 15 2) tS (fun S' x ↦ x = .cond sle label_5 ∧ S'.mem = [] ∧ Same tRegs tS S') ∧
  Runs (sl 17 3) tS (fun S' x ↦ x = .jump "free" ∧ S'.mem = [] ∧
    S'.reg .rsp = some (.ptr 0 ((rF.P + 8 + 0 : Nat) : Int)) ∧
    (∀ x ∈ rF.saved, S'.reg x.1 = some (.load 0 x.2 8)) ∧ (∀ r ∈ kRegs, S'.reg r = some (.reg r)) ∧
    S'.reg .rdi = some (.load 1 248 8)) ∧
  Runs (sl 20 3) tS (fun S' x ↦ x = .ret (.load 0 (rF.P + 8) 8) ∧ S'.mem = [] ∧
    S'.reg .rsp = some (.ptr 0 ((rF.P + 8 + 8 : Nat) : Int)) ∧
    (∀ x ∈ rF.saved, S'.reg x.1 = some (.load 0 x.2 8)) ∧ ∀ r ∈ kRegs, S'.reg r = some (.reg r))

end

public section

theorem runChk : RunChk := by and_intros <;> decide +kernel

end

end ProverX64V3Clmul.DropGlue.Run
