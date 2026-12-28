module

public import ProverAsm.Witness.X64.Tramp.Fc.Interfaces
public import ProverAsm.Witness.X64.Tramp.Round.Walks
public import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Witness.X64.Tramp.Fc.Interfaces
public meta import ProverAsm.Witness.X64.Tramp.Round.Walks
public meta import Elf.X64.Sym.WalkCmd

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Lanes ProverAsm.Witness.X64.Tramp.Round
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Statement.Keccak (rcLabel)

@[expose] public section

/-- χ's prologue's template: region 0 the frame, its words `224` and `128` ghosts 24 and 25. -/
def cpT : Tpl where
  sizes := [fcFrameBytes]
  ro := [0]
  regs := [(.rsp, .ptr 0 0)]
  known := [⟨0, 224, 8, .var 24⟩, ⟨0, 128, 8, .var 25⟩]

/-- The lane loop's head, lane `L`: region 0 the frame, its word `128` `u + 32` (region 1 `u`). -/
def chT (L : Nat) : Tpl where
  sizes := [fcFrameBytes, 102400]
  ro := [0, 1]
  regs := [(.rsp, .ptr 0 0), (.rdx, .lit L), (.r9, .lit 0), (.r10, .lit 14757395258967641293)]
  known := [⟨0, 128, 8, .ptr 1 32⟩]

/-- ι's loop's template: region 0 the position RAX's 64 bytes of the state (ghost 50, RBX), region
1 the round constant (R11 its table, R14 the round, ghost 41). -/
def fiT : Tpl where
  sizes := [64, 8]
  ro := [1]
  regs := [(.rbx, .var 50), (.r14, .var 41), (.rax, .var 40), (.rcx, .lit 64), (.r11, .label rcLabel)]
  aliases := [(rcAddr, 1, 0), (posAddr, 0, 0)]

/-- ι's entry: RBX from the frame's word `40` (ghost 50). -/
def ieT : Tpl where
  sizes := [fcFrameBytes]
  ro := [0]
  regs := [(.rsp, .ptr 0 0)]
  known := [⟨0, 40, 8, .var 50⟩]

/-- The lane loop's head's leaf for lane `L`: one leaf at the word loop, nothing written; RSI and
RDI lanes `L + 1` and `L + 2` along the row of `u` plus 32, R8 zero, RBX `u + 32`, the other
registers the template's. -/
def chOk (L : Nat) : Bool :=
  match run fcCode (jumpTable fcCode) [812] 784 (chT L).S with
  | some [⟨[], S, .at 812⟩] =>
    S.mem.isEmpty &&
      S.reg .rsi == some (.ptr 1 ((32 + 4096 * alongLane L 1 : Nat) : Int)) &&
      S.reg .rdi == some (.ptr 1 ((32 + 4096 * alongLane L 2 : Nat) : Int)) &&
      S.reg .r8 == some (.lit 0) && S.reg .rbx == some (.ptr 1 32) &&
      allRegs.all fun r ↦ decide (r = .rsi ∨ r = .rdi ∨ r = .r8 ∨ r = .rbx) ||
        S.reg r == (chT L).S.reg r
  | _ => false

/-- The registers `from_committed`'s χ loops keep. -/
def fcChiKept : List Reg64 := [.rbx, .rsp, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- The registers ι's loop changes. -/
def fcIotaRegs : List Reg64 := [.rax, .rcx, .rdx, .rdi]

/-- The registers ι's loop keeps. -/
def fcIotaKept : List Reg64 :=
  [.rbx, .rsi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- The registers ι's entry keeps. -/
def fcEntryKept : List Reg64 :=
  [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk fwP := run fcCode (jumpTable fcCode) [784] 774 cpT.S

sym_walk fwI := run fcCode (jumpTable fcCode) [812, 784, 829] 812 iT.S

sym_walk fwE := run fcCode (jumpTable fcCode) [833] 829 ieT.S

sym_walk fwL := run fcCode (jumpTable fcCode) [833, 853, 933] 833 fiT.S

/-! ## The walks' leaves, by the kernel on the literal states -/

theorem fwP_facts : fwP.S0.reg .rax = some (.var 24) ∧ fwP.S0.reg .rcx = some (.var 25) ∧
    fwP.S0.reg .rdx = some (.lit 0) ∧ fwP.S0.reg .rsp = some (.ptr 0 0) ∧
    fwP.S0.reg .r9 = some (.lit 0) ∧ fwP.S0.reg .r10 = some (.lit 14757395258967641293) ∧
    fwP.S0.reg .r11 = some (.label rcLabel) ∧ fwP.S0.reg .r12 = some (.ptr 0 928) ∧
    fwP.S0.reg .r13 = some (.ptr 0 896) ∧ fwP.S0.reg .r15 = some (.ptr 0 992) ∧ fwP.S0.mem = [] ∧
    ∀ r ∈ [Reg64.rbx, .rbp, .r14], fwP.S0.reg r = some (.reg r) := by
  decide +kernel

/-- **The lane loop's head**, for every lane. -/
theorem ch_ok : ∀ L < 25, chOk L = true := by decide +kernel

theorem fwI_bytes : ∀ i < 64, findWrite 0 i fwI.S0.mem = some (chiSym (8 * (i / 8)), i % 8) := by
  decide +kernel

theorem fwI_mem : fwI.S1.mem = fwI.S0.mem := by decide +kernel

theorem fwI_within : writesWithin fwI.S0 [(0, 0, 64)] = true := by decide +kernel

theorem fwI_regs0 : fwI.S0.reg .rax = some (.var 30) ∧ fwI.S0.reg .rcx = some (.var 31) ∧
    fwI.S0.reg .rsi = some (.var 32) ∧ fwI.S0.reg .rdi = some (.var 33) ∧
    fwI.S0.reg .r8 = some (.bin .add .W64 (.lit 64) (.var 34)) ∧ fwI.S0.reg .rdx = some (.var 35) ∧
    ∀ r ∈ fcChiKept, fwI.S0.reg r = some (.reg r) := by
  decide +kernel

theorem fwI_regs1 : fwI.S1.reg .rax = some (.bin .add .W64 (.lit 4096) (.var 30)) ∧
    fwI.S1.reg .rcx = some (.bin .add .W64 (.lit 4096) (.var 31)) ∧
    fwI.S1.reg .r8 = some (.bin .add .W64 (.lit 64) (.var 34)) ∧
    fwI.S1.reg .rdx = some (.bin .add .W64 (.var 35) (.lit 1)) ∧
    ∀ r ∈ fcChiKept, fwI.S1.reg r = some (.reg r) := by
  decide +kernel

theorem fwE_facts : fwE.S0.reg .rax = some (.lit 0) ∧ fwE.S0.reg .rcx = some (.lit 64) ∧
    fwE.S0.reg .rbx = some (.var 50) ∧ fwE.S0.reg .rsp = some (.ptr 0 0) ∧ fwE.S0.mem = [] ∧
    ∀ r ∈ fcEntryKept, fwE.S0.reg r = some (.reg r) := by
  decide +kernel

theorem fwL_bytes : ∀ i < 64, findWrite 0 i fwL.S3.mem =
    some (.bin .xor .W64 onesLane (.load 0 (8 * (i / 8)) 8), i % 8) := by
  decide +kernel

theorem fwL_within : writesWithin fwL.S3 [(0, 0, 64)] = true := by decide +kernel

theorem fwL_nil : fwL.S0.mem = [] ∧ fwL.S1.mem = [] := by decide +kernel

theorem fwL_regs : fwL.S0.reg .rax = some (.var 40) ∧ fwL.S0.reg .rcx = some (.lit 64) ∧
    fwL.S1.reg .rax = some (.bin .add .W64 (.var 40) (.lit 1)) ∧ fwL.S1.reg .rcx = some (.lit 64) ∧
    fwL.S3.reg .rax = some (.bin .add .W64 (.var 40) (.lit 1)) ∧
    fwL.S3.reg .rcx = some (.ite (.not (.cmp .ult .W64 (.bin .add .W64 (.var 40) (.lit 1)) (.lit 65)))
      (.bin .add .W64 (.var 40) (.lit 1)) (.lit 64)) ∧
    ∀ r ∈ fcIotaKept, fwL.S0.reg r = fiT.S.reg r ∧ fwL.S1.reg r = fiT.S.reg r ∧
      fwL.S3.reg r = fiT.S.reg r := by
  decide +kernel

end

end ProverAsm.Witness.X64.Tramp.Fc
