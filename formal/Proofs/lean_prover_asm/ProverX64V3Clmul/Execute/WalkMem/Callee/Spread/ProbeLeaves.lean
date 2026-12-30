module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.States
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Mem::spread` (x86-64): the probe's leaves

The leaves of the probe's walks (`wPop`, `wGrp`, `wBit`, `wCmp`), as `Over.WalkProbe` states
`Segment::over`'s: hashbrown's `find` for the popped cell in the links' table.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.MemSpread

set_option Elab.async false

public section

sym_walk wPop := run code (jumpTable code) cuts 34 popS
sym_walk wGrp := run code (jumpTable code) cuts 49 grpS
sym_walk wBit := run code (jumpTable code) cuts 56 bitS
sym_walk wCmp := run code (jumpTable code) cuts 64 cmpS

end

@[expose] public section

/-! ## The probe's leaves -/

/-- The registers the probe's walks keep, but RCX, RDI, R8 to R11. -/
def probeKept : List Reg64 := [.rax, .rbx, .rdx, .rsi, .rbp, .r13, .r14]

/-- A body walk's leaf: RSP at frame offset `8`, R12 the `Mem`, R15 `v`, XMM0 its atom. -/
def baseOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 8) && S.reg .r12 == some (.ptr 1 0) &&
    S.reg .r15 == some (.ptr 2 0) && S.vreg .mm0 == some (xL .mm0)

theorem wPop_eq : run code (jumpTable code) cuts 34 popS = some [⟨[], wPop.S0, .at 49⟩] := by
  rw [wPop]

theorem wPop_S0 : wPop.S0.reg .rbx = some (.load 1 696 8) ∧ wPop.S0.reg .rcx = some hashS ∧
    wPop.S0.reg .rdx = some keyS ∧ wPop.S0.reg .rsi = some (.load 1 704 8) ∧
    wPop.S0.reg .rdi = some (.lit 0) ∧ wPop.S0.reg .rbp = some (.bin .sub .W64 (.reg .rbp) (.lit 1)) ∧
    wPop.S0.vreg .mm0 = some h2L ∧ wPop.S0.reg .rsp = some (.ptr 0 8) ∧
    keepsAll wPop.S0 [.rax, .r13, .r14] = true ∧ wPop.S0.reg .r12 = some (.ptr 1 0) ∧
    wPop.S0.reg .r15 = some (.ptr 2 0) ∧
    wPop.S0.mem = [⟨0, 16, 8, .reg .rax⟩, ⟨0, 48, 8, .bin .sub .W64 (.reg .rbp) (.lit 1)⟩] := by
  decide +kernel

theorem wGrp_eq : run code (jumpTable code) cuts 49 grpS = some
    [⟨[((zeroOf emptyMask).not, true), (zX, true)], wGrp.S0, .at 113⟩,
     ⟨[((zeroOf emptyMask).not, false), (zX, true)], wGrp.S1, .at 49⟩,
     ⟨[(zX, false)], wGrp.S2, .at 56⟩] := by
  rw [wGrp]
  decide +kernel

theorem wGrp_S0 : baseOk wGrp.S0 = true ∧ wGrp.S0.mem = [] ∧ keepsAll wGrp.S0 probeKept = true ∧
    wGrp.S0.reg .r10 = some (.lit 18446744073709551615) := by
  decide +kernel

theorem wGrp_S1 : baseOk wGrp.S1 = true ∧ wGrp.S1.mem = [] ∧ keepsAll wGrp.S1 probeKept = true ∧
    wGrp.S1.reg .rcx = some (.bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .rdi)
      (.bin .and .W64 (.reg .rcx) (.reg .rsi)))) ∧
    wGrp.S1.reg .rdi = some (.bin .add .W64 (.lit 16) (.reg .rdi)) := by
  decide +kernel

theorem wGrp_S2 : baseOk wGrp.S2 = true ∧ wGrp.S2.mem = [] ∧
    keepsAll wGrp.S2 (.rdi :: probeKept) = true ∧
    wGrp.S2.reg .rcx = some (.bin .and .W64 (.reg .rcx) (.reg .rsi)) ∧
    wGrp.S2.reg .r10 = some grpMask ∧ wGrp.S2.vreg .mm1 = some (grpL 3) := by
  decide +kernel

theorem wBit_eq : run code (jumpTable code) cuts 56 bitS = some [⟨[], wBit.S0, .at 64⟩] := by
  rw [wBit]

theorem wBit_S0 : baseOk wBit.S0 = true ∧ wBit.S0.mem = [] ∧
    keepsAll wBit.S0 (.rcx :: .rdi :: .r10 :: probeKept) = true ∧
    wBit.S0.reg .r8 = some bucketIdx ∧ wBit.S0.reg .r9 = some bucketEnd ∧
    wBit.S0.vreg .mm1 = some (xL .mm1) := by
  decide +kernel

theorem wCmp_eq : run code (jumpTable code) cuts 64 cmpS = some
    [⟨[(zK, true)], wCmp.S0, .at 83⟩,
     ⟨[(zB, true), (zK, false)], wCmp.S1, .at 56⟩,
     ⟨[((zeroOf emptyMask1).not, true), (zB, false), (zK, false)], wCmp.S2, .at 113⟩,
     ⟨[((zeroOf emptyMask1).not, false), (zB, false), (zK, false)], wCmp.S3, .at 49⟩] := by
  rw [wCmp]
  decide +kernel

theorem wCmp_S0 : baseOk wCmp.S0 = true ∧ wCmp.S0.mem = [] ∧
    keepsAll wCmp.S0 (.rcx :: .rdi :: .r8 :: .r10 :: probeKept) = true ∧
    wCmp.S0.reg .r9 = some (.ptr 3 32) := by
  decide +kernel

theorem wCmp_S1 : baseOk wCmp.S1 = true ∧ wCmp.S1.mem = [] ∧
    keepsAll wCmp.S1 (.rcx :: .rdi :: probeKept) = true ∧ wCmp.S1.reg .r10 = some clrLow ∧
    wCmp.S1.vreg .mm1 = some (xL .mm1) := by
  decide +kernel

theorem wCmp_S2 : baseOk wCmp.S2 = true ∧ wCmp.S2.mem = [] ∧ keepsAll wCmp.S2 probeKept = true ∧
    wCmp.S2.reg .r10 = some (.lit 18446744073709551615) := by
  decide +kernel

theorem wCmp_S3 : baseOk wCmp.S3 = true ∧ wCmp.S3.mem = [] ∧ keepsAll wCmp.S3 probeKept = true ∧
    wCmp.S3.reg .rcx = some (.bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .rdi) (.reg .rcx))) ∧
    wCmp.S3.reg .rdi = some (.bin .add .W64 (.lit 16) (.reg .rdi)) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
