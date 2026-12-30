module

public import ProverAsm.Contract.Prove.ColdEnv
public import ProverAsm.Contract.Prove.LayoutPlaced
import ProverAsm.Heavy

/-!
# The contracts of the stages, from the runtime's

`layout_of`'s call takes `LayoutLib`, the build takes `ColdLibs`. Both follow from `RuntimeContracts`, the premise of
the commitment and of the end statements, at the runtime's own budget. `ColdLibs` also needs `DfKept`.

- `LayoutLib.of_contracts`;
- `loneLib_of_contracts`: the library's functions for a claim that runs alone;
- `ColdLibs.of_contracts`: with it one stack `S` and the workers' `Sw` replace the seven stacks of the build's callees.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64

public section

variable [Host] {rt : Runtime} {S S0 Sw off : Nat} {tb cell : BitVec 64}

/-- **The library functions that `layout_of` needs**, at each stack `Sr` above the contracts' `S0`. -/
theorem LayoutLib.of_contracts {Sr : Nat} (h : Contracts rt S0 tb cell off) (hle : S0 ≤ Sr) : LayoutLib rt Sr :=
  let ⟨h1, h2, h3, _, h5, h6, h7, _, h9, _⟩ := contracts_up h hle
  ⟨h5, h6, h7, h9, h3, h1, h2⟩

/-- **The library's functions for a claim that runs alone**, at the runtime's own budget. -/
theorem loneLib_of_contracts (h : Contracts rt rt.budget tb cell off) (hdk : BcmpSpecDf rt.budget) : LoneLib rt tb :=
  have hm := MemSpecs.of_contracts h hdk
  let ⟨_, _, _, _, h5, h6, h7, h8, h9, _, h11, h12, _, h14, _⟩ := contracts_up h (Nat.le_refl _)
  ⟨hm, h12, h11, h14, h8, h5, h6, h9, h7⟩

/-- **The contracts and the stacks of the build**, from the runtime's contracts at its budget `rt.budget`: the
dispatcher has `rt.budget + 124488` bytes below the frame, a worker `rt.budget + 51888`. -/
theorem ColdLibs.of_contracts (h : RuntimeContracts rt rt.budget Sw tb cell off) (hdk : DfKept)
    (hS : rt.budget + 124488 ≤ S) (hSw : rt.budget + 51888 ≤ Sw) :
    ColdLibs rt S rt.budget (rt.budget + 51888) (max rt.budget 39656) rt.budget (rt.budget + 8) tb off := by
  have hm := MemSpecs.of_contracts h.1 (.of_kept hdk h.1.2.2.2.2.2.1)
  have hl := loneLib_of_contracts h.1 (.of_kept hdk h.1.2.2.2.2.2.1)
  have hd := h.2.1 (rt.budget + 51888) (by omega) hSw
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := h.1.2.1
  subst hcell
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hp⟩ := contracts_up h.1 (Nat.le_add_right rt.budget 8)
  have e1 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  have e2 : drainFrame = 128 := rfl
  exact {
    malloc := hl.malloc
    calloc := hl.calloc
    realloc := hl.realloc
    aligned := hl.memalign
    free := hl.free
    memset := hm.fill
    memcpy := hm.copy
    memcpyM := hm.copy
    mem := hm
    tls := hl.tls
    plt := hl.plt
    drain := hd
    lone := hl
    df := hdk
    pool := hp
    si8 := by omega
    si := by omega
    pad := by omega
    copyM := by omega
    budget := by omega
    claim := by omega
    linear := by omega
    fillB := by omega
    fillS := by omega
    fillD := by omega
    fillL := by omega
    fillI := by omega }

/-- `ColdLibs.of_contracts` with `LibDf` in the place of `DfKept`. -/
theorem ColdLibsDf.of_contracts (h : RuntimeContracts rt rt.budget Sw tb cell off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off)
    (hS : rt.budget + 124488 ≤ S) (hSw : rt.budget + 51888 ≤ Sw) :
    ColdLibsDf rt S rt.budget (rt.budget + 51888) (max rt.budget 39656) rt.budget (rt.budget + 8) tb off := by
  have hm := MemSpecs.of_contracts h.1 hdk.bcmp
  have hl := loneLib_of_contracts h.1 hdk.bcmp
  have hd := h.2.1 (rt.budget + 51888) (by omega) hSw
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := h.1.2.1
  subst hcell
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hp⟩ := contracts_up h.1 (Nat.le_add_right rt.budget 8)
  have e1 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  have e2 : drainFrame = 128 := rfl
  exact {
    malloc := hl.malloc
    calloc := hl.calloc
    realloc := hl.realloc
    aligned := hl.memalign
    free := hl.free
    memset := hm.fill
    memcpy := hm.copy
    memcpyM := hm.copy
    mem := hm
    tls := hl.tls
    plt := hl.plt
    drain := hd
    lone := hl
    df := (hdk.up (Nat.le_add_right _ _)).pool
    pool := hp
    si8 := by omega
    si := by omega
    pad := by omega
    copyM := by omega
    budget := by omega
    claim := by omega
    linear := by omega
    fillB := by omega
    fillS := by omega
    fillD := by omega
    fillL := by omega
    fillI := by omega }

end

#guard_axioms LayoutLib.of_contracts
#guard_axioms loneLib_of_contracts
#guard_axioms ColdLibs.of_contracts
#guard_axioms ColdLibsDf.of_contracts

end ProverAsm.Contract.Prove.EntryImage
