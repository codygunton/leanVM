module

public import ProverAsm.Runtime.X64.GrowOneU32
public import ProverX64V3Clmul.Hints.Insert.GrowEnd
public import ProverX64V3Clmul.Execute.Links.MemLink
public import ProverX64V3Clmul.Runtime.GrowOneAborts
import ProverAsm.Heavy

/-!
# `Segment::link` and `Mem::link` (x86-64), from the runtime's contracts

`LinkSpec` and `MemLinkSpec` at any runtime `rt`, from `malloc`'s, `calloc`'s and `realloc`'s
contracts at `rt`, the placed code and the links' `reserve_rehash` (`LinksRehashKept`);
`Segment::link` also calls `Segment::over` (`OverSpec`). The walks apply them at `rt.holed H`
(`ProverAsm/Runtime/Holed.lean`).
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64

public section

variable [Host] {rt : Runtime} {S0 S : Nat}

/-- **`Segment::link`**, from the runtime's contracts: 64 bytes of stack above its callees' `S`. -/
theorem segmentLink_of_contracts {k kg kf : Nat} (hp : Placed SegmentLink.code k)
    (hpg : Placed ProverX64V3Clmul.Std.RawVecGrowOne7.code kg)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hO : SegWalk.OverSpec rt S)
    (hreh : LinksRehashKept rt S) (hS : S0 + 128 ≤ S) : SegWalk.LinkSpec rt (S + 64) :=
  segment_link_spec hp hO hreh
    (GrowOneU32.u32_spec hpg (FinishGrow.fg_spec hpf hmal hre (Nat.le_refl _)) (by omega))

/-- **`Mem::link`**, from the runtime's contracts: 64 bytes of stack above its callees' `S`. -/
theorem memLink_of_contracts {k km kc kg kf : Nat} (hp : Placed MemLink.code k)
    (hpm : Placed ProverX64V3Clmul.Execute.MemGrow.code km)
    (hpc : Placed ProverX64V3Clmul.Execute.ExecuteCellGrowOne.code kc)
    (hpg : Placed ProverX64V3Clmul.Std.RawVecGrowOne7.code kg)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hmal : MallocSpec rt S0) (hcal : CallocSpec rt S0) (hre : ReallocSpec rt S0)
    (hreh : LinksRehashKept rt S) (hS : S0 + 176 ≤ S) : WalkMem.MemLinkSpec rt (S + 64) := by
  obtain ⟨T, rfl⟩ : ∃ T, S = T + Grow.growFrame :=
    ⟨S - Grow.growFrame, by unfold Grow.growFrame; omega⟩
  have hT : S0 + 128 ≤ T := by unfold Grow.growFrame at hS; omega
  exact mem_link_spec hp (ProverX64V3Clmul.Execute.GrowOne.grow_spec_alloc hpm hpc hpf
    (hcal.up (by omega)) hmal hre hT) hreh
    (ProverX64V3Clmul.Runtime.u32_abort hpg (FinishGrow.fg_spec hpf hmal hre (Nat.le_refl _)) (by omega))

end

#guard_axioms segmentLink_of_contracts
#guard_axioms memLink_of_contracts

end ProverX64V3Clmul.Execute.Links
