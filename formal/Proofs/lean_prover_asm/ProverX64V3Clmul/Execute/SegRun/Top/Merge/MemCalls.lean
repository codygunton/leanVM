module

public import ProverX64V3Clmul.Execute.Links.OfContracts
public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Execute.WalkMem.CallHole
public import ProverX64V3Clmul.Execute.WalkMem.OfContractsMem
import ProverAsm.Heavy

/-!
# The merge's calls of `Mem::grow` and `Mem::link`, from the runtime's contracts

The merge's events (`Top/Merge/EventCuts.lean`) call `Mem::grow` on a cell not covered and
`Mem::link` on two unwritten cells, with `c.S + walkFrame` bytes of stack, and leave the hole alone:

- `memGrow_run`: `Mem::grow`'s contract there, from `malloc`'s, `calloc`'s and `realloc`'s;
- `memLink_run`: `Mem::link`'s, given the links' `reserve_rehash` (`LinksRehashKept`) at the runtimes
  that also own bytes of the hole, 64 bytes lower.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime

public section

variable [Host] {c : Ctx} {S0 : Nat}

/-- **`Mem::grow` at the merge**: `walk::<Mem>`'s frame holds its 176 bytes. -/
theorem memGrow_run {k kc kf : Nat} (hp : Placed ProverX64V3Clmul.Execute.MemGrow.code k)
    (hpc : Placed ProverX64V3Clmul.Execute.ExecuteCellGrowOne.code kc)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hmal : MallocSpec c.rt S0) (hcal : CallocSpec c.rt S0) (hre : ReallocSpec c.rt S0)
    (hS : S0 ≤ c.S) : WalkMem.MemGrowHoleSpec c.rt (c.S + WalkMem.walkFrame) :=
  WalkMem.memGrowHole_of_holed fun _ hH ↦ WalkMem.memGrow_of_contracts hp hpc hpf (hmal.holed hH)
    (hcal.holed hH) (hre.holed hH) (by show S0 + 176 ≤ c.S + 2688; omega)

/-- **`Mem::link` at the merge**: `walk::<Mem>`'s frame holds its 64 bytes and its callees' 176. -/
theorem memLink_run {k km kc kg kf : Nat} (hp : Placed ProverX64V3Clmul.Execute.MemLink.code k)
    (hpm : Placed ProverX64V3Clmul.Execute.MemGrow.code km)
    (hpc : Placed ProverX64V3Clmul.Execute.ExecuteCellGrowOne.code kc)
    (hpg : Placed ProverX64V3Clmul.Std.RawVecGrowOne7.code kg)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hmal : MallocSpec c.rt S0) (hcal : CallocSpec c.rt S0) (hre : ReallocSpec c.rt S0)
    (hS : S0 ≤ c.S) (hreh : ∀ H, (∀ p, H p → InHole p) →
      Links.LinksRehashKept (c.rt.holed H) (c.S + WalkMem.walkFrame - 64)) :
    WalkMem.MemLinkHoleSpec c.rt (c.S + WalkMem.walkFrame) :=
  WalkMem.memLinkHole_of_holed fun H hH ↦ by
    have hw : WalkMem.walkFrame = 2688 := rfl
    have h := Links.memLink_of_contracts hp hpm hpc hpg hpf (hmal.holed hH) (hcal.holed hH)
      (hre.holed hH) (hreh H hH) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h

end

#guard_axioms memGrow_run
#guard_axioms memLink_run

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
