module

public import Bridge.ProverAsm.Statement.Prove
public import ProverAsm.Runtime.Drain

/-!
# Dispatches that stop only on an allocation failure

A contract that only an allocation failure may end (`SpecOrAlloc`, decision 14(c)) and that
dispatches needs a claim and `drain` to stop only on an allocation failure (`AtAllocFailure`). The
pool's contracts (`Bridge/ProverAsm/Statement/Runtime/Pool.lean`) take the job's stops `Stp` and
stop in them (`JobSpecOr`, `JobSpecInOr`, `KeepsLiveJobOr`), `drain`'s own allocation failures among
them. `DrainStopsAlloc` is their instance at `Stp := AtAllocFailure` (`JobSpecAlloc`,
`JobSpecInAlloc`), and `drainStopsAlloc_of` derives it from `DrainSpec`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open ProverAsm.Statement (SpecOrAlloc AtAllocFailure)

@[expose] public section

/-- `SpecOrAlloc` is `SpecOrStopIn` at an allocation failure (by unfolding). -/
theorem specOrAlloc_iff [Host] {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} :
    SpecOrAlloc entry P Q ↔ SpecOrStopIn AtAllocFailure entry P Q :=
  Iff.rfl

/-- **The trampoline's contract, stopping only on an allocation failure**: `JobSpecOr` at
an allocation failure (`AtAllocFailure`). -/
def JobSpecAlloc [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (H : DataMem → List (BitVec 64 × Nat)) : Prop :=
  JobSpecOr AtAllocFailure rt S T tbs off job cell Inv J Ready eff Same H

/-- `JobSpecInOr` at an allocation failure (`AtAllocFailure`). -/
def JobSpecInAlloc [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (H : DataMem → List (BitVec 64 × Nat)) (Fresh : BitVec 64 → Prop) :
    Prop :=
  JobSpecInOr AtAllocFailure rt S T tbs off job cell Inv J Ready eff Same H Fresh

/-- `JobSpecAlloc` gives `JobSpecInAlloc` for every `Fresh`, as `JobSpec.in`. -/
theorem JobSpecAlloc.in [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {job : Job} {cell : BitVec 64} {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    {Ready : Claim → DataMem → Prop} {eff : Claim → DataMem → DataMem}
    {Same : DataMem → DataMem → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    (h : JobSpecAlloc rt S T tbs off job cell Inv J Ready eff Same H) (Fresh : BitVec 64 → Prop) :
    JobSpecInAlloc rt S T tbs off job cell Inv J Ready eff Same H Fresh :=
  fun c hc σ lines m hm ↦ h c hc σ lines m hm.1

/-- `DrainSpecRaceFree`, its job's contract and its own stopping only on an allocation failure. -/
def DrainSpecRaceFreeAlloc [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (T : Nat) (job : Job) (c w0 : Nat) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (B : DataMem → BitVec 64 → Prop) (P : BitVec 64 → Prop)
    (W R : Claim → BitVec 64 → Prop) (A : BitVec 64 → Prop) (Inv : DataMem → Prop)
    (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop) (Free : BitVec 64 → Prop)
    (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
    (H : DataMem → List (BitVec 64 × Nat)) (Fresh : BitVec 64 → Prop),
    UpToBlocks eff Same B P → JobSpecInAlloc rt S T tbs off job cell Inv J Ready eff Same H Fresh →
      HeapReads J H →
      Confined eff W R cell → InvFrame Inv W → ReadyFrame Ready W → InvSame Same Inv →
      ReadySame Same Ready → FreeFrame eff Inv Ready Free → RaceFree W R A → AtomicWords A →
      CommuteUpTo Same eff →
      SpecOrAlloc (Kraken.label! drainLabel)
        (fun m ↦ DrainPre S T job cell c w0 m ∧ Inv m.dmem ∧ AllReady T job c Ready m.dmem ∧
          HeapPre (S + drainFrame) σ T tbs off lines H m ∧
          RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
          (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
          (∀ p, scratchRet m (S + drainFrame) p → ¬ J p) ∧
          CounterSep T job.tasks cell σ lines J H W R B P Inv Ready m ∧ CounterRoom T job.tasks c ∧
          ∀ p, RtMem σ T lines m.dmem p → Fresh p)
        (DrainPost S T job c eff Same Free rt σ tbs off lines H
          (KeepsLiveJobOr AtAllocFailure rt S T tbs off job cell Inv J Ready eff Same H))

/-- `DrainSpecLinearizable`, its job's contract and its own stopping only on an allocation failure. -/
def DrainSpecLinearizableAlloc [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (T : Nat) (job : Job) (c w0 : Nat) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (B : DataMem → BitVec 64 → Prop) (P : BitVec 64 → Prop)
    (W R : Claim → BitVec 64 → Prop) (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat))
    (Loc : Type) (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
    (Pre Inv : DataMem → Prop) (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop)
    (Free : BitVec 64 → Prop) (σ : RtState) (tbs : Nat → BitVec 64)
    (lines : Nat → BitVec 64 × Nat) (H : DataMem → List (BitVec 64 × Nat)) (Fresh : BitVec 64 → Prop),
    UpToBlocks eff Same B P → JobSpecInAlloc rt S T tbs off job cell Inv J Ready eff Same H Fresh →
      HeapReads J H →
      Confined eff W R cell → InvFrame Inv W → ReadySteps Pre Inv l0 Ready steps job.tasks → InvSame Same Inv →
      ReadySame Same Ready → FreeFrame eff Inv Ready Free →
      (∀ d, AlignedWords (L d)) → AlignedWords O → Linearizable Pre Same steps l0 eff T →
      SpecOrAlloc (Kraken.label! drainLabel)
        (fun m ↦ DrainPre S T job cell c w0 m ∧ Pre m.dmem ∧ Inv m.dmem ∧
          AllReady T job c Ready m.dmem ∧ HeapPre (S + drainFrame) σ T tbs off lines H m ∧
          RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
          (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
          (∀ p, scratchRet m (S + drainFrame) p → ¬ J p) ∧
          (∀ p, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 p → ¬ J p ∧
            ¬ RtMem σ T lines m.dmem p ∧ (∀ i < 8, p ≠ cell + BitVec.ofNat 64 i) ∧
            ∀ b ∈ H m.dmem, ¬ InRange b.1 b.2 p) ∧
          CounterRoom T job.tasks c ∧
          StepsRealized rt S T tbs off job cell L O steps l0 Same Inv J Ready Free σ lines H m ∧
          ∀ p, RtMem σ T lines m.dmem p → Fresh p)
        (DrainPostAnyOrder S T job c eff Same Free rt σ tbs off lines H)

/-- **`drain` and its claims stop only on an allocation failure** (decision 14(c)): `DrainSpec`'s
race-free and linearizable jobs at `Stp := AtAllocFailure` (`drainStopsAlloc_of`). -/
def DrainStopsAlloc [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  DrainSpecRaceFreeAlloc rt S cell off ∧ DrainSpecLinearizableAlloc rt S cell off

/-- `DrainSpecRaceFree` at the job's stops `AtAllocFailure`. -/
theorem DrainSpecRaceFree.alloc [Host] {rt : Runtime} {S : Nat} {cell : BitVec 64} {off : Nat}
    (h : DrainSpecRaceFree rt S cell off) : DrainSpecRaceFreeAlloc rt S cell off :=
  h AtAllocFailure (.inr rfl)

/-- `DrainSpecLinearizable` at the job's stops `AtAllocFailure`. -/
theorem DrainSpecLinearizable.alloc [Host] {rt : Runtime} {S : Nat} {cell : BitVec 64} {off : Nat}
    (h : DrainSpecLinearizable rt S cell off) : DrainSpecLinearizableAlloc rt S cell off :=
  h AtAllocFailure (.inr rfl)

/-- **`drain`'s contract stops only on an allocation failure for jobs that do** (decision 14(c)). -/
theorem drainStopsAlloc_of [Host] {rt : Runtime} {S : Nat} {cell : BitVec 64} {off : Nat}
    (h : DrainSpec rt S cell off) : DrainStopsAlloc rt S cell off :=
  ⟨h.1.alloc, h.2.alloc⟩

end

end ProverAsm.Runtime
