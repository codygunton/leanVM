module

public import ProverX64V3Clmul.Shim.PoolEntry.EntryFrozen
public import ProverAsm.Contract.Prove.LinkPairwise
import ProverAsm.Heavy

/-!
# The build's entry, the pool's first setup and the new placement, with the linked objects of a group pairwise apart (x86-64)

`P05BuildEntryFrozen`, `P05BuildColdSetupFrozen` and `P05FreshPlacementFrozen` over `ImageLinkPairwise`, which asks more of the linked file than `ImageLink`. So each follows from the one over `ImageLink`
(`GroupApart.of_pairwise`), with no further premise. With `PoolPlacesFrozen` and `LinkOkPairwise` no definition below these three statements differs from the one that they were first written
with.
-/

namespace Wave0.Runtime

open NativeRustcX64
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- **`P05BuildEntryFrozen` over `ImageLinkPairwise`.** -/
def P05BuildEntryPairwise [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ k σ (M : BitVec 64 → Prop) hold rs (st : MachineState),
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    st.pc = Host.addrOf (k + 118) →
    let m := st.data
    let cell := tb + addrOf workerIdDtpoffLabel
    let low := rspOf m - BitVec.ofNat 64 S
    let guarded := (low, S + 2888) :: rs
    ImageLinkPairwise proveImage tb → LeftReadyFrozen proveImage rt σ tb cell off M m →
    (∃ T < 2 ^ 64, TopologyAt T m.dmem) →
    RtPre rt S σ m → StackOffLive σ low (S + 8) →
    (∀ b ∈ ProverAsm.Statement.Build.X64.gPowBlocks m.dmem, b ∈ hold) →
    (∀ q, InRegions guarded q → ¬ StartStatic q ∧ (M q → Still tb m.dmem q)) →
    (∀ T p wp sc, sc.tbs 0 = tb → sc.off = off → PoolReady σ T p wp cell sc m.dmem →
      PoolPlacement σ T p wp cell sc m.dmem) →
    BuildDispatchAtFrozen rt S σ tb off hold rs m

/-- **`P05BuildColdSetupFrozen` over `ImageLinkPairwise`.** -/
def P05BuildColdSetupPairwise [Host] (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced RuntimeBodies → PoolInitSpec rt Si tb off → ImageLinkPairwise proveImage tb →
  ∀ σ line T m,
    2 ≤ T → T < 2 ^ 64 → ColdAt proveImage rt σ tb off line m →
    SetupStack proveImage Si σ tb line m → TopologyAt T m.dmem →
    Eventually (step1 Host.exe) (fun last =>
      (last.pc = retOf m ∧ rspOf last.data = rspOf m + 8#64 ∧
        ∃ σ' p wp, SetUpFrozen proveImage rt Si σ σ' tb off line T p wp m last.data) ∨
      (ProverX64V3Clmul.DispKit.SetupStop rt last ∧
        ProverX64V3Clmul.DispKit.RunTo Host.exe ⟨m, Kraken.label! poolInitLabel⟩ last))
      ⟨m, Kraken.label! poolInitLabel⟩

/-- **`P05FreshPlacementFrozen` over `ImageLinkPairwise`.** -/
def P05FreshPlacementPairwise [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ (e : Entry) σ σ' line T p wp (m m' : MachineData),
    ImageLinkPairwise e.image tb → ColdAt e.image rt σ tb off line m →
    SetUpFrozen e.image rt S σ σ' tb off line T p wp m m' →
    (∀ b ∈ ProverAsm.Statement.Build.X64.gPowBlocks m'.dmem, b ∈ σ.live) →
    (∀ q, InRange (lineBlock line).1 (lineBlock line).2 q →
      ¬ InRegions (ProverAsm.Statement.Build.X64.gPowBlocks m'.dmem) q) →
    PoolPlacement σ' T p wp (tb + addrOf workerIdDtpoffLabel)
      (setUpScratches σ' off line) m'.dmem

end

public section

variable [Host] {rt : Runtime} {S Si : Nat} {tb : BitVec 64} {off : Nat}

theorem p05_buildEntry_pairwise : P05BuildEntryPairwise rt S tb off :=
  fun k σ M hold rs st hk hpc hl ↦ p05_buildEntry_frozen k σ M hold rs st hk hpc hl.imageLink

theorem p05_buildColdSetup_pairwise : P05BuildColdSetupPairwise rt Si tb off :=
  fun hb hs hl ↦ p05_buildColdSetup_frozen hb hs hl.imageLink

theorem p05_freshPlacement_pairwise : P05FreshPlacementPairwise rt S tb off :=
  fun e σ σ' line T p wp m m' hl ↦ p05_freshPlacement_frozen rt S tb off e σ σ' line T p wp m m' hl.imageLink

end

end Wave0.Runtime

#guard_axioms Wave0.Runtime.p05_buildEntry_pairwise
#guard_axioms Wave0.Runtime.p05_buildColdSetup_pairwise
#guard_axioms Wave0.Runtime.p05_freshPlacement_pairwise
