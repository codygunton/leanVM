module

public import ProverAsm.Bus.X64.LayoutTables.ContractStops
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormGrowOne
public import ProverAsm.Runtime.X64.GrowOne
public meta import ProverAsm.Runtime.X64.GrowOne
import all ProverAsm.Runtime.X64.GrowOne
import ProverX64V3Clmul.Runtime.GrowOneAbort
import ProverAsm.Heavy

/-!
# `RawVec<Vec<Form>>::grow_one` of the verifier

`forms_spec`: the verifier's copy of `grow_one` for elements of 24 bytes meets `FormsGrowTo Stp`, the contract that
`Flushes::pair` takes. Its error leaf has the alignment `8` in RDI, for a capacity whose growth is a valid layout.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Pair

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64 ProverAsm.Runtime.X64.GrowOne ProverAsm.Runtime.X64.FinishGrow
open ProverX64V3Clmul.Verifier

set_option Elab.async false

@[expose] public section

sym_walk formsWE := run LayoutFormGrowOne.code (jumpTable LayoutFormGrowOne.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk formsWP := run LayoutFormGrowOne.code (jumpTable LayoutFormGrowOne.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

end

public section

/-- **`forms_spec` for each set `Stp` of stops that has the failed allocations.** -/
theorem forms_to [Host] {Stp : MachineState → Prop} [TakesAlloc Stp] {k kf : Nat}
    (hp : NativeRustcX64.Placed LayoutFormGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf) {rt : Runtime} {S Sr : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) : FormsGrowTo Stp rt S := by
  intro σ0 h hfit m0 hpre
  have hP := formsWP.trans (rfl : _ = some (postLeaves 16))
  have hfg : FgSpec verifierFgSym rt (Sr + 80) 24 := fg_spec_verifier hpf hmal hre (Nat.le_refl _)
  rw [show Kraken.label! formsGrowOneLabel = Host.addrOf k from hp.label (j := 0) rfl]
  have hbr : ∀ σ m, FgCore rt (Sr + 80) 24 σ h m → reg m .r8 = BitVec.ofNat 64 8 →
      (∀ b, some 24 = some b → reg m .r9 = BitVec.ofNat 64 b) →
      FgPre rt (Sr + 80) 24 σ m ∧ (reg m .r8).toNat = 8 := fun σ m hc h8 h9 =>
    have hr8 : (reg m .r8).toNat = 8 := by rw [h8]; rfl
    ⟨⟨hc.1, hc.2.1, ⟨by omega, by omega⟩, by rw [h9 24 rfl]; rfl, hc.2.2.2⟩, hr8⟩
  refine Eventually.bind (GrowOne.entry_step (al := 8)
    (Pre := fun σ m => FgPre rt (Sr + 80) 24 σ m ∧ (reg m .r8).toNat = 8) hp
    (formsWE.trans (rfl : _ = some [callLeaf verifierFgSym 8 (some 24) 16]))
    (fun σ m ⟨hm, hr⟩ => (hfg σ m hm).mono fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, hr ▸ h3⟩) (by decide) hbr
    (S := S) (by omega) (by decide) hpre) fun st ⟨g, hA⟩ => ?_
  refine At2.walk hp hA (cuts := []) (jt := jumpTable LayoutFormGrowOne.code) hP ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' h' => ?_, trivial⟩
  · refine .done _ (.inr ?_)
    rcases hfit with hw | hfit
    · exact hw _ (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)
    · have h := ProverX64V3Clmul.Runtime.post_rdi hA hm hc.1 hfit
      exact TakesAlloc.of_alloc _ ⟨.inr ⟨hpc.1, h.1⟩, h.2⟩
  · exact .done _ (.inl (post_ret hpre (by omega) (by decide) (by decide) hA h'))

/-- **`RawVec<Vec<Form>>::grow_one` of the verifier meets its contract.** Open: the placement of its code and of the
verifier's `finish_grow`, the contracts of `malloc` and `realloc`, and the stack. -/
theorem forms_spec [Host] {k kf : Nat} (hp : NativeRustcX64.Placed LayoutFormGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf) {rt : Runtime} {S Sr : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) :
    ProverAsm.Statement.RawVec.GrowOneSpecFor formsGrowOneLabel 24 8 rt S :=
  FormsGrowTo.iff.mp (forms_to hp hpf hmal hre hS)

end

#guard_axioms forms_spec

end ProverAsm.Bus.X64.LayoutTables.Pair
