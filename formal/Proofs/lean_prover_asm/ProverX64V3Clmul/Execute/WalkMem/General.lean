module

public import ProverX64V3Clmul.Execute.WalkMem.OfContractsAll
public import ProverX64V3Clmul.Execute.WalkMem.PlacedOf
public import ProverX64V3Clmul.Execute.WalkMem.ContractIn
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s contract in the program

- `walkMem_placed`: the contract (`WalkMemSpecIn`) from the placed code of the whole program;
- `WalkMemSpecIn.never`: a walk without a stop returns, or ends at an allocation failure.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 Kraken.X64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)

public section

variable [Host]

/-- **`walk::<Mem>` meets its contract**, its code and its callees' placed. -/
theorem walkMem_placed {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {S0 Sw off S : Nat} {tls cell : BitVec 64} {K : MemWalkKit}
    (hc : RuntimeContracts rt S0 Sw tls cell off) (hal : (addrOf ".LCPI195_0").toNat % 32 = 0) (hsub : walkMemCode ⊆ fns.map Prod.snd)
    (hp : ∀ f ∈ fns, ∃ k, Placed f.2 k) (hdk : DfKept) (hS : S0 + 3344 ≤ S) : WalkMemSpecIn K rt S :=
  walkMem_of_contracts (WalkMemPlaced.of_codes hsub hp) (placeValue_of_codes hsub hp) hal hc hdk hS

variable {rt : Runtime} {S : Nat} {K : MemWalkKit} {σ : RtState} {plan : ProverAsm.Model.Execute.Plan} {prog : LeanVM.Semantics.LeanIsaProgram}
  {x : WalkState ProverAsm.Model.Hints.GPow} {es : List ProverAsm.Model.Trace.Emit} {bl : List Region}
  {tb : Option Hints.GPowHdr}

/-- **A walk without a stop** returns, or ends at an allocation failure. -/
theorem WalkMemSpecIn.never (W : WalkMemSpecIn K rt S) (hx : ProverAsm.Model.Segments.SizesBy x) {entry : MachineData}
    (hpre : WalkMemPre K rt S σ plan prog x es .never bl tb entry) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf entry ∧ rspOf st.data = rspOf entry + 8#64 ∧
      WalkMemPost K rt S σ plan prog x es .never bl entry st.data) ∨ ProverAsm.Statement.AtAllocFailure st)
      ⟨entry, Kraken.label! ExecuteMem.entryLabel⟩ :=
  (W σ plan prog x es .never bl tb ⟨nofun, hx⟩ entry hpre).mono fun _ h ↦ h.imp_right (·.atAlloc)

end

#guard_axioms walkMem_placed
#guard_axioms WalkMemSpecIn.never

end ProverX64V3Clmul.Execute.WalkMem
