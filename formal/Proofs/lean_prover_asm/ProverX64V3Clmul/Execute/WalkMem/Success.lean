module

public import ProverX64V3Clmul.Execute.WalkMem.OfContractsAll
public import ProverX64V3Clmul.Execute.WalkMem.PlacedOf
import ProverAsm.Heavy

/-!
# `walk::<Mem>` where the model's walk succeeds

`walkMem_success`: the machine's walk from the placed code of the whole program returns with the model's state, or the process ends at a failed
allocation (`AllocAbort`). The runtime's contracts, the alignment of the pool `.LCPI195_0`, the stack, and the
bounds of the state at the entry (`WalkIn`) are its premises.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 Kraken.X64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

variable [Host]

/-- **A walk whose model succeeds** returns, or ends at a failed allocation. -/
theorem walkMem_success_of_lib {rt : Runtime} {S0 S k : Nat} {K : MemWalkKit} (hp : WalkMemPlaced) (hpv : ∃ k, Placed ProverX64V3Clmul.Execute.KeccakPlaceValue.code k)
    (hal : (addrOf ".LCPI195_0").toNat % 32 = 0) (hL : LibSpecs rt S0) (once : ∀ S', OnceCallSpec rt S') (hS : S0 + 3344 ≤ S) (hk : Placed ExecuteMem.code k)
    {σ : RtState} {plan : ProverAsm.Model.Execute.Plan} {prog : LeanVM.Semantics.LeanIsaProgram} {x : WalkState ProverAsm.Model.Hints.GPow} {es stop bl tb r}
    (hw : ProverAsm.Model.Execute.walk plan stop x.2.2 x.1 x.2.1 = .ok r) (hin : WalkIn stop x) {entry : MachineData}
    (hpre : WalkMemPre K rt S σ plan prog x es stop bl tb entry) :
    Eventually (step1 Host.exe) (fun st ↦ AllocAbort st ∨ st.pc = retOf entry ∧ rspOf st.data = rspOf entry + 8#64 ∧
      WalkMemPost K rt S σ plan prog x es stop bl entry st.data) ⟨entry, Host.addrOf k⟩ := by
  have h := walkMem_of_calls (K := K) hp hpv hal hL (once _) (Nat.le_refl _) (by omega) σ plan prog x es stop bl tb hin entry hpre
  rw [hk.label ExecuteMem.entry_at, show ExecuteMem.entryOffset = 0 from rfl, Nat.add_zero] at h
  exact h.mono fun _ h ↦ h.symm.imp_left (·.abort fun ⟨_, he⟩ ↦ nomatch hw.symm.trans he)

/-- The same from the runtime's contracts. -/
theorem walkMem_success {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {S0 Sw off S k : Nat} {tls cell : BitVec 64} {K : MemWalkKit}
    (hc : RuntimeContracts rt S0 Sw tls cell off) (hal : (addrOf ".LCPI195_0").toNat % 32 = 0) (hsub : walkMemCode ⊆ fns.map Prod.snd)
    (hp : ∀ f ∈ fns, ∃ k, Placed f.2 k) (hS : S0 + 3344 ≤ S) (hk : Placed ExecuteMem.code k)
    {σ : RtState} {plan : ProverAsm.Model.Execute.Plan} {prog : LeanVM.Semantics.LeanIsaProgram} {x : WalkState ProverAsm.Model.Hints.GPow} {es stop bl tb r}
    (hw : ProverAsm.Model.Execute.walk plan stop x.2.2 x.1 x.2.1 = .ok r) (hin : WalkIn stop x) {entry : MachineData}
    (hpre : WalkMemPre K rt S σ plan prog x es stop bl tb entry) :
    Eventually (step1 Host.exe) (fun st ↦ AllocAbort st ∨ st.pc = retOf entry ∧ rspOf st.data = rspOf entry + 8#64 ∧
      WalkMemPost K rt S σ plan prog x es stop bl entry st.data) ⟨entry, Host.addrOf k⟩ :=
  let h := Hints.HeapCalls.of_contracts hc.withBudget rfl
  walkMem_success_of_lib (rt := rt) (WalkMemPlaced.of_codes hsub hp) (placeValue_of_codes hsub hp) hal ⟨h.malloc, h.calloc, h.realloc, h.free, h.memcpy, h.memmove, h.memset⟩ hc.2.2 hS hk hw hin hpre

end

#guard_axioms walkMem_success

end ProverX64V3Clmul.Execute.WalkMem
