module

public import ProverAsm.Bus.X64.Balance.Decompose.OSide
public import ProverAsm.Bus.X64.Balance.Decompose.KJobsNext
public import ProverAsm.Bus.X64.Balance.Decompose.KClaimSlot

/-!
# `decompose_prove`'s jobs loop: a job but its value

`job_tail`: from the cut after a job's value is sent (`cJs s`), the point's copy, the claim pushed, and on to the next job (`cJb s`) or to the side's end (`cEnd s`); or the exit of the refused allocation of the
copy, or a stop of the claims' `grow_one`. `job_head`: from a job to the call of `mle_eval_par` (`cJc s`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverX64V3Clmul.Bus.LeafProveBalance (code jumpTargets)
open ProverAsm.Statement.RawVec (GrowOnePreFor GrowOnePostFor)
open ProverAsm.Contract.Bus.BalanceCallees (columnClaimGrowOneLabel)

@[expose] public section

/-- **`grow_one` of the claims for the calls of a run from `s0`**, its stops `Stp`. -/
def ClaimGrowTo [Host] (s0 : MachineState) (Stp : MachineState → Prop) (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ σ h', CallTo s0 Stp (Kraken.label! columnClaimGrowOneLabel) (fun m => GrowOnePreFor 56 rt Sr σ h' m ∧ ProverX64V3Clmul.Runtime.GrowFits 56 h') (GrowOnePostFor 56 8 rt Sr σ h')

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {o : Origin} {m0 : MachineData} {s0 : MachineState} {Stp : MachineState → Prop}

/-- **A job after its value**, job `j`. -/
theorem job_tail (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hral : RustAllocSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hfree : FreeSpec rt Sr) (hgo : ClaimGrowTo s0 Stp rt Sr) {s j : Nat} (hs : s < 3)
    {st : MachineState} (hr : Reaches s0 st) (hA : AtC k S σ0 a m0 (cJs s) (PJs rt S σ0 m0 a o s j) st) :
    Eventually (step1 Host.exe) (fun st => AtC k S σ0 a m0 (cJb s) (PJb rt S σ0 m0 a o s (j + 1)) st ∨ AtC k S σ0 a m0 (cEnd s) (PDec rt S σ0 m0 a o (s + 1)) st ∨ AllocRef k 5291 s0 st ∨ Stp st) st := by
  have hS : fsz ≤ S := by omega
  obtain ⟨g, hA⟩ := hA
  have hw : ∀ {st2 : MachineState}, AtC k S σ0 a m0 (cJw s) (PJw rt S σ0 m0 a o s j) st2 → Eventually (step1 Host.exe)
      (fun st => AtC k S σ0 a m0 (cJb s) (PJb rt S σ0 m0 a o s (j + 1)) st ∨ AtC k S σ0 a m0 (cEnd s) (PDec rt S σ0 m0 a o (s + 1)) st ∨ AllocRef k 5291 s0 st ∨ Stp st) st2 := fun ⟨_, hB⟩ =>
    (cJw_walk hp h hSr hfree hs hB).mono fun _ h => h.imp_right .inl
  have hz : ∀ {st2 : MachineState}, Reaches s0 st2 → AtC k S σ0 a m0 (cJz s) (PJp rt S σ0 m0 a o s j) st2 → Eventually (step1 Host.exe)
      (fun st => AtC k S σ0 a m0 (cJb s) (PJb rt S σ0 m0 a o s (j + 1)) st ∨ AtC k S σ0 a m0 (cEnd s) (PDec rt S σ0 m0 a o (s + 1)) st ∨ AllocRef k 5291 s0 st ∨ Stp st) st2 := fun hr2 ⟨_, hB⟩ => by
    refine Eventually.bind (cJz_walk hp h hSr hgo hs hr2 hB) fun st3 hx => ?_
    rcases hx with hx | ⟨_, hC⟩ | hx
    · exact hw hx
    · exact Eventually.bind (cJg_walk hp h hS hs hC) fun _ hx => hw hx
    · exact .done _ (.inr (.inr (.inr hx)))
  refine Eventually.bind (eventually_reaches (cJs_walk hp h hSr hral hs hA)) fun st2 ⟨hx, hr2⟩ => ?_
  rcases hx with hx | ⟨g2, hB, e, ans⟩
  · exact hz (hr.trans hr2) hx
  refine Eventually.bind (eventually_reaches (cJa_walk hp h hSr hcpy hs hB)) fun st3 ⟨hx, hr3⟩ => ?_
  rcases hx with ⟨_, hC⟩ | ⟨h1, h2, h3⟩
  · exact Eventually.bind (eventually_reaches (cJp_walk hp h hS hs hC)) fun _ ⟨hx, hr4⟩ => hz (((hr.trans hr2).trans hr3).trans hr4) hx
  · rw [h3] at e
    rw [← e] at ans
    exact .done _ (.inr (.inr (.inl ⟨h1, st2, ans.pre hr, hB.pc, h2⟩)))

/-- **A job's column**, job `j`. -/
theorem job_head (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s j : Nat} (hs : s < 3) {st : MachineState} (hA : AtC k S σ0 a m0 (cJb s) (PJb rt S σ0 m0 a o s j) st) :
    Eventually (step1 Host.exe) (AtC k S σ0 a m0 (cJc s) (PJc rt S σ0 m0 a o s j)) st :=
  let ⟨_, hA⟩ := hA
  cJb_walk hp h hS hs hA

end

end

#guard_axioms job_tail

end ProverAsm.Bus.X64.Balance.Decompose
