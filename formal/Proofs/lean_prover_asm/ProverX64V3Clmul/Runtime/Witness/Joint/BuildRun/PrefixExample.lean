import ProverX64V3Clmul.Runtime.Witness.Joint.BuildRun.CutsTargets
import ProverAsm.Layout.X64.Build.StatePrefixTarget
import ProverAsm.Heavy

/-!
# The premises of C7.04 hold at the state of `build_cuts_run`

`prefix_return_premises`: the two-thread run of `build_cuts_run` has, at its state at 1552, all premises of `StatePrefixReturn` (the lanes' block held, the thread's place, the pool placed and its places), and
`StatePrefixReturn_holds` applies there.

**What it does not show**: that a run of the prover comes to this state.
-/

namespace ProverX64V3Clmul.Runtime.Witness.BuildRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Witness.WarmState (Seed)
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.S4 ProverAsm.Layout.X64.Build.Back
open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost
open Deployment.C7.Target (StatePrefixReturn BuildCalls BuildStack)

section

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **The premises of C7.04 hold at one state with two threads at 1552.** -/
theorem prefix_return_premises (s : Seed) : ∃ (rt : Runtime) (S Sw : Nat) (pool wp cell tb : BitVec 64),
    StatePrefixReturn rt S Sw pool wp cell tb ∧
    ∃ (k : Nat) (σ : RtState) (T : Nat) (sc : Scratches) (a : BuildArgs) (m : MachineData),
      2 ≤ T ∧ Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ BuildCalls rt Sw tb cell sc.off ∧ BuildStack rt S ∧ StopFacts a ∧ a.LanesHeld ∧ sc.tbs 0 = tb ∧
      PoolPlaced σ T pool wp cell sc m.dmem ∧ (2 ≤ T → PoolPlaces σ T pool wp cell sc m.dmem) ∧ BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m ∧
      ∃ g st, ProverAsm.Layout.X64.Build.T.AtT k m D2.c1552 (PSk none rt S σ T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m) g st ∧
        Eventually (step1 Host.exe) (fun st' => ProverAsm.Runtime.FailStop st' ∨ (∃ g' s', JoinedAt none rt S σ T pool wp cell sc a k tb m g' s' st')) st := by
  obtain ⟨rt, S, Sf, Sw, Sd, pool, wp, cell, tb, k, σ, T, sc, a, m, ⟨hT, hk, hc, hs, hf, hτ, hP, htb, hB⟩, ⟨hLH, hPl⟩, -, -, -, ⟨g, st, hA⟩, -⟩ := build_cuts_run s
  refine ⟨rt, S, Sw, pool, wp, cell, tb, Deployment.C7.Target.StatePrefixReturn_holds rt S Sw pool wp cell tb, k, σ, T, sc, a, m, hT, hk, hc, hs, hf, hLH, htb, hP, hPl, hB, g, st, hA, ?_⟩
  exact (Deployment.C7.Target.StatePrefixReturn_holds rt S Sw pool wp cell tb k hk σ T sc a m hc hs hf hLH htb hP hPl hB g st hA).mono fun _ h ↦ h.imp id fun h ↦ h.1

#guard_axioms prefix_return_premises

end

end ProverX64V3Clmul.Runtime.Witness.BuildRun
