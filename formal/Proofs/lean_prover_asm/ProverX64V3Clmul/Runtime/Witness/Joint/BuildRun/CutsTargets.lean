import ProverX64V3Clmul.Runtime.Witness.Joint.BuildRun.Cuts
import ProverAsm.Layout.X64.Build.D2.CarveTarget
import ProverAsm.Layout.X64.Build.S4.FillCallTarget
import ProverAsm.Heavy

/-!
# The premises of the rows C7.03 and C7.05 to C7.07 hold at one state with two threads, and the rows apply there

`build_cuts_targets`: one state at directive 118 of `prove_execution`, with two threads, has together `BuildCalls`, `BuildStack`, `FillStack`, `StopFacts`, `TausFit`, the pool placed and `BuildPre`, and
the states at the rows' start cuts: `c339` (C7.03, `AllocatedWindows`), `c1038` (C7.03, `CarveAndPad`) and `cPd t` for `t < 6` (C7.05 to C7.07). It is `build_cuts_run` with its stack numbers as `FillStack`.

`build_cuts_apply`: the four targets apply at those states, each with its run from the cut.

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
open Deployment.C7.Target (BuildCalls BuildStack FillStack CarveAndPad AllocatedWindows FillCallFrom FillCallAt)

section

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **One state with two threads at 118 has the premises of C7.03 and C7.05 to C7.07 together**, and a state at each of their start cuts. -/
theorem build_cuts_targets (s : Seed) : ∃ (rt : Runtime) (S Sf Sw : Nat) (pool wp cell tb : BitVec 64) (k : Nat) (σ : RtState) (T : Nat) (sc : Scratches) (a : BuildArgs) (m : MachineData),
    (2 ≤ T ∧ Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ BuildCalls rt Sw tb cell sc.off ∧ BuildStack rt S ∧ StopFacts a ∧ TausFit a.layout ∧
      PoolPlaced σ T pool wp cell sc m.dmem ∧ sc.tbs 0 = tb ∧ BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m) ∧
    (Sf + 8 ≤ S ∧ FillStack rt Sf Sw) ∧
    (∃ g st, AtB k σ T sc a (tb + addrOf inTaskDtpoffLabel) m c339 (PF rt S σ T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m) g st) ∧
    (∃ g st, AtB k σ T sc a (tb + addrOf inTaskDtpoffLabel) m c1038 (PE rt S σ T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m) g st) ∧
    ∃ Q, ∀ t < 6, ∃ g st, ProverAsm.Layout.X64.Build.T.AtT k m (cPd t) (PS4 none Q rt S σ T pool wp cell sc a k tb m t (freed1 a) (RowS σ T sc m t (freed1 a))) g st := by
  obtain ⟨rt, S, Sf, Sw, Sd, pool, wp, cell, tb, k, σ, T, sc, a, m, h1, -, ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩, h339, h1038, -, Q, hQ⟩ := build_cuts_run s
  exact ⟨rt, S, Sf, Sw, pool, wp, cell, tb, k, σ, T, sc, a, m, h1, ⟨f0, f1, Sd, f2, f3, f4, f5, f6, f7, f8, f9⟩, h339, h1038, Q, hQ⟩

/-- **The four targets apply at those states**: the run from `c339` (`AllocatedWindows`), from `c1038` (`CarveAndPad`), and for each table the build's call of its fill (`FillCallFrom`: C7.05 to C7.07). -/
theorem build_cuts_apply (s : Seed) : ∃ (rt : Runtime) (S Sf Sw : Nat) (pool wp cell tb : BitVec 64),
    AllocatedWindows rt S Sw pool wp cell tb ∧ CarveAndPad rt S Sw pool wp cell tb ∧ (∀ t < 6, FillCallFrom rt S Sf Sw pool wp cell tb t) ∧
    ∃ (k : Nat) (σ : RtState) (T : Nat) (sc : Scratches) (a : BuildArgs) (m : MachineData),
      2 ≤ T ∧ Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ BuildCalls rt Sw tb cell sc.off ∧ BuildStack rt S ∧ StopFacts a ∧ TausFit a.layout ∧
      BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m ∧ Sf + 8 ≤ S ∧ FillStack rt Sf Sw ∧
      (∃ g st, AtB k σ T sc a (tb + addrOf inTaskDtpoffLabel) m c339 (PF rt S σ T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m) g st ∧
        Eventually (step1 Host.exe) (fun st2 => D2.EndAt none rt S σ T pool wp cell sc a k tb m st2 ∨ ProverAsm.Runtime.FailStop st2) st) ∧
      (∃ g st, AtB k σ T sc a (tb + addrOf inTaskDtpoffLabel) m c1038 (PE rt S σ T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m) g st ∧
        Eventually (step1 Host.exe) (fun st2 => D2.EndAt none rt S σ T pool wp cell sc a k tb m st2) st) ∧
      ∃ Q, ∀ t < 6, ∃ g st, ProverAsm.Layout.X64.Build.T.AtT k m (cPd t) (PS4 none Q rt S σ T pool wp cell sc a k tb m t (freed1 a) (RowS σ T sc m t (freed1 a))) g st ∧
        Eventually (step1 Host.exe) (FillCallAt Q rt S Sf σ T pool wp cell tb sc a k (k + 2113) m t g) st := by
  obtain ⟨rt, S, Sf, Sw, pool, wp, cell, tb, k, σ, T, sc, a, m, ⟨hT, hk, hc, hs, hf, hτ, hP, htb, hB⟩, ⟨hSf, hFS⟩, ⟨g1, st1, hA1⟩, ⟨g2, st2, hA2⟩, Q, hQ⟩ := build_cuts_targets s
  refine ⟨rt, S, Sf, Sw, pool, wp, cell, tb, Deployment.C7.Target.AllocatedWindows_holds rt S Sw pool wp cell tb,
    Deployment.C7.Target.CarveAndPad_holds rt S Sw pool wp cell tb, fun t ht ↦ Deployment.C7.Target.fillCallFrom_holds rt S Sf Sw pool wp cell tb t ht,
    k, σ, T, sc, a, m, hT, hk, hc, hs, hf, hτ, hB, hSf, hFS, ⟨g1, st1, hA1, Deployment.C7.Target.AllocatedWindows_holds rt S Sw pool wp cell tb k hk σ T sc a m hc hs hf hB g1 st1 hA1⟩,
    ⟨g2, st2, hA2, Deployment.C7.Target.CarveAndPad_holds rt S Sw pool wp cell tb k hk σ T sc a m hc hs hB g2 st2 hA2⟩, Q, fun t ht ↦ ?_⟩
  obtain ⟨g, st, hA⟩ := hQ t ht
  exact ⟨g, st, hA, Deployment.C7.Target.fillCallFrom_holds rt S Sf Sw pool wp cell tb t ht k hk hSf hFS σ T sc a m Q g hc hs hf hτ hP htb hB st hA⟩

end

#guard_axioms build_cuts_targets
#guard_axioms build_cuts_apply

end ProverX64V3Clmul.Runtime.Witness.BuildRun
