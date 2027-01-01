module

public import ProverX64V3Clmul.Runtime.Witness.Joint.WarmState
public import ProverX64V3Clmul.Runtime.Witness.Joint.FixedTogether
public import ProverAsm.Contract.Prove.StopsNamedTarget
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Contract.Prove.RunCode
import ProverAsm.Heavy

/-!
# All premises of `buildStops` (C7.08:stopsAfter1856, part 1) at one state

**`stops_premises`**: on the host `host2` the placed code, the library's contracts with their stacks, and every premise on the state at directive 118 hold together
(the state is `WarmState.lean`'s), for each seed of the transcript. So `buildStops` is not empty.

**`stops_apply`**: from this state the run comes to 2656 or to a named stop.

**What it does not show**: that a run of the prover comes to this state (`WarmState.lean`), nor which of the two ends the run has.
-/

namespace ProverAsm.Witness.WarmState

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Runtime.LibcWitness.Two (pE wE)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Contract.Prove.PlacedCode (runCode)
open ProverAsm.Layout.X64.Build ProverAsm.Witness.EntryProve ProverAsm.Witness.EmptyRun ProverAsm.Statement.Commit
open ProverAsm.Witness.EntryLoaded (wProg)
open ProverAsm.Witness.X64.Tramp.Run (runCalls)
open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost
open ProverAsm.Witness.Place ProverAsm.Witness.Place.All
open ProverX64V3Clmul.Runtime.Witness.Joint (library_together)

public section

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **The premises of `buildStops` hold together**, for each seed. -/
theorem stops_premises (s : Seed) : ∃ (rt : Runtime) (S Sr Sd S2 Sm Si : Nat) (σ : RtState) (tb : BitVec 64) (off' : Nat) (a : BuildArgs) (pool wp : BitVec 64) (m : MachineData)
    (cd kt kj ka kr kf kb kl kn kR kL kc km T : Nat) (sc : ProverAsm.Statement.Commit.X64.Scratches) (w : BitVec 64) (hold : List (BitVec 64 × Nat)),
    2 ≤ T ∧ WarmStart rt S σ tb off' wProg img0 #[] a T pool wp sc m ∧ a.LanesHeld ∧ a.run.span < 2 ^ 60 ∧ ColdLibsDf rt S Sr Sd S2 Sm Si tb off' ∧
      BuildCode cd kt kj kR kL kn kc km ∧ Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka ∧ S4.FillsCode ∧ Callees1856 kr kf kb kl kn ∧
      SeedIn S σ T pool wp tb sc s.1 s.2 w m ∧ (1 ≤ (reg m .r13).toNat ∧ (reg m .r13).toNat ≤ 4) ∧ hold ≠ [] ∧
      ProverAsm.Contract.Prove.EntryImage.Keeps σ T pool wp sc a hold m ∧
      ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m), b ∉ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨B, Sw, h1, h2, hl, ⟨cd, hp⟩, hdk, hoff, hrc⟩ := library_together
  have K := runCode hl more2 hp
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hc, hcs⟩ := K.build
  obtain ⟨ka, hka⟩ := K.alloc
  obtain ⟨σ, m, W, W1, W2, W3, W4, W5, W6⟩ := warm_all_two (B := B) (S := B + 124488) s hostFacts2 threads2 (by omega) (by omega)
  exact ⟨wrt B, B + 124488, _, _, _, _, _, σ, _, _, argsS, pE, wE, m, cd, kt, kj, ka, kr, kf, kb, kl, kn, kR, kL, kc, km, 2, _, piA, heldS, Nat.le_refl 2, W, W1, W2,
    ColdLibsDf.of_contracts hrc hdk (Nat.le_refl _) h2, hc, hka, K.fills, hcs, W3, W4, List.cons_ne_nil _ _, W5, W6⟩

/-- **The theorem applies**: from a state at 118 that meets `WarmStart` the run comes to 2656 or to a named stop of the build's stage. -/
theorem stops_apply : ∃ (cd ka kR : Nat) (m : MachineData), Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd ∧
    (∃ rt S σ tb off' a T pool wp sc, 2 ≤ T ∧ WarmStart rt S σ tb off' wProg img0 #[] a T pool wp sc m) ∧
    Eventually (step1 Host.exe) (fun st ↦ StageStop (buildStage (runCalls kR) cd ka) ⟨m, Host.addrOf (cd + 118)⟩ st ∨ st.pc = Host.addrOf (cd + 2656)) ⟨m, Host.addrOf (cd + 118)⟩ := by
  obtain ⟨rt, S, Sr, Sd, S2, Sm, Si, σ, tb, off', a, pool, wp, m, cd, kt, kj, ka, kr, kf, kb, kl, kn, kR, kL, kc, km, T, sc, w, hold, hT, W, W1, W2, C, hc, hka, hf, hcs, W3, W4, -, W5, W6⟩ :=
    stops_premises (default, default)
  exact ⟨cd, ka, kR, m, hc.main, ⟨rt, S, σ, tb, off', a, T, pool, wp, sc, hT, W⟩,
    (Deployment.C7.Target.buildStops_holds W W1 W2 C hc hka hf hcs W3 W4 W5 W6).mono fun _ h ↦ h.imp id (·.1)⟩

end

#guard_axioms stops_premises
#guard_axioms stops_apply

end ProverAsm.Witness.WarmState
