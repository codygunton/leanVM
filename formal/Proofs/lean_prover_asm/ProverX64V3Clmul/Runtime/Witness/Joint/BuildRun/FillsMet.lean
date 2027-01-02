import ProverX64V3Clmul.Runtime.Witness.Joint.BuildRun.Ready
import ProverAsm.Layout.X64.Build.S4.FillsTarget
import ProverAsm.Contract.Prove.WarmBuild
import ProverAsm.Heavy

/-!
# P.09: the tables' fills, at the state of the build's premises

**`fills_run_met`**: all premises of `Deployment.P09.Target.fills_run_of` hold on the model host `host2`, at the build's start with a pool of two threads (`stops_premises_run`): the placed
code, the tables' methods (`FillsCode`), the library's contracts, the drain's and the stacks. The statement applied there gives `FillsRun` for each set of stops.

**What it does not show**: that a run of the prover comes to this state.
-/

namespace ProverX64V3Clmul.Runtime.Witness.BuildRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Runtime.LibcWitness hiding pl off
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.S4
open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost
open ProverAsm.Witness.Place ProverAsm.Witness.Place.All

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **The row's premises hold together**, with the statement applied. -/
theorem fills_run_met : ∃ (rt : Runtime) (S cd T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches),
    ∀ Stp : MachineState → Prop, FillsRun Stp rt S cd T pool wp cell tb sc := by
  obtain ⟨rt, S, Sr, Sd, S2, Sm, Si, σ, tb, off', a, pool, wp, m, cd, kt, kj, ka, kr, kf, kb, kl, kn, kR, kL, kc, km, T, sc, w, hold, -, W, -, -, L, B, -, F, -⟩ :=
    stops_premises_run (default, default)
  refine ⟨rt, S, cd, T, pool, wp, tb + addrOf workerIdDtpoffLabel, tb, sc, fun Stp ↦ ?_⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := fill_claims L.fillB L.fillS
  have e : drainFrame = 128 := rfl
  have l := L.pad
  have fl := L.fillL
  have fd := L.fillD
  exact Deployment.P09.Target.fills_run_of_holds B.main F Stp (Sr := Sr) (Sc := Sr) (Sd := Sd) (Sf := S - 8) (by omega) (by omega) (by omega) (by omega)
    b1 b2 b3 b4 b5 b6 b7 L.free L.calloc L.memcpy L.tls L.plt L.mem (by rw [W.offEq]; exact L.drain)

#guard_axioms fills_run_met

end ProverX64V3Clmul.Runtime.Witness.BuildRun
