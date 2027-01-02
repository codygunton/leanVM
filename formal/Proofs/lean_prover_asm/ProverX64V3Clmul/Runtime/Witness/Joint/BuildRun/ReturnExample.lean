import ProverX64V3Clmul.Runtime.Witness.Joint.BuildRun.Cuts
import ProverAsm.Layout.X64.Build.ReturnTarget
import ProverAsm.Heavy

/-!
# The premises of C7.08's `WitnessBuildReturn` hold at one state with two threads

`build_return_premises`: at one start at directive 118 of `prove_execution` with two threads, `BuildCalls`, `BuildStack`, `FillStack`, `StopFacts`, `LanesHeld` and `WarmStart` hold together, for each seed; the row
`WitnessBuildReturn` is for them. It is the start of `build_cuts_run` with its `WarmStart`.

**What it does not show**: that a run of the prover comes to this state.
-/

namespace ProverX64V3Clmul.Runtime.Witness.BuildRun

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.Place ProverAsm.Witness.Place.All
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM
open ProverAsm.Witness.WarmState (Seed)
open ProverAsm.Layout.X64.Build
open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost
open Deployment.C7.Target (BuildCalls BuildStack FillStack WitnessBuildReturn)

section

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **The premises of `WitnessBuildReturn` hold together at one state with two threads.** -/
theorem build_return_premises (s : Seed) : ∃ (rt : Runtime) (S Sf Sw : Nat) (pool wp cell tb : BitVec 64),
    WitnessBuildReturn rt S Sw Sf pool wp cell tb ∧
    ∃ (k : Nat) (σ : RtState) (T : Nat) (sc : Scratches) (a : BuildArgs) (prog : LeanIsaProgram) (κ : Nat)
      (img : MemoryImage κ) (steps : Array Step) (m : MachineData),
      Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ BuildCalls rt Sw tb cell sc.off ∧ BuildStack rt S ∧ Sf + 8 ≤ S ∧ FillStack rt Sf Sw ∧
      StopFacts a ∧ a.LanesHeld ∧ WarmStart rt S σ tb sc.off prog img steps a T pool wp sc m := by
  obtain ⟨_⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨B, Sw, hB, hc, k, hk⟩ := Cold.build_calls
  have hT := ProverAsm.Witness.ColdFill.threads2
  obtain ⟨σ, d, H⟩ := grown hostFacts2
  have F := warm_of_grown (s := s) (B := B) (S := 0x40000) H hostFacts2 hT (by decide) (Nat.le_refl _)
  have hw := hc.worker
  have e3 : (wrt B).budget = B := rfl
  rw [e3] at hw
  have e1 : ProverAsm.Contract.Layout.FillTramp.Set.O.fsz + 56 + 16 ≤ 51888 ∧ ProverAsm.Contract.Layout.FillTramp.Deref.O.fsz + 56 + 16 ≤ 51888 ∧
      ProverX64V3Clmul.Field.Inv.invStack + 8 + ProverAsm.Contract.Layout.FillTramp.Jump.O.fsz + 16 ≤ 51888 ∧ ProverAsm.Contract.Layout.FillTramp.Arith.O.fsz + 56 + 16 ≤ 51888 := by decide
  have e2 : ProverAsm.Statement.Keccak.keccakFStack = 280 := rfl
  have e4 : drainFrame = 128 := rfl
  obtain ⟨Sd, hd⟩ : ∃ n, n = B + 51888 := ⟨_, rfl⟩
  obtain ⟨Sf, hf⟩ : ∃ n, n = 72464 + Sd + 128 := ⟨_, rfl⟩
  have f3 : ProverAsm.Contract.Layout.FillTramp.Set.O.fsz + 56 + B + 16 ≤ Sd := by omega
  have f4 : ProverAsm.Contract.Layout.FillTramp.Deref.O.fsz + 56 + B + 16 ≤ Sd := by omega
  have f5 : ProverAsm.Contract.Layout.FillTramp.Jump.O.fsz + (ProverX64V3Clmul.Field.Inv.invStack + 8) + B + 16 ≤ Sd := by omega
  have f6 : ProverAsm.Contract.Layout.FillTramp.Arith.O.fsz + 56 + B + 16 ≤ Sd := by omega
  have f7 : B + 8 + 51600 ≤ Sd := by omega
  have f8 : ProverAsm.Statement.Keccak.keccakFStack + 8 + 51600 ≤ Sd := by omega
  exact ⟨wrt B, 0x40000, Sf, Sw, pE, wE, cellW, tbP, Deployment.C7.Target.WitnessBuildReturn_holds _ _ _ _ _ _ _ _, k, σ, 2, scW (startOf cellsAt), argsS, _, _, _, _, mS s d,
    hk, hc, build_stack hB, by omega, ⟨by omega, Sd, hd ▸ hw, by omega, f3, f4, f5, f6, f7, f8⟩, (let f := stop_facts (s := s) (d := d); ⟨f.span, f.memLen, f.rows, f.len, f.height, f.heightLt, f.window, f.memory, f.ops⟩ : StopFacts argsS), (by decide : lanesA ≠ 0), F⟩

end

#guard_axioms build_return_premises

end ProverX64V3Clmul.Runtime.Witness.BuildRun
