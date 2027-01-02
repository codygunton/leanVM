import ProverX64V3Clmul.Execute.Frozen.P06.SeedAtProve
import ProverX64V3Clmul.Runtime.Witness.Joint.BuildRun.Stops
import ProverX64V3Clmul.Runtime.Witness.Joint.OnceFrames
import ProverX64V3Clmul.Runtime.Witness.Joint.OnceFull
import ProverX64V3Clmul.Runtime.Witness.Joint.States.ColdFull
import ProverAsm.Heavy

/-!
# P.06: a state with no pool that meets the premises of `execute_once`'s clause (x86-64)

**`once_meets_cold`**: all premises of the clause of `P06SeedFixed` on `execute_once` hold at one state, in a process with no pool, where `TOPOLOGY` says two threads; the premise on the two setups too (`SetupConditions`). The outer premises of the text hold with them, so the
clause gives its conclusion there (`OnceMeets.goes`). An execution from `cpu::prove`'s call reaches this state. `FixedCalls.lean` has the same with a pool of two threads, where the premise on the setups asks nothing.

The host is `StopLib.hostS`, where the code and the library of both setups have their contracts. The program is that of one `XOR`.

**What it does not show**: a run that sets the pool up. The heap is full, so the run from this state stops at its first allocation, before any setup (`once_off`); then what `SetupConditions` asks at the setups' entries holds, as no run from the state comes to one. And it does not show a run of the prover from its C entry that comes to the start of this execution, which is built.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.PlacedCode
open ProverAsm.Model.End.Repr (shimShape callRepr_laws callRepr_name)
open ProverAsm.Runtime.Spawn (StartRefused)
open ProverAsm.Witness ProverAsm.Witness.CallerCall ProverAsm.Witness.CallerProgram ProverAsm.Witness.States ProverAsm.Witness.StopRun
open ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place.All
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.DispKit (SetupConditions Trace)
open Frozen.P06

attribute [local instance high] instLabelsOfHost
attribute [local instance] shimShape

/-- **All premises of the clause of `P06SeedFixed` on `execute_once` hold at one state with no pool**, `t j`, with the text's outer premises and two threads in `TOPOLOGY`. The execution `t` starts at `cpu::prove`'s call. -/
theorem once_meets_cold : ∃ (_ : Host) (rt : Runtime) (startStack L Sw off kl : Nat) (tls cell : BitVec 64),
    (RuntimeContracts rt L Sw tls cell off ∧ GetenvDbgProfSpec rt L ∧ SeedLinked pinnedFns ∧ ProverX64V3Clmul.DispKit.LibDf rt L tls off ∧ SeedStacks startStack L Sw) ∧
      ∃ (x : ProverAsm.Statement.Input) (p : ProverAsm.Model.Shim.Program) (t : Nat → MachineState) (j : Nat) (c : ExecOnce.Call) (w : RunStart), Trace t ∧
        (t 0).pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ PoolUninit w.m0.dmem ∧ TopologyAt 2 (t j).data.dmem ∧ SetupConditions rt tls off kl StartRefused (t j) ∧
        OnceMeets rt L tls cell off kl x p c true w (t j) := by
  let _ : Host := StopLib.hostS
  have hF := StopLib.hostFactsS
  have hX : LaterCall.InWindows := fun l hl ↦ StopLib.windowsS l hl
  obtain ⟨kl, hL⟩ := library_premises
  obtain ⟨_, L⟩ := hL (startOf cellsAt scratchDtpoffLabel)
  obtain ⟨kp, hp⟩ := PlacedLists.proveFns_of (fun _ h ↦ StopLib.placedS h) (ProverX64V3Clmul.Prove.CpuProve.entryLabel, _) (List.mem_of_getElem? (i := 0) rfl)
  obtain ⟨cd, hcd⟩ := PlacedLists.proveFns_of (fun _ h ↦ StopLib.placedS h) (ProverX64V3Clmul.Prove.CpuProveExecution.entryLabel, _) (List.mem_of_getElem? (i := 1) rfl)
  obtain ⟨_, hw⟩ := (runCode L.list L.more hcd).executeWith
  obtain ⟨_, hlib⟩ := StopLib.libc_in
  obtain ⟨-, c2, -⟩ := execCode_of_listPlaced L.list
  obtain ⟨⟨k, hk⟩, ⟨ks, hks⟩, -⟩ := execFns_of_listPlaced L.list L.more
  obtain ⟨ke, hke⟩ := c2 ExecuteMem.code (by simp only [SegRun.Top.segRunCode, WalkMem.walkMemCode, List.mem_append, List.mem_cons, true_or])
  obtain ⟨σ, d, H⟩ := cold_full_state (ws := shimWords) hF hX
  have hst := H.start shaped_shim hF hX L.link.path 2400
  have hld := H.loaded hF hX L.list
  obtain ⟨t, j, ht, h0, hpc, hpre, hown, -, hT, -⟩ := once_reached (So := 12000 + segRunFrame + frameSize) hp hw hst (H.sharedCall shaped_shim hF hX) (H.tables hF hX) (contracts_up L.contracts.1 (by decide)).1 (by decide) (H.topology hF hX) (fun _ h ↦ h) rfl
  have hmade : ProverX64V3Clmul.Shim.StartProgram EntryLoaded.wInput wProgram := (ProverX64V3Clmul.Shim.startProgram_iff CallInput.valid_input).2 ⟨spelled, program_of⟩
  have hfull : Full (t j).data.dmem := full_of_inv (H.inv.frame hown) (by rw [H.threads.1]; rfl)
  have hat : (t j).pc = Host.addrOf k := hpc.trans (hk.label (j := 0) rfl)
  have hoff : OffSetups (t j) := by
    have h := once_off BuildRun.Cold.setups_placed (fun _ h ↦ h) trivial (by rw [ht.base j, h0]; rfl) StopLib.dfKeptS hk hlib hpre hfull hmade CallInput.valid_input hld.once callRepr_laws callRepr_name (by decide) (by decide) (by decide)
    rwa [← hat] at h
  have hset : SetupConditions (wrt 2400) EntryProve.tbP (startOf cellsAt scratchDtpoffLabel) kl StartRefused (t j) := ⟨hoff.system, L.parts⟩
  have htb : σ.tls 0 = EntryProve.tbP := hpre.pool.elim fun _ h ↦ h.tls
  exact ⟨_, wrt 2400, 2400 + 10608 + Shim.Start.fsz, 2400, 54288, _, kl, _, _, ⟨L.contracts, L.getenv, seedLinked_of L.list L.more L.tables, L.df, ⟨Nat.le_refl _, by decide⟩⟩, _, _, t, j,
    ⟨wrt 2400, 12000 + segRunFrame, σ, wProgram.decoded.witness.map Prod.fst, wProgram.decoded.mainFrame, (t j).data⟩, ⟨FirstCall.stackX, shimBlocks, EntryLoaded.wInput.rho, σ, _, mF d, _, shimBlocks⟩,
    ht, by rw [h0], H.uninit hF hX, hT, hset, {
      data := rfl
      runtime := rfl
      thread := htb
      room := by
        show 2400 + 5896 + 5136 ≤ 12000 + 5136
        decide
      code := ⟨k, ke, ks, hat, hk, hke, hks⟩
      program := hmade
      tables := hpre.tabled (H.tables hF hX)
      frame := ⟨rfl, by
        show wProgram.decoded.mainFrame < _
        decide⟩
      names := rfl
      pool := by
        show ∃ pool : PoolSt, pool.At σ (σ.tls 0) _ _ _
        rw [htb]
        exact hpre.pool
      call := ⟨CallInput.valid_input, ⟨hst, hld, hpre⟩, fun b hb ↦ by cases hb⟩
      setups := fun _ ↦ hset }⟩

#guard_axioms once_meets_cold

end ProverX64V3Clmul.Runtime.Witness.Joint
