import ProverX64V3Clmul.Runtime.Witness.Joint.BuildRun.Handoff
import ProverAsm.Witness.AllStates
import ProverAsm.Witness.FullBuild
import ProverAsm.Heavy

/-!
# P.05: the build with no pool, with the conditions of the two setups (x86-64)

**`no_pool_conditions`**: all premises of `P05BuildNoPool` at one state at 118 of the model host `StopLib.hostS`, those of its second part too: `SetupConditions` at this state, two threads in `TOPOLOGY` and no pool. The state is the one of `Handoff.lean`, where the rest of the
heap is given out (`full_grown`).

`setups_placed`: on this host the two setups and the functions that end a run with no memory are placed.

**What it does not show**: a run that sets the pool up. The heap is full, so the run from this state stops at the first allocation, before any setup (`build_off`).
-/

namespace ProverX64V3Clmul.Runtime.Witness.BuildRun.Cold

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve
open ProverAsm.Contract.Prove.Handoff (Entry ProgramPowersAt)
open ProverAsm.Witness.ColdFill ProverAsm.Witness.StopRun
open ProverAsm.Witness.WarmState (piA)
open ProverAsm.Runtime.Spawn (StartRefused)
open ProverX64V3Clmul.DispKit (SetupConditions)

theorem full_grown [Host] {G C : Label → Nat} (hF : HostFacts G C) : ∃ σ d, GrownTo 536870912 G C σ d ∧ Full d := by
  obtain ⟨σ, d, H⟩ := grown hF
  obtain ⟨own', d', h1, h2, h3, h4, h5⟩ := heap_full H.inv (by rw [H.threads.1]; rfl) (by rw [blocks0.2]; have := hE_le; omega)
  have sub : ∀ p, own' p → σC.own p := fun p hp ↦ H.own p (h3 p hp)
  exact ⟨_, d', {
    inv := h1
    apart := ⟨fun b hb i hi ho ↦ H.apart.1 b hb i hi (h3 _ ho), H.apart.2.1, fun b hb ↦ ⟨fun i hi ↦ h5 _ ((H.apart.2.2 b hb).1 i hi), (H.apart.2.2 b hb).2⟩⟩
    got := ⟨fun l hl ↦ ⟨(H.got.1 l hl).1.of_agree fun i hi ↦ h4 _ ((H.got.1 l hl).2.2 i hi), (H.got.1 l hl).2.1, fun i hi ho ↦ (H.got.1 l hl).2.2 i hi (h3 _ ho)⟩, H.got.2⟩
    live := H.live
    own := sub
    from' := H.from'
    same := fun p hp ↦ (h4 p fun h ↦ hp (H.own p h)).trans (H.same p hp)
    kept := fun p hp ↦ h5 p (H.kept p hp)
    unm := fun p hp ↦ by
      have e := H.unm p hp
      refine (h4 p fun ho ↦ ?_).trans e
      have := ownE H ho
      have hs : ((dC G C).get? p).isSome := dX_some (by omega)
      rw [Option.isNone_iff_eq_none.1 hp] at hs
      cases hs
    threads := H.threads }, h2⟩

section

attribute [local instance high] instLabelsOfHost
attribute [local instance high] ProverAsm.Witness.StopLib.hostS

theorem setups_placed : SetupsPlaced where
  topology := ProverAsm.Witness.StopLib.setupCodeS.init
  pool := ProverAsm.Witness.StopLib.placedS (f := ProverAsm.Witness.Place.Pool1.fParallelPoolClosure0) (ProverAsm.Witness.StopLib.inPool1 _ (by simp [ProverAsm.Witness.Place.Pool1.fns]))
  chain := chainS
  apart := abortS

open ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place.All in
/-- **All premises of `P05BuildNoPool` hold together**, for each input of the program, with two threads in `TOPOLOGY`, no pool, and the conditions of the two setups at the build's start. -/
theorem no_pool_conditions (adv : LeanVM.Prover.Exec.Advice) (pi : LeanVM.Semantics.PublicInput) : ∃ (rt : Runtime) (off k Sbuild Sr Sd S2 Sm Si kl : Nat) (σ : RtState) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData),
    PlacedCode.RunCode k ∧ ColdLibsDf rt Sbuild Sr Sd S2 Sm Si tbP off ∧ rt.budget ≤ Si ∧ Entry rt Sbuild σ tbP off (inputN adv pi) piA imgN stepsN hold a m ∧ ProgramPowersAt σ m.dmem ∧
      BuildRest Sbuild σ tbP off a m ∧ PoolUninit m.dmem ∧ TopologyAt 2 m.dmem ∧ SetupConditions rt tbP off kl StartRefused ⟨m, Host.addrOf (k + 118)⟩ := by
  have hF := ProverAsm.Witness.StopLib.hostFactsS
  obtain ⟨kl, hL⟩ := library_premises
  obtain ⟨_, L⟩ := hL (startOf cellsAt scratchDtpoffLabel)
  obtain ⟨cd, hp⟩ := ProverAsm.Witness.PlacedLists.proveFns_of (fun _ h ↦ ProverAsm.Witness.StopLib.placedS h) (ProverX64V3Clmul.Prove.CpuProveExecution.entryLabel, _) (List.mem_of_getElem? (i := 1) rfl)
  obtain ⟨_, hlib⟩ := ProverAsm.Witness.StopLib.libc_in
  obtain ⟨σ, d, H, hf⟩ := full_grown hF
  have h8 : 8 ≤ 2400 + 124488 := by decide
  have hS : 2400 + 124488 ≤ 0x40000 := by decide
  have F := cold_of_grown (s := seedN (inputN adv pi)) (B := 2400) (S := 2400 + 124488) H hF h8 hS
  have hfull : Full (mS (seedN (inputN adv pi)) d).dmem := ⟨hf.bump.of_agree fun i hi ↦ ownE_same H (H.inv.ownBump i (by omega)), hf.thr.of_agree fun i hi ↦ ownE_same H (H.inv.ownThr hi)⟩
  have hfacts := stopFacts_of_run F.rows F.layout F.admitted (by rw [span_eq]; decide)
  exact ⟨wrt 2400, startOf cellsAt scratchDtpoffLabel, cd, _, _, _, _, _, _, kl, σ, _, _, mS (seedN (inputN adv pi)) d, PlacedCode.runCode L.list L.more hp, ColdLibsDf.of_contracts L.contracts L.df (Nat.le_refl (2400 + 124488)) L.worker,
    Nat.le_add_right _ _, entry_at H hF h8 hS rfl rfl rfl, powers_at H hF, rest_at H hF h8 hS, F.cold.once, topoE H hF,
    (build_off setups_placed (fun _ h ↦ h) trivial rfl hp hlib F.toWarmStartAt.buildPre hfull h8 ⟨hfacts.span, hfacts.memLen, hfacts.rows, hfacts.len, hfacts.height, hfacts.heightLt, hfacts.window, hfacts.memory, hfacts.ops⟩
      (show 0 < argsS.run.span by rw [span_eq]; decide) (show argsS.run.span < 2 ^ 64 by rw [span_eq]; decide)).system, L.parts⟩

end

#guard_axioms no_pool_conditions

end ProverX64V3Clmul.Runtime.Witness.BuildRun.Cold
