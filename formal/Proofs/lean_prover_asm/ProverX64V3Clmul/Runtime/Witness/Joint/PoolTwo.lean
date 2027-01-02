import ProverAsm.Witness.ColdPoolEntry
import ProverX64V3Clmul.Runtime.Witness.Joint.FillTwo
import ProverX64V3Clmul.Runtime.Witness.Joint.TwoCalls
import ProverX64V3Clmul.Runtime.Witness.Joint.WarmState
import ProverX64V3Clmul.Runtime.Witness.Joint.WriterStart
import ProverX64V3Clmul.Shim.PoolEntry.FixedTarget
import ProverX64V3Clmul.Shim.PoolEntry.FrozenAtProver
import ProverX64V3Clmul.Shim.PoolEntry.FrozenOf
import ProverAsm.Heavy

/-!
# P.05: clauses of the text at states with two threads (x86-64)

`Deployment.P05.Target.p05` is a conjunction. Each theorem here has no premise, and gives one state of the model host `ColdLib.host2` with the premises of one clause, for the runtime of the theorem:

- **`build_progress_two`** (`P05BuildProgressFixed`): a state at directive 118 with a ready pool of two threads (`WarmState.lean`). `fill_two` is the state of the clause on the fills (`P05TableFillReturnFixed`);
- **`pool_setup_two`** (`BuildColdSetupTight`): the entry of `POOL`'s setup, with no pool and two threads in `TOPOLOGY`;
- **`build_entry_detected`** (`P05BuildEntryFrozen`): a state at directive 118 with no pool and two threads in `TOPOLOGY`;
- **`keep_placement_two`** (`P05PreservePlacement`): a dispatch that changes nothing, with a pool of two threads.

`P05Setup`, `P05Wait`, `P05HoleWait` and `P05ClaimLib` ask for the library only, whose contracts are `outer_two`.

**What is not here**: `P05DispatchFixed`, whose states are inside `segments::run`, in `Launch/DispatchMet.lean` and `FinishTwo.lean`; `P05AppendReturnFixed`, which is in `AppendReturn.lean`; `P05BuildEntryFrozen` with a ready pool; `P05FreshPlacementFrozen`, which asks for the end of a setup that succeeds. `P05BuildNoPool` is in `BuildRun/Stops.lean`.

**What the states do not show.** They are built, not reached. The library is a model on one thread: the second thread is in the runtime's state and in the pool's memory.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit.X64 (DispatchRt PoolReady Scratches)
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open ProverAsm.Witness ProverAsm.Witness.ColdLib ProverAsm.Witness.ColdCall ProverAsm.Witness.EntryProve
open ProverAsm.Witness.EntryLoaded (wInput)
open ProverAsm.Witness.ColdFill (library_together)
open ProverX64V3Clmul.DispKit (LibDf)
open ProverX64V3Clmul.Execute.ExecOnce
open Wave0.Runtime
open Frozen.P05 hiding ImageLink

attribute [local instance high] instLabelsOfHost
attribute [local instance high] host2

public section

/-- **The premises of the whole text**, with those on the library of its single clauses: for a runtime of 1712 bytes, and a worker's stack `Sw`. -/
theorem outer_two : ∃ Sw, 1712 ≤ Sw ∧ ScratchDtpoff offT ∧ RuntimeContracts (wrt 1712) 1712 Sw tbP (tbP + addrOf workerIdDtpoffLabel) offT ∧ LibDf (wrt 1712) 1712 tbP offT ∧ BodiesPlaced (RuntimeBodies ++ BuildBodies ++ FillBodies ++ FillBodiesMore ++ BuildBodiesMore) := by
  obtain ⟨b, R, M, h, -⟩ := warm_call
  obtain ⟨Sw, S, Sc, ke, kp, k, ks, kw, T, E⟩ := h.entry
  have hc := E.library.contracts
  have hd := E.library.df
  have h1 := E.claimStack
  have h2 := E.workerStack
  rw [h.rt] at hc hd h1
  have h1 : 1712 + 6128 ≤ Sc := h1
  exact ⟨Sw, by omega, h.state.loader.scratch, hc, hd, code_at_prover E.list⟩

/-- A ready pool is set up. -/
private theorem not_uninit {σ : RtState} {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {d : DataMem} (h : PoolReady σ T p wp cell sc d) (hT : 2 ≤ T) : ¬ PoolUninit d := fun hu ↦
  absurd (hu.2.symm.trans (h.1.2.1 hT).pool.2.1.2) (by decide)

/-- **The clause on the build, with a pool of two threads**: all its premises hold at one state at 118. -/
theorem build_progress_two : ∃ B Sw k off σ a m, BuildMet (wrt B) Sw (B + 124488) k tbP (tbP + addrOf workerIdDtpoffLabel) off σ a m ∧ TopologyAt 2 m.dmem ∧ ¬ PoolUninit m.dmem := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨B, Sw, h1, h2, hl, ⟨k, hk⟩, hdk, -, hrc⟩ := library_together
  obtain ⟨σ, m, W, W1, -⟩ := WarmState.warm_all_two (B := B) (S := B + 124488) (default, default) hostFacts2 ColdFill.threads2 (by omega) (by omega)
  have ho := W.offEq
  refine ⟨B, Sw, k, _, σ, _, m, ⟨code_at_prover hl, hk, premises_at_prover hl hrc hdk h2 (Nat.le_refl _), 2, _, _, _, W.tbs, ho, ⟨W.buildPre, W1⟩,
    ⟨W.placed.scratch, W.placed.starts, W.placed.tables, W.placed.buffers⟩, ?_⟩, W.ready.1.1, not_uninit W.ready (Nat.le_refl 2)⟩
  have h := W.admitted
  show TausFit WarmState.argsS.layout
  rw [W.layout] at h ⊢
  exact ProverAsm.Layout.X64.Build.tausFit_of_layoutOf h

/-- **The setup of a pool of two threads**: all premises of `BuildColdSetupTight` at one entry of it. -/
theorem pool_setup_two : ∃ σ line m, PoolInitSpec (wrt 1312) 1312 tbP offT ∧ ImageLink proveImage tbP ∧ ColdAt proveImage (wrt 1312) σ tbP offT line m ∧ SetupStack proveImage 1312 σ tbP line m ∧ TopologyAt 2 m.dmem := by
  have hF : HostFacts Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) := hostFacts2
  obtain ⟨_, _, B, Sw, -, hB, -, -, hR, -⟩ := cold_holds (Sl := 0) (lib := 0) (by omega) offT
  obtain rfl : B = 1312 := by omega
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h18, -⟩, -⟩ := hR
  exact ⟨ColdFill.σC, scratchEmpty, ColdFill.mC Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt), h18, (ColdFill.linkC hF).of_sub prove_sub_all, ColdFill.coldC hF, setupStackC hF (by decide), ColdFill.topology_at hF⟩

private theorem starts_in : ∀ l ∈ startStatics, l ∈ proveImageAll.statics := by decide +kernel

section
variable {b : ProverX64V3Clmul.Shim.Ctx} {R M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr}

/-- The state of the call with the stack pointer 4096 bytes lower: a frame that is the call's own. -/
def lowered (m : MachineData) : MachineData := { m with regs := m.regs.set64 .rsp (rspOf m - 4096#64) }

/-- **The clause on the build's entry**: its premises at a state at 118 that has the memory of a call between two calls of the process, and `100000` bytes of stack. -/
theorem TwoCall.build_entry (h : TwoCall b R M t) (hc : PoolCold b.σ₀ tbP (tbP + addrOf workerIdDtpoffLabel) offT M b.m0.dmem ∨ PoolWarmFrozen b.σ₀ tbP (tbP + addrOf workerIdDtpoffLabel) offT M b.m0.dmem) (hp : ∀ T p wp sc, sc.tbs 0 = tbP → sc.off = offT → PoolReady b.σ₀ T p wp (tbP + addrOf workerIdDtpoffLabel) sc b.m0.dmem → PoolPlacement b.σ₀ T p wp (tbP + addrOf workerIdDtpoffLabel) sc b.m0.dmem) :
    ImageLink proveImage tbP ∧ LeftReadyFrozen proveImage b.rt b.σ₀ tbP (tbP + addrOf workerIdDtpoffLabel) offT M (lowered b.m0) ∧ RtPre b.rt 100000 b.σ₀ (lowered b.m0) ∧
      StackOffLive b.σ₀ (rspOf (lowered b.m0) - BitVec.ofNat 64 100000) (100000 + 8) ∧
      (∀ q, ProverAsm.Statement.Commit.X64.InRegions [(rspOf (lowered b.m0) - BitVec.ofNat 64 100000, 100000 + 2888)] q → ¬ StartStatic q ∧ (M q → Still tbP (lowered b.m0).dmem q)) ∧
      ∀ T p wp sc, sc.tbs 0 = tbP → sc.off = offT → PoolReady b.σ₀ T p wp (tbP + addrOf workerIdDtpoffLabel) sc (lowered b.m0).dmem → PoolPlacement b.σ₀ T p wp (tbP + addrOf workerIdDtpoffLabel) sc (lowered b.m0).dmem := by
  have hr := h.input.rt
  have K := h.state
  have e : rspOf (lowered b.m0) = rspOf b.m0 - 4096#64 := rfl
  have h1 := hr.1.1
  have h2 := hr.1.2.1
  rw [h.stack] at h1
  have h1 : 912 + 130160 ≤ (rspOf b.m0).toNat := h1
  have sub : ∀ {q : BitVec 64}, (q - (rspOf b.m0 - 4096#64 - 100000#64)).toNat < 100000 + 2888 → scratchRet b.m0 (ProverX64V3Clmul.Shim.frameSize + b.S) q := fun {q} hq ↦ by
    rw [h.stack]
    show (q - (rspOf b.m0 - 131072#64)).toNat < 131072 + 8
    bv_omega
  have low : ∀ {q : BitVec 64}, scratchRet (lowered b.m0) 100000 q → scratchRet b.m0 (ProverX64V3Clmul.Shim.frameSize + b.S) q := fun {q} hq ↦ sub (by
    have hq : (q - (rspOf b.m0 - 4096#64 - 100000#64)).toNat < 100000 + 8 := hq
    omega)
  have img : ∀ r ∈ (proveImage.fixed ++ proveImage.writable) ++ proveImage.cells tbP, r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tbP := fun r hr ↦
    (List.mem_append.1 hr).elim (fun hr ↦ List.mem_append_left _ (prove_sub_all.all hr)) fun hr ↦ List.mem_append_right _ (prove_sub_all.cells tbP hr)
  refine ⟨link_two.of_sub prove_sub_all, ⟨⟨hr.2.1, hr.2.2.1, hr.2.2.2.2.1⟩, ⟨K.ready.topology, hc, K.ready.starts, K.ready.tables, K.ready.tablesMem, K.ready.panic, K.ready.env, K.ready.random, K.ready.inTask, K.ready.thread⟩, fun p hp ↦ ⟨(K.safe p hp).1, (K.safe p hp).2.1, fun ⟨r, hr, hx⟩ ↦ (K.safe p hp).2.2 ⟨r, prove_sub_all.all hr, hx⟩⟩,
    K.file.of_sub prove_sub_all, (K.loader.of_sub prove_sub_all).of_same fun _ _ _ _ ↦ rfl, fun r hr ↦ K.image r (img r hr), K.hole⟩, ⟨⟨?_, ?_, ?_⟩, hr.2.1, hr.2.2.1, fun q hq ↦ hr.2.2.2.1 q (low hq), hr.2.2.2.2.1, fun l hl i hi hx ↦ hr.2.2.2.2.2 l hl i hi (low hx)⟩, ?_, ?_, hp⟩
  · show 100000 ≤ (rspOf b.m0 - 4096#64).toNat
    bv_omega
  · show (rspOf b.m0 - 4096#64).toNat + 8 ≤ 2 ^ 64
    bv_omega
  · exact fun i hi ↦ ProverAsm.Runtime.BarFix.mapped hr.1.2.2 (low (ProverAsm.Runtime.inRange_add hi))
  · intro c hc
    have hl := h.input.live c hc
    rw [h.stack] at hl
    have hl : c.1.toNat + c.2 ≤ (rspOf b.m0 - 912#64 - 130160#64).toNat ∨ (rspOf b.m0 - 912#64 - 130160#64).toNat + (130160 + 912 + 8) ≤ c.1.toNat := hl
    show c.1.toNat + c.2 ≤ (rspOf b.m0 - 4096#64 - 100000#64).toNat ∨ (rspOf b.m0 - 4096#64 - 100000#64).toNat + (100000 + 8) ≤ c.1.toNat
    bv_omega
  · rintro q ⟨r, hr, hq⟩
    obtain rfl := List.mem_singleton.1 hr
    have off := kept_off h.legal (q := q) (.inr (.inr (.inr (sub hq))))
    refine ⟨fun ⟨l, hl, hx⟩ ↦ off (.inr ⟨(addrOf l.1, l.2), List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨l, starts_in l hl, rfl⟩)), hx⟩), fun hM ↦ absurd (.inl (.inl (.inl hM))) off⟩

end

/-- **The clause on the build's entry, with no pool and two threads in `TOPOLOGY`.** -/
theorem build_entry_detected : ∃ rt k σ M m, Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ ImageLink proveImage tbP ∧ LeftReadyFrozen proveImage rt σ tbP (tbP + addrOf workerIdDtpoffLabel) offT M m ∧ RtPre rt 100000 σ m ∧
    StackOffLive σ (rspOf m - BitVec.ofNat 64 100000) (100000 + 8) ∧
    (∀ q, ProverAsm.Statement.Commit.X64.InRegions [(rspOf m - BitVec.ofNat 64 100000, 100000 + 2888)] q → ¬ StartStatic q ∧ (M q → Still tbP m.dmem q)) ∧
    (∀ T p wp sc, sc.tbs 0 = tbP → sc.off = offT → PoolReady σ T p wp (tbP + addrOf workerIdDtpoffLabel) sc m.dmem → PoolPlacement σ T p wp (tbP + addrOf workerIdDtpoffLabel) sc m.dmem) ∧
    TopologyAt 2 m.dmem ∧ PoolUninit m.dmem := by
  obtain ⟨b, R, M, t, h, h1, h2⟩ := detected_call
  obtain ⟨k, hk⟩ := execution2
  have no : ∀ {T p wp cell sc}, ¬ PoolReady b.σ₀ T p wp cell sc b.m0.dmem := fun {T _ _ _ _} hr ↦ by
    have e : 2 = T := topologyAt_unique h2 hr.1.1
    exact not_uninit hr (Nat.le_of_eq e) h1
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.build_entry (.inl (h.state.ready.pool.resolve_right fun ⟨_, _, _, _, _, _, hr, _⟩ ↦ no hr)) fun _ _ _ _ _ _ hr ↦ (no hr).elim
  exact ⟨b.rt, k, b.σ₀, M, lowered b.m0, hk, a1, a2, a3, a4, a5, a6, h2, h1⟩

/-- **A dispatch that changes nothing, with a pool of two threads**: all premises of `P05PreservePlacement`, for no block handed back. -/
theorem keep_placement_two (rt : Runtime) (hrt : rt = wrt 1712) : ∃ σ p wp sc m, PoolPlacement σ 2 p wp (tbP + addrOf workerIdDtpoffLabel) sc m.dmem ∧
    DispatchRt rt σ σ p wp (tbP + addrOf workerIdDtpoffLabel) 2 sc [] sc.lines m m ∧
    (∀ q, DispatchReads p wp 2 (tbP + addrOf workerIdDtpoffLabel) m.dmem q ∨ WorkerMem σ wp 2 sc.tbs m.dmem q ∨ ProverAsm.Statement.Commit.X64.InRegions (gPowBlocks m.dmem) q →
      (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ ProverAsm.Statement.Commit.X64.InRegions [] q) ∧ TopologyAt 2 m.dmem ∧ ¬ PoolUninit m.dmem := by
  subst hrt
  obtain ⟨_⟩ := WarmProve.end_exists
  have hF := hostFacts2
  have hT := ColdFill.threads2
  have W := WriterStart.baseK (S := 8) hF hT (by decide)
  have R := WriterStart.rtK (B := 1712) hF
  have hp := WriterStart.readyK hF hT
  have H := warmHold_held W.image R.2.1 W.poolReady W.hole
  have none : ∀ q, ¬ ProverAsm.Statement.Commit.X64.InRegions [] q := fun _ ⟨_, hr, _⟩ ↦ nomatch hr
  have sh : ∀ q, Shared _ 2 _ _ _ _ _ q → _ := fun q hq ↦ (⟨shared_isSome W R.2.1 hq, H.own q (shared_held W H hq).1 (hole_isSome W.hole (shared_isSome W R.2.1 hq)), none q⟩ : _ ∧ _ ∧ _)
  refine ⟨_, _, _, _, WriterStart.mK Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt), WriterStart.placementK hF hT, ⟨R, fun _ h _ _ ↦ h, hp, fun _ h ↦ .inl h, fun i hi p h ↦ .inl (.inr (.inr ⟨i, hi, h⟩)), fun _ h hn ↦ absurd h hn, fun _ h ↦ .inl h, ⟨rfl, rfl⟩⟩,
    fun q hq ↦ ?_, hp.1.1, not_uninit hp (Nat.le_refl 2)⟩
  rcases hq with hq | hq | ⟨c, hc, hq⟩
  · exact sh q (.inl hq)
  · exact sh q (.inr hq)
  · have hl := gPow_live (WriterStart.tablesK hF).1 hc
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_offset hq
    exact ⟨(R.2.1.2.2 c hl).1 i hi, R.2.1.1 c hl i hi, none _⟩

end

#guard_axioms outer_two
#guard_axioms build_progress_two
#guard_axioms pool_setup_two
#guard_axioms build_entry_detected
#guard_axioms keep_placement_two

end ProverX64V3Clmul.Runtime.Witness.Joint
