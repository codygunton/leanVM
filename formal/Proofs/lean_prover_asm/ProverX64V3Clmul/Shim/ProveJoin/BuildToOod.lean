import ProverX64V3Clmul.Shim.ProveJoin.Returns
import ProverX64V3Clmul.Shim.ProveJoin.ToPacketTarget
import ProverX64V3Clmul.Execute.ExecOnce.AnyCall
import ProverX64V3Clmul.Execute.ExecOnce.CallRuns
import ProverX64V3Clmul.Execute.ExecOnce.WholeSteps
import ProverX64V3Clmul.Runtime.AllocAbortOf
import ProverAsm.Runtime.X64.ClaimEnds
import ProverAsm.Heavy

/-!
# From the build's start to the end of `ood_sample` on one execution (x86-64)

**`build_to_ood`** proves the premise `BuildToOod` of `Returns.lean`: an execution of a legal call of Prove that is at the build's start (118 of `prove_execution`) comes to the end of `ood_sample` (3748), or to an end with a name (`StopAt`). Its parts are

- `BuildPlace.to_buildEnd`: from 118 to the end of the build (2656), where the witness of the specification exists, as the layout was admitted (`witness_of_entry`);
- `AtBuildEnd.run`: from 2656 through the commitment and `ood_sample`, whose stops are for want of memory (`commitStage_memory`, `oodStage_alloc`), or for `2 ^ 56` threads or more.

**`proveReturnsClassified_of_tail`**, **`proveAbiFrame_of_tail`**: so the two end texts of `Returns.lean` have one open premise, `OodToReturn`.

`claim`: the vtable of the claims' `Once` does not wrap around. It is a fact of the linked file that `ProveRun` does not have.

**An end says that an allocation failed, not which request it was**, as for the other ends of `StopAt`.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement LeanVM.Prover LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (runCode)
open ProverAsm.Model.End (HeapBlock ReplayFacts)
open ProverAsm.Runtime.Hrk (Seen)
open ProverAsm.Statement.Commit.X64 (claimOnceVtableLabel vtableCallMut)
open ProverAsm.Commit.X64.Keep ProverAsm.Commit.X64.Ood
open ProverX64V3Clmul.DispKit (PoolOwn SetupStopOf TopoOwn OrOff PoolInitIn Runs setupStops_ends)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort MemoryAbort)
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Mle.EvalPar (evalParCalls)
open Deployment.C5.Target (AtBuildEnd AtBuildEnd.run CommitPlaces EvalPlaces RetainedCut.atBuildEnd)

section
variable [Host]

/-! ## The stops of the commitment are for want of memory -/

private theorem transcriptStage_alloc {kh : Nat} {s0 st : MachineState} (h : StageStop (transcriptStage kh) s0 st) : AllocStop st := by
  cases h with
  | lib mem => exact absurd mem List.not_mem_nil
  | sub mem _ _ ends =>
    obtain rfl := List.mem_singleton.1 mem
    exact allocStage_alloc ends
  | claim mem => exact absurd mem List.not_mem_nil
  | record mem => exact absurd mem List.not_mem_nil

private theorem commitStage_memory {cd kn ks kf kg kc : Nat} {s0 st : MachineState} (h : StageStop (commitStage (transformCalls kg kc) cd kn ks kf) s0 st) : MemoryAbort st := by
  cases h with
  | lib mem at_ _ =>
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 mem
    exact .inl (.of_stop (FailStop.alloc at_))
  | sub mem _ _ ends =>
    simp only [commitStage, commitWith, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact ends.elim
    · exact .inl (.of_stop (allocStage_alloc ends))
    · exact .inl (.of_stop (allocStage_alloc ends))
    · exact ends.2.imp (fun h ↦ .of_stop (h.alloc transformCalls_exits)) And.left
    · exact .inl (.of_stop (allocStage_alloc ends))
  | claim mem => exact absurd mem List.not_mem_nil
  | record mem => exact absurd mem List.not_mem_nil

private theorem oodStage_alloc {kh kv km ke kp kf : Nat} {s0 st : MachineState} (h : StageStop (oodCallStage kh kv (SubSite.stage mleEvalParLabel (failStage (evalParCalls km ke kp kf)))) s0 st) : AllocStop st := by
  cases h with
  | lib mem => exact absurd mem List.not_mem_nil
  | sub mem _ _ ends =>
    simp only [oodCallStage, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact transcriptStage_alloc ends
    · exact allocStage_alloc ends
    · cases ends with
      | lib mem at_ _ =>
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 mem
        exact FailStop.alloc at_
      | sub mem => exact absurd mem List.not_mem_nil
      | claim mem => exact absurd mem List.not_mem_nil
      | record mem => exact absurd mem List.not_mem_nil
    · exact allocStage_alloc ends
  | claim mem => exact absurd mem List.not_mem_nil
  | record mem => exact absurd mem List.not_mem_nil

/-! ## The build -/

/-- **Where the build starts, the specification's witness exists**: the layout was admitted. -/
theorem witness_of_entry {rt : ProverAsm.Runtime.Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {off : Nat} {x : Input} {pi : BitVec 64} {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {hold : List (BitVec 64 × Nat)}
    {a : ProverAsm.Contract.Layout.BuildArgs} {m : MachineData} (F : Entry rt S σ tb off x pi ex.memory Rp.steps hold a m) : ∃ W, witness? x.prog x.input ex = some W := by
  obtain ⟨L, hL, hs, -⟩ := F.rows.layout F.layout
  have hmu : a.layout.shape.mu = L.stackLog := congrArg ProverAsm.Model.Witness.Columns.StackLayout.mu hs
  have hsmall : ∀ r ∈ ProverAsm.Model.End.countsOf Rp.steps, r ≤ 2 ^ 30 := fun r hr ↦ by
    simp only [ProverAsm.Model.End.countsOf, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Array.countP_le_size.trans Rp.size
  rw [Rp.rows] at hL
  obtain ⟨L', hL', hlog⟩ := ProverAsm.Model.End.buildLayout_some x.prog F.rows.logSize F.rows.memGe F.rows.memLe hsmall
  obtain rfl : L' = L := Option.some.inj (hL'.symm.trans hL)
  exact Option.isSome_iff_exists.1 ((ProverAsm.Model.End.witness?_isSome_iff F.rows.logSize Rp.boundary Rp.replay Rp.size Rp.rows).2 (hlog ▸ hmu ▸ F.admitted))

variable {r : Nat → MachineState} {b : Ctx} {x : Input} {R M : BitVec 64 → Prop} {t : Option GPowHdr} {tb : BitVec 64} {off Sw S Sc kp ke i c : Nat} {V : Seen} {eno : BitVec 64} {σ : RtState}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {z : Nat}

/-- **From the build's start to its end, or to an end with a name.** -/
theorem BuildPlace.to_buildEnd (claim : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) (P : ProveRun r b x R M t tb off Sw S Sc kp ke V eno) (B : BuildPlace r b x R M t tb off kp ke i c σ program bl m z) :
    ∃ j, z ≤ j ∧ ((∃ W σ' T pool wp sc msg p len w, AtBuildEnd ke b.rt (execStack b + 8) σ' T pool wp tb off sc msg x W p len w (r j)) ∨ StopAt r b tb off V eno j) := by
  obtain ⟨σB, pi, hold, a, Mb, ex, Rp, m1, hx, Q, -, hR, hM⟩ := B.start
  obtain ⟨hz, F, hrest, hpow, -⟩ := Q.build.start
  obtain ⟨W, hW⟩ := witness_of_entry F
  have L := P.library
  have b1 := L.build
  have hB : ColdLibsDf b.rt (execStack b + 8) b.rt.budget (b.rt.budget + 51888) (max b.rt.budget 39656) b.rt.budget (b.rt.budget + 8) tb off :=
    ColdLibsDf.of_contracts L.contracts L.df (by show b.rt.budget + 124488 ≤ b.S - 3968 + 8; omega) L.worker
  -- the ends of a setup that the run from Prove's entry calls
  let G : MachineState → Prop := fun st ↦ AllocAbort st ∨ SetupStopOf (OrOff (TopoOwn r b.rt tb) r) (OrOff (PoolOwn r b.rt tb off) r) b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st
  have hE : ∀ d, PoolInitIn (fun st ↦ G st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) (ProverX64V3Clmul.Runtime.holeRt b.rt d) (b.rt.budget + 8) tb off := fun d ↦
    ((setupStops_ends (G := G) (setupsEnd_run P.trace P.base L) (fun _ h _ ↦ .inl h) fun _ h ↦ .inr h).poolIn (Nat.le_add_right _ 8) L.df (pool_at_build L)).hole d
  have run : ∀ n, Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r n) := fun n ↦ P.start ▸ P.trace.runs (Nat.zero_le n)
  have stop : ∀ {n}, BuildStopOf (fun st ↦ G st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) b.rt ke tb off m1 (r n) → StopAt r b tb off V eno n := fun {n} h ↦ by
    rcases h with h | ⟨-, -, _, -, _, _, h, -⟩
    · exact .memory (allocAbort_of_allocation h)
    · rcases h.resolve_right fun hn ↦ hn (run n) with h | h
      · exact .memory h
      · exact .setup (setupStop_on_run ⟨n, rfl⟩ h)
  obtain ⟨j1, a1, h⟩ := (packets_retained_all_ends (fun _ ↦ hE) (runCode P.listed P.more P.execution) F hB hpow hrest hR hM).along_trace P.trace P.base hz
  rcases h with h | ⟨-, _, -, h⟩
  · exact ⟨j1, a1, .inr (stop h)⟩
  obtain ⟨j2, a2, h⟩ := h.along_trace P.trace P.base rfl
  rcases h with h | ⟨-, -, h⟩
  · exact ⟨j2, a1.trans a2, .inr (stop h)⟩
  obtain ⟨j3, a3, h⟩ := h.along_trace P.trace P.base rfl
  rcases h with h | ⟨p, h⟩
  · exact ⟨j3, a1.trans (a2.trans a3), .inr (stop h)⟩
  obtain ⟨σ', T, pool, wp, sc, msg, p', len, he⟩ := RetainedCut.atBuildEnd h p F hrest (Nat.le_add_left _ _) claim hW
  exact ⟨j3, a1.trans (a2.trans a3), .inl ⟨W, σ', T, pool, wp, sc, msg, p', len, _, he.1⟩⟩

/-! ## The commitment and `ood_sample` -/

/-- **From the build's start to the end of `ood_sample`** on each execution of a legal call, or to an end with a name. -/
theorem build_to_ood (claim : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) : BuildToOod := by
  intro r b x R M t tb off Sw S Sc kp ke V eno P i c σ program bl m z B
  obtain ⟨j, hj, ⟨W, σ', T, pool, wp, sc, msg, p, len, w, E⟩ | h⟩ := B.to_buildEnd claim P
  swap
  · exact ⟨j, hj, .inr (.inl h)⟩
  have C := CommitCode.of_placed (runCode P.listed P.more P.execution).commit
  obtain ⟨kn, hn⟩ := C.builderNew
  obtain ⟨ks, hs⟩ := C.standard
  obtain ⟨kf, hf⟩ := C.builderFinish
  obtain ⟨kg, hg⟩ := C.finishGrow
  obtain ⟨kc, hc⟩ := C.sink.onceClosure
  obtain ⟨kv, hv⟩ := C.sampleVec
  obtain ⟨kh, hh⟩ := C.finishGrowBytes
  have rho : x.rho ≤ 4 := B.taken.2
  obtain ⟨km, hm⟩ := C.evalPar
  obtain ⟨kl, he⟩ := C.eval
  obtain ⟨kp, hp⟩ := C.packedEq
  obtain ⟨kq, hq⟩ := C.fillEqTable
  have run := E.run P.listed P.more P.execution ⟨hn, hs, hf, hg, hc, hv, hh⟩ ⟨hm, he, hp, hq⟩ P.library rfl rho
  -- the cuts, in their order
  have mem : ∀ {n}, MemoryAbort (r n) → StopAt r b tb off V eno n ∨ LibAbort (r n) ∨ ManyThreads r n := fun h ↦ h.elim (fun h ↦ .inl (.memory h)) fun h ↦ .inr (.inl h)
  have late : ∀ {q n}, j ≤ n → StopIf (oodCallStage kh kv (SubSite.stage mleEvalParLabel (failStage (evalParCalls km kl kp kq)))) (FewThreads T) (r q) (r n) → StopAt r b tb off V eno n ∨ LibAbort (r n) ∨ ManyThreads r n := fun {q n} hn h ↦
    h.elim (fun h ↦ mem (.inl (.of_stop (oodStage_alloc h)))) fun h ↦ .inr (.inr ⟨h.2, j, hn, T, E.ready.1.1, h.1⟩)
  obtain ⟨q, a1, h | ⟨pc, σq, pv, -, -, -, -, -, -, -, -, h⟩⟩ := run.along_trace P.trace P.base rfl
  · exact ⟨q, hj.trans a1, .inr (mem (.inl (.of_stop (transcriptStage_alloc h))))⟩
  have hq := hj.trans a1
  obtain ⟨n1, b1, h | ⟨-, -, _, _, -, -, h⟩⟩ := h.along_trace P.trace P.base rfl
  · exact ⟨n1, hq.trans b1, .inr (mem (commitStage_memory h))⟩
  obtain ⟨n2, b2, h | ⟨-, h⟩⟩ := h.along_trace P.trace P.base rfl
  · exact ⟨n2, hq.trans (b1.trans b2), .inr (mem (commitStage_memory h))⟩
  obtain ⟨n3, b3, h | ⟨-, -, h⟩⟩ := h.along_trace P.trace P.base rfl
  · exact ⟨n3, hq.trans (b1.trans (b2.trans b3)), .inr (mem (commitStage_memory h))⟩
  have c3 := b1.trans (b2.trans b3)
  obtain ⟨n4, b4, h | ⟨-, -, h⟩⟩ := h.along_trace P.trace P.base rfl
  · exact ⟨n4, hq.trans (c3.trans b4), .inr (late (a1.trans (c3.trans b4)) h)⟩
  obtain ⟨n5, b5, h | ⟨-, -, -, h⟩⟩ := h.along_trace P.trace P.base rfl
  · exact ⟨n5, hq.trans (c3.trans (b4.trans b5)), .inr (late (a1.trans (c3.trans (b4.trans b5))) h)⟩
  have c5 := c3.trans (b4.trans b5)
  obtain ⟨n6, b6, h | ⟨-, h⟩⟩ := h.along_trace P.trace P.base rfl
  · exact ⟨n6, hq.trans (c5.trans b6), .inr (late (a1.trans (c5.trans b6)) h)⟩
  obtain ⟨n7, b7, h | ⟨-, -, -, -, _, _, _, -, -, h⟩⟩ := h.along_trace P.trace P.base rfl
  · exact ⟨n7, hq.trans (c5.trans (b6.trans b7)), .inr (late (a1.trans (c5.trans (b6.trans b7))) h)⟩
  have c7 := c5.trans (b6.trans b7)
  obtain ⟨n8, b8, h | ⟨-, h⟩⟩ := h.along_trace P.trace P.base rfl
  · exact ⟨n8, hq.trans (c7.trans b8), .inr (late (a1.trans (c7.trans b8)) h)⟩
  obtain ⟨n9, b9, h | ⟨pc', stop, -, -⟩⟩ := h.along_trace P.trace P.base rfl
  · exact ⟨n9, hq.trans (c7.trans (b8.trans b9)), .inr (late (a1.trans (c7.trans (b8.trans b9))) h)⟩
  have c9 := c7.trans (b8.trans b9)
  exact ⟨n9, hq.trans c9, .inl ⟨B, hq.trans c9, pc', q, _, _, _, _, _, _, _, _, _, hq, c9, pc, stop⟩⟩

/-- **`ProveReturnsClassified` from what follows `ood_sample`.** -/
theorem proveReturnsClassified_of_tail (claim : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) (h : OodToReturn) : ProveReturnsClassified := proveReturnsClassified_of_middle (build_to_ood claim) h

/-- **`ProveAbiFrame` from what follows `ood_sample`.** -/
theorem proveAbiFrame_of_tail (claim : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) (h : OodToReturn) : ProveAbiFrame := proveAbiFrame_of_middle (build_to_ood claim) h

end

end ProverX64V3Clmul.Shim.ProveJoin

#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.build_to_ood
#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.proveReturnsClassified_of_tail
#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.proveAbiFrame_of_tail
