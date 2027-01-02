import ProverX64V3Clmul.Shim.ProveJoin.EachTarget
import ProverX64V3Clmul.Execute.ExecOnce.ExitUnmask
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Contract.Prove.KeptCommit
import ProverAsm.Heavy

/-!
# C5.08 from the end of the build to the packet, on each execution (x86-64)

**`buildEnd_to_packet`**: an execution of a legal call that is at the end of the build (2656) inside the call goes through all cuts to the packet at 3748, or is at the named end of the part that it is in (`FromBuild`). It is the second half of `PacketReturn`; the first half, from the entry to 2656, has no proof here.

Two of its premises are not of `PacketReturn`. `BufferKept`: at the end of the build the caller's buffer is as at the entry, and nothing that the code writes from there on has a byte of it. It needs facts of the run before 2656, so it belongs to the first half. `BackingAt3748`: the `ProverData` at 3748 has the plan of the commitment.
`transform` gives the plan (`ExactPlanAt`), but the commitment's end (`CommitEnd`) does not carry it yet.

The run is taken at the host with data at the return address of the call (`AtBuildEnd.run` there), so that it stays inside the call. What it says comes back to the first host: the facts at a cut speak of labels and of memory only, and a named stop is one of a possible run (`stageStop_unmask`).
-/

namespace Deployment.C5.Target

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Closed (NotLeft)
open ProverAsm.Statement.EachRun
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Contract.Commit.MleEvalPar
open ProverAsm.Commit.X64.Keep ProverAsm.Commit.X64.Ood ProverAsm.Commit.X64.Ood.Entry
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Mle.EvalPar (evalParCalls)

/-! ## Named stops at the masked host -/

section
variable [H : Host] {N : Nat → Prop} [DecidablePred N]

/-- **A stop of a stage without dispatches at the masked host is one at the first host**: the calls are the same, and an end of a callee is an end of the same callee there. -/
theorem stageStop_unmask {G' G : Stage} (libs : ∀ c ∈ G'.libs, c ∈ G.libs ∧ c.why = fun _ _ ↦ True) (subs : ∀ d ∈ G'.subs, ∃ d2 ∈ G.subs, d2.entry = d.entry ∧ ∀ c st, d.Ends c st → d2.Ends c st) (disps : G'.disps = []) (dtors : G'.dtors = []) {s0 st : MachineState}
    (h : @StageStop (H.mask N) G' s0 st) : StageStop G s0 st := by
  cases h with
  | lib mem at_ answered =>
    obtain ⟨c, r, h1, h2, h3, h4, h5, -, h6⟩ := answered
    exact .lib (libs _ mem).1 at_ ⟨c, r, callsAt_unmask h1, reaches_unmask h2, h3, h4, h5, (libs _ mem).2 ▸ trivial, reaches_unmask h6⟩
  | sub mem call entry ends =>
    obtain ⟨d2, h1, h2, h3⟩ := subs _ mem
    rw [mask_inst] at entry
    exact .sub h1 (reaches_unmask call) (h2 ▸ entry) (h3 _ _ ends)
  | claim mem => exact absurd mem (disps ▸ List.not_mem_nil)
  | record mem => exact absurd mem (dtors ▸ List.not_mem_nil)

theorem claimNull_unmask {calls : List LibSite} {st : MachineState} (h : @ClaimNull (H.mask N) calls st) : ClaimNull calls st :=
  let ⟨s, h1, r, h2, h3, h4, h5⟩ := h
  ⟨s, h1, r, h2, h3, reaches_unmask h4, h5⟩

private theorem libAbort_unmask {st : MachineState} (h : @LibAbort (@instLabelsOfHost (H.mask N)) st) : LibAbort st := by
  rwa [mask_inst] at h

/-- The exit of a failed allocation of a `Vec` is the same state. -/
private theorem vecExit_mask : @VecExit (H.mask N) = @VecExit H := by
  funext st
  show @FailStop (H.mask N) st = @FailStop H st
  unfold FailStop
  rw [mask_inst]
  rfl

private theorem allocStage_mask {k : Nat} {calls : List (Label × Nat)} : @allocStage (H.mask N) k calls = allocStage k calls := by
  unfold allocStage
  simp only [mask_addrOf, vecExit_mask]

/-- A stop of a stage of allocations. -/
private theorem allocStop_unmask {k : Nat} {calls : List (Label × Nat)} {s0 st : MachineState} (h : @StageStop (H.mask N) (@allocStage (H.mask N) k calls) s0 st) : StageStop (allocStage k calls) s0 st := by
  rw [allocStage_mask] at h
  exact stageStop_unmask (fun c hc ↦ ⟨hc, by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc; rfl⟩) (fun _ h ↦ absurd h List.not_mem_nil) rfl rfl h

private theorem transcriptStop_unmask {kh : Nat} {s0 st : MachineState} (h : @StageStop (H.mask N) (@transcriptStage (H.mask N) kh) s0 st) : StageStop (transcriptStage kh) s0 st :=
  stageStop_unmask (fun _ h ↦ absurd h List.not_mem_nil) (fun d hd ↦ by
    obtain rfl := List.mem_singleton.1 hd
    exact ⟨_, List.mem_singleton_self _, rfl, fun _ _ h ↦ allocStop_unmask h⟩) rfl rfl h

private theorem commitStop_unmask {kg kc cd kn ks kf : Nat} {s0 st : MachineState} (h : @StageStop (H.mask N) (@commitStage (H.mask N) (@transformCalls (H.mask N) kg kc) cd kn ks kf) s0 st) :
    StageStop (commitStage (transformCalls kg kc) cd kn ks kf) s0 st := by
  have e : @transformCalls (H.mask N) kg kc = transformCalls kg kc := by
    unfold transformCalls ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls ProverAsm.Commit.X64.Once.boxCalls
    simp only [mask_addrOf, vecExit_mask]
  rw [e] at h
  refine stageStop_unmask (fun c hc ↦ ?_) (fun d hd ↦ ?_) rfl rfl h
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    refine ⟨List.mem_map.2 ⟨d, hd, ?_⟩, rfl⟩
    simp only [mask_addrOf, vecExit_mask]
  · simp only [commitStage, commitWith, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self, rfl, fun _ _ h ↦ h⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, fun _ _ h ↦ allocStop_unmask h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, fun _ _ h ↦ allocStop_unmask h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl, fun _ _ h ↦ ⟨reaches_unmask h.1, h.2.imp claimNull_unmask libAbort_unmask⟩⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), rfl, fun _ _ h ↦ allocStop_unmask h⟩

private theorem failStop_unmask {km ke kp kf : Nat} {s0 st : MachineState} (h : @StageStop (H.mask N) (@failStage (H.mask N) (@evalParCalls (H.mask N) km ke kp kf)) s0 st) : StageStop (failStage (evalParCalls km ke kp kf)) s0 st := by
  have e : @evalParCalls (H.mask N) km ke kp kf = evalParCalls km ke kp kf := by
    unfold evalParCalls ProverX64V3Clmul.Mle.EvalPar.evalCalls ProverX64V3Clmul.Mle.parCalls ProverX64V3Clmul.Mle.mleCalls ProverX64V3Clmul.Mle.packedCalls ProverX64V3Clmul.Mle.fillCalls
    simp only [mask_addrOf]
  rw [e] at h
  refine stageStop_unmask (fun c hc ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) rfl rfl h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  refine ⟨List.mem_map.2 ⟨d, hd, ?_⟩, rfl⟩
  rw [vecExit_mask]

private theorem oodStop_unmask {kh kv km ke kp kf : Nat} {s0 st : MachineState}
    (h : @StageStop (H.mask N) (@oodCallStage (H.mask N) kh kv (@SubSite.stage (H.mask N) mleEvalParLabel (@failStage (H.mask N) (@evalParCalls (H.mask N) km ke kp kf)))) s0 st) :
    StageStop (oodCallStage kh kv (SubSite.stage mleEvalParLabel (failStage (evalParCalls km ke kp kf)))) s0 st :=
  stageStop_unmask (fun _ h ↦ absurd h List.not_mem_nil) (fun d hd ↦ by
    simp only [oodCallStage, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self, rfl, fun _ _ h ↦ transcriptStop_unmask h⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, fun _ _ h ↦ allocStop_unmask h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, fun _ _ h ↦ failStop_unmask h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl, fun _ _ h ↦ allocStop_unmask h⟩) rfl rfl h

/-- **Code that is placed at the masked host at all is there where it is at the first host**, if it begins with a label and has no data. -/
private theorem placed_back {F : List Directive} {k : Nat} (h0 : ∃ l, F[0]? = some (.label l)) (hF : noData F = true) (h : Placed F k) (h' : ∃ k', @Placed (H.mask N) F k') : @Placed (H.mask N) F k := by
  obtain ⟨l, h0⟩ := h0
  obtain ⟨k', h'⟩ := h'
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 h0
  have h1 := h.2 0 hl
  have h2 := (placed_unmask hF h').2 0 hl
  rw [e] at h1 h2
  obtain rfl := Nat.add_right_cancel (Option.some.inj ((show Host.prog.findIdx? _ = _ from h1).symm.trans h2))
  exact h'

end

/-! ## The run -/

section
variable [H : Host] {c : PacketCall} {e : BitVec 64} {r : Nat → MachineState}

private theorem list_exit (hr : c.Runs e r) {f : String × Program} (hf : f ∈ ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMain) {k : Nat} (h : Placed f.2 k) : @Placed (exitOf c.b) f.2 k :=
  h.mask fun i hi _ hb ↦ hr.outside f hf k h i hi (List.mem_singleton.1 hb).symm

/-- **The placed code at the host with data at the return address.** -/
theorem code_exit (L : c.Legal) (hr : c.Runs e r) {km ke kp kf : Nat} (hq : EvalPlaces km ke kp kf) :
    @ListPlaced (exitOf c.b) ∧ @MorePlaced (exitOf c.b) ∧ @Placed (exitOf c.b) ProverX64V3Clmul.Prove.CpuProveExecution.code c.cd ∧ @CommitPlaces (exitOf c.b) c.kn c.ks c.kf c.kg c.kc c.kv c.kh ∧ @EvalPlaces (exitOf c.b) km ke kp kf := by
  have h1 : @ListPlaced (exitOf c.b) := fun f hf ↦ (L.listed f hf).imp fun _ ↦ list_exit hr (List.mem_append_left _ hf)
  have h2 : @MorePlaced (exitOf c.b) := fun f hf ↦ (L.more f hf).imp fun _ ↦ list_exit hr (List.mem_append_right _ hf)
  have h3 : @Placed (exitOf c.b) ProverX64V3Clmul.Prove.CpuProveExecution.code c.cd :=
    list_exit hr (f := (ProverX64V3Clmul.Prove.CpuProveExecution.entryLabel, _)) (List.mem_append_left _ (List.mem_flatten.mpr ⟨ProverAsm.Statement.X64.proveFns, List.mem_of_getElem? (i := 9) rfl, List.mem_of_getElem? (i := 1) rfl⟩)) L.body
  have hP := @ProverAsm.Contract.Prove.PlacedCode.RunCode.commit (exitOf c.b) _ (@runCode (exitOf c.b) h1 h2 _ h3)
  have hC := @CommitCode.of_placed (exitOf c.b) hP
  have hA := @ProverAsm.Commit.X64.Absorb.AbsorbCode.onceClosure (exitOf c.b) (@ProverAsm.Commit.X64.Absorb.AbsorbCode.of_placed (exitOf c.b) (@ProverAsm.Commit.X64.Absorb.CodePlaced.mono (exitOf c.b) _ _ hP (List.subset_append_left _ _)))
  refine ⟨h1, h2, h3, @CommitPlaces.mk (exitOf c.b) _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_, @EvalPlaces.mk (exitOf c.b) _ _ _ _ ?_ ?_ ?_ ?_⟩
  · exact placed_back ⟨_, rfl⟩ (by decide +kernel) L.commit.new (@CommitCode.builderNew (exitOf c.b) hC)
  · exact placed_back ⟨_, rfl⟩ (by decide +kernel) L.commit.standard (@CommitCode.standard (exitOf c.b) hC)
  · exact placed_back ⟨_, rfl⟩ (by decide +kernel) L.commit.finish (@CommitCode.builderFinish (exitOf c.b) hC)
  · exact placed_back ⟨_, rfl⟩ (by decide +kernel) L.commit.grow (@CommitCode.finishGrow (exitOf c.b) hC)
  · exact placed_back ⟨_, rfl⟩ (by decide +kernel) L.commit.once hA
  · exact placed_back ⟨_, rfl⟩ (by decide +kernel) L.commit.sampleVec (@CommitCode.sampleVec (exitOf c.b) hC)
  · exact placed_back ⟨_, rfl⟩ (by decide +kernel) L.commit.growBytes (@CommitCode.finishGrowBytes (exitOf c.b) hC)
  · exact placed_back ⟨_, rfl⟩ (by decide +kernel) hq.par (@CommitCode.evalPar (exitOf c.b) hC)
  · exact placed_back ⟨_, rfl⟩ (by decide +kernel) hq.eval (@CommitCode.eval (exitOf c.b) hC)
  · exact placed_back ⟨_, rfl⟩ (by decide +kernel) hq.packed (@CommitCode.packedEq (exitOf c.b) hC)
  · exact placed_back ⟨_, rfl⟩ (by decide +kernel) hq.fill (@CommitCode.fillEqTable (exitOf c.b) hC)

/-- The facts at the end of the build speak of labels and of memory only. -/
theorem atBuildEnd_exit {b : ProverX64V3Clmul.Shim.Ctx} {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb : BitVec 64} {off : Nat} {sc : Scratches} {msg : List K} {x : ProverAsm.Statement.Input} {W : LeanVM.Prover.Witness} {p w : BitVec 64} {len : Nat}
    {st : MachineState} (h : AtBuildEnd k rt S σ T pool wp tb off sc msg x W p len w st) : @AtBuildEnd (exitOf b) k rt S σ T pool wp tb off sc msg x W p len w st := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine @AtBuildEnd.mk (exitOf b) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h1.trans (mask_addrOf _).symm) h2 h3 h4 ?_ ?_ ?_ h8 h9 h10 h11 h12
  all_goals rwa [mask_inst]

/-- **From a place inside the call, by a run at the host with data at the return address.** -/
theorem next_exit {b : ProverX64V3Clmul.Shim.Ctx} {P : MachineState → Prop} {E C : Nat → Prop} {i : Nat} (ht : ProverX64V3Clmul.DispKit.Trace r) (hbase : b.m0.fsBase = Host.tp) (hoff : ¬ Host.library.entry (retOf b.m0)) (h0 : (r 0).data = b.m0) (hi : NotLeft r i) (h : Eventually (step1 (@Host.exe (exitOf b))) P (r i)) (hC : ∀ j, NotLeft r j → P (r j) → E j ∨ C j) : Next r E i C := by
  have h' := next_of_eventually (E := fun _ ↦ False) ht (by rw [h0]; exact hbase) (by rw [h0]; exact hoff) hi (by rw [h0]; exact h)
  obtain ⟨j, h1, h2, h3⟩ := h'
  exact ⟨j, h1, h2, hC j h2 (h3.resolve_left id)⟩

/-- **The caller's buffer at the end of the build**, in the state `built`, with the names of the pool there: each of its bytes is as at the entry of Prove, and no stage from here on writes it. -/
def BufferKept (c : PacketCall) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (built : MachineData) : Prop :=
  ∀ q, InRange c.b.buf c.b.cap q → built.dmem.get? q = c.b.m0.dmem.get? q ∧
    Untouched (execStack c.b + 8) σ T pool wp sc (ProverAsm.Contract.Layout.traceBlocks built.dmem (frameAt built 536)) built q

/-- **The `ProverData` at 3748 has the plan of its commitment**, for `T` threads and the message `msg`. Open. -/
def BackingAt3748 (c : PacketCall) (r : Nat → MachineState) (T : Nat) (msg : List K) : Prop := ∀ j, NotLeft r j → (r j).pc = Host.addrOf (c.cd + 3748) →
  Deployment.C4.Target.DataBacking (r j).data.dmem (frameAt (r j).data 2192) T c.W.layout.stackLog c.x.rho msg

/-- **C5.08, from the end of the build to the packet**, on each execution of a legal call. -/
theorem buildEnd_to_packet (L : c.Legal) {km ke kp kf : Nat} (hq : EvalPlaces km ke kp kf) (hr : c.Runs e r) {b : Nat} (hb : NotLeft r b) {σ : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {msg : List K} {p w : BitVec 64} {len : Nat}
    (h : AtBuildEnd c.cd c.b.rt (execStack c.b + 8) σ T pool wp c.tb c.off sc msg c.x c.W p len w (r b)) (hbuf : BufferKept c σ T pool wp sc (r b).data) (hback : BackingAt3748 c r T msg) : FromBuild c (failStage (evalParCalls km ke kp kf)) r True b T pool wp sc msg := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := code_exit L hr hq
  have h0 : (r 0).data = c.b.m0 := by rw [hr.start]
  have hlib := hr.library
  have hcell : c.tb + addrOf workerIdDtpoffLabel = c.tb + @addrOf (@instLabelsOfHost (exitOf c.b)) workerIdDtpoffLabel := by rw [mask_inst]
  have hb' := atBuildEnd_exit (b := c.b) h
  have hrate := L.rate.2
  have run := letI : Host := exitOf c.b
    AtBuildEnd.run a1 a2 a3 a4 a5 hlib hcell hrate hb'
  have lab : ∀ l : Label, @Kraken.label! (@instLabelsOfHost (exitOf c.b)) l = Kraken.label! l := fun l ↦ by rw [mask_inst]
  have adr : ∀ n, @Host.addrOf (exitOf c.b) n = Host.addrOf n := fun n ↦ mask_addrOf n
  refine next_exit hr.trace hr.base hr.back h0 hb run fun m hm hs ↦ hs.imp (fun h ↦ ⟨trivial, transcriptStop_unmask h⟩) ?_
  rintro ⟨b1, σ', pv, b2, b3, b4, b5, b6, b7, b8, b9, run⟩
  rw [mask_inst] at b5 b6 b7
  refine ⟨b1.trans (adr _), σ', pv, b2, b3.trans h.logN, b4.trans h.rate, b5, b6, b7, ?_⟩
  have cstop : ∀ {j}, @StageStop (exitOf c.b) (@commitStage (exitOf c.b) (@transformCalls (exitOf c.b) c.kg c.kc) c.cd c.kn c.ks c.kf) (r m) (r j) → True ∧ StageStop (commitStage (transformCalls c.kg c.kc) c.cd c.kn c.ks c.kf) (r m) (r j) := fun h ↦ ⟨trivial, commitStop_unmask h⟩
  refine next_exit hr.trace hr.base hr.back h0 hm run fun t ht hs ↦ hs.imp cstop ?_
  rintro ⟨c1, c2, Sr, Ss, c3, c4, run⟩
  refine ⟨c1.trans (lab _), c2.trans (adr _), ⟨Sr, Ss, c3, c4⟩, ?_⟩
  refine next_exit hr.trace hr.base hr.back h0 ht run fun t' ht' hs ↦ hs.imp cstop ?_
  rintro ⟨d1, run⟩
  refine ⟨⟨d1.1, d1.2.1⟩, next_exit hr.trace hr.base hr.back h0 ht' run fun q hq hs ↦ hs.imp cstop ?_⟩
  rintro ⟨e1, e2, run⟩
  rw [mask_inst] at e2
  refine ⟨e1.trans (adr _), e2, ?_⟩
  have htop : TopologyAt T (r q).data.dmem := by
    obtain ⟨_, _, _, _, _, -, hd, -⟩ := e2
    exact hd.2.2.1.1.1
  have ostop : ∀ {j}, @StopIf (exitOf c.b) (@oodCallStage (exitOf c.b) c.kh c.kv (@SubSite.stage (exitOf c.b) mleEvalParLabel (@failStage (exitOf c.b) (@evalParCalls (exitOf c.b) km ke kp kf)))) (FewThreads T) (r q) (r j) →
      True ∧ StopIf (oodCallStage c.kh c.kv (SubSite.stage mleEvalParLabel (failStage (evalParCalls km ke kp kf)))) (∀ n, TopologyAt n (r q).data.dmem → FewThreads n) (r q) (r j) := fun h ↦
    ⟨trivial, h.imp oodStop_unmask fun h ↦ ⟨fun hf ↦ h.1 (hf T htop), by have h2 := h.2; rw [mask_inst] at h2; exact h2⟩⟩
  refine next_exit hr.trace hr.base hr.back h0 hq run fun a ha hs ↦ hs.imp ostop ?_
  rintro ⟨f1, f2, run⟩
  rw [mask_inst] at f2
  rw [h.logN] at run
  refine ⟨f1.trans (adr _), f2, next_exit hr.trace hr.base hr.back h0 ha run fun s hs' hs ↦ hs.imp ostop ?_⟩
  rintro ⟨g1, g2, g3, run⟩
  refine ⟨g1.trans (lab _), g2.trans (adr _), g3, next_exit hr.trace hr.base hr.back h0 hs' run fun s' hs'' hs ↦ hs.imp ostop ?_⟩
  rintro ⟨i1, run⟩
  refine ⟨⟨i1.1, i1.2.1⟩, i1.2.2, next_exit hr.trace hr.base hr.back h0 hs'' run fun v hv hs ↦ hs.imp ostop ?_⟩
  rintro ⟨j1, j2, j3, j4, Se, σe, lines, j5, j6, run⟩
  rw [mask_inst] at j6
  refine ⟨j1.trans (lab _), j2.trans (adr _), j3, j4, Se, σe, lines, j5, j6, next_exit hr.trace hr.base hr.back h0 hv run fun v' hv' hs ↦ hs.imp ostop ?_⟩
  rintro ⟨k1, run⟩
  have k2 := k1.2.2
  rw [mask_inst] at k2
  refine ⟨⟨k1.1, k1.2.1⟩, k2, next_exit hr.trace hr.base hr.back h0 hv' run fun z hz hs ↦ hs.imp ostop ?_⟩
  rintro ⟨l1, l2, l3, l4, l5, l6⟩
  rw [mask_inst] at l2
  have hk := b8.trans l5
  have fa : ∀ {m m' : MachineData}, rspOf m' = rspOf m → ∀ o, frameAt m' o = frameAt m o := fun h o ↦ by unfold frameAt; rw [h]
  refine {
    pc := l1.trans (adr _)
    stop := l2
    words := l3
    data := l4
    rsp := hk.1
    rbp := ?_
    kept := fun o ho i hi ↦ by rw [fa hk.1]; exact hk.2 o ho i hi
    buffer := fun q hq ↦ (untouched_commit (hbuf q hq).2 b9.1 b9.2 b8.1 h.ready h.start.start.frame h.start.lend b7 l2).trans (hbuf q hq).1
    backing := by rw [b3.trans h.logN, b4.trans h.rate]; exact hback z hz (l1.trans (adr _)) }
  have hw : WordAt (r m).data.dmem (frameAt (r m).data 1696) 8 (frameWord (r m).data 1696) := ⟨b7.frame.2.2.1.shift (o := 1696) (n' := 8) (by decide), rfl⟩
  rw [l6, fa l5.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show frameWord (r m).data 1696 < 2 ^ 64 from Nat.lt_of_lt_of_le (ProverAsm.Layout.X64.Build.wordOf_lt _ _ 8) (by decide))]
  exact hw.of_agree fun i hi ↦ l5.2 1696 (by decide) i hi

end

#guard_axioms stageStop_unmask
#guard_axioms buildEnd_to_packet

end Deployment.C5.Target
