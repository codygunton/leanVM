import ProverX64V3Clmul.Shim.ProveJoin.EachCommitTarget
import ProverAsm.Contract.Prove.Handoff.RetainedNamed
import ProverAsm.Contract.Prove.Handoff.RetainedCold
import ProverX64V3Clmul.Runtime.FirstArrival
import ProverX64V3Clmul.Runtime.Threads.Start.TextOff
import ProverX64V3Clmul.Shim.ExecuteJoin.FirstReturn
import ProverX64V3Clmul.Execute.ExecOnce.CallBuffer
import ProverX64V3Clmul.Execute.ExecOnce.CallPool
import ProverX64V3Clmul.Execute.ExecOnce.PublicationEnds
import ProverAsm.Contract.Prove.Handoff.BufferBuild
import ProverAsm.Heavy

/-!
# C5.08 from the entry to the end of the build, on each execution (x86-64)

- **`start_to_buildEnd`**: an execution of a legal call that is at the start of the build (118) inside the call comes to the end of the build (2656), or to a named stop of the build (`FrontEnd.build`), or, where the build sets the pool up, to an end of this setup (`PoolOwn`);
- **`front_named`**: an execution that comes to no start of the build has a named end, or one of the open ways: a failed `start`, a listed stop after the call of `cpu::prove`, or random bytes that are asked for again for ever;
- **`BuildEntry.buffer`**: at the end of the build the caller's buffer is as at the entry, and no stage from there on writes it.
- **`BuildEntry.pool`**: there the count of the threads and the pool, once set at the entry, are those of the entry;
- **`packetReturn_of_open`**: `PacketReturn`, that is C5.08, from the pieces that have no proof (`PacketOpen`). With `buildEnd_to_packet` nothing else is open.

The runs are taken at the host with data at the return address of the call (`exitOf`), as in `EachCommitTarget.lean`. The execution there is `r` up to the place where it leaves the call, and it stands still from there on (`haltAt`).
-/

namespace Deployment.C5.Target

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Closed (NotLeft anyAnswer)
open ProverAsm.Statement.EachRun
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Commit.X64.Keep ProverAsm.Commit.X64.Ood ProverAsm.Commit.X64.Ood.Entry
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Witness.X64.Tramp.Run (runCalls)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Model.End (HeapBlock ReplayFacts)
open ProverAsm.Model.Orch (Blocks)
open ProverX64V3Clmul.DispKit (Trace PoolOwn TopoOwn OrOff setupsEnd_own Runs haltAt haltAt_places haltAt_zero Halted)
open ProverX64V3Clmul.Mle.EvalPar (evalParCalls)

/-! ## The named stops of the build at the masked host -/

section
variable [H : Host] {N : Nat → Prop} [DecidablePred N]

private theorem refusedExit_mask : @Cut.RefusedExit (H.mask N) = @Cut.RefusedExit H := by
  funext st
  unfold Cut.RefusedExit
  rw [vecExit_mask]
  unfold ProverAsm.Runtime.BoxExit
  rw [mask_inst]
  rfl

private theorem vecExit_unmask {st : MachineState} (h : @VecExit (H.mask N) st) : VecExit st := by rwa [vecExit_mask] at h

private theorem rustAlloc_unmask {ka : Nat} {e : Int64} {s t : MachineState} (h : @Stage.FailedIn (H.mask N) (@rustAllocStage (H.mask N) ka e) s t) : (rustAllocStage ka e).FailedIn s t := by
  obtain ⟨d, hd, c, r, h1, h2, h3, h4, h5, -, h6⟩ := h
  have hm : d ∈ (rustAllocStage ka e).libs := by
    simpa only [rustAllocStage, mask_addrOf] using hd
  refine ⟨d, hm, c, r, callsAt_unmask h1, reaches_unmask h2, h3, h4, h5, ?_, reaches_unmask h6⟩
  simp only [rustAllocStage, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> trivial

private theorem fg_unmask {kf : Nat} {s t : MachineState} (h : @StageStop (H.mask N) (@fgStage (H.mask N) kf (@VecExit (H.mask N))) s t) : StageStop (fgStage kf VecExit) s t := by
  have e : @fgStage (H.mask N) kf (@VecExit (H.mask N)) = fgStage kf VecExit := by
    unfold fgStage
    simp only [mask_addrOf, vecExit_mask]
  rw [e] at h
  refine stageStop_unmask (fun c hc ↦ ⟨hc, ?_⟩) (fun _ h ↦ absurd h List.not_mem_nil) rfl rfl h
  simp only [fgStage, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

private theorem bl_unmask {e : Int64} {s t : MachineState} (h : @StageStop (H.mask N) (@blStage (H.mask N) e) s t) : StageStop (blStage e) s t := by
  have e' : @blStage (H.mask N) e = blStage e := by
    unfold blStage
    rw [vecExit_mask]
  rw [e'] at h
  refine stageStop_unmask (fun c hc ↦ ⟨hc, ?_⟩) (fun _ h ↦ absurd h List.not_mem_nil) rfl rfl h
  simp only [blStage, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

private theorem calloc_unmask {e : Int64} {s t : MachineState} (h : @StageStop (H.mask N) (@callocStage (H.mask N) e) s t) : StageStop (callocStage e) s t := by
  have e' : @callocStage (H.mask N) e = callocStage e := by
    unfold callocStage
    rw [vecExit_mask]
  rw [e'] at h
  refine stageStop_unmask (fun c hc ↦ ⟨hc, ?_⟩) (fun _ h ↦ absurd h List.not_mem_nil) rfl rfl h
  obtain rfl := List.mem_singleton.1 hc
  rfl

/-- A stop of the stage of a code's own calls at the masked host is one at the first host, for any code that calls no function of `dtorFns`. -/
private theorem stageOf_unmask {F : List Directive} {k lo hi : Nat} {s0 st : MachineState} (h : @StageStop (H.mask N) (@Cut.stageOf (H.mask N) F k lo hi) s0 st) (hd : Cut.dtorsOf F lo hi = []) : StageStop (Cut.stageOf F k lo hi) s0 st := by
  have e : (@Cut.stageOf (H.mask N) F k lo hi).libs = (Cut.stageOf F k lo hi).libs := by
    simp only [Cut.stageOf, Cut.allocsOf, Cut.sitesOf, mask_addrOf]
    rw [refusedExit_mask]
  refine stageStop_unmask (fun c hc ↦ ⟨e ▸ hc, ?_⟩) (fun d hd ↦ ?_) rfl hd h
  · obtain ⟨_, -, hc⟩ := List.mem_filterMap.1 hc
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hc
    rfl
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hd
    exact ⟨SubSite.place l ProverX64V3Clmul.Runtime.AllocAbort, List.mem_map.2 ⟨l, hl, rfl⟩, rfl, fun _ _ ⟨h1, h2⟩ ↦ ⟨reaches_unmask h1, by rwa [allocAbort_mask] at h2⟩⟩

/-- **A named stop of `layout_of` at the masked host is one at the first host.** -/
theorem layoutStop_unmask {k : Nat} {s0 st : MachineState} (h : @StageStop (H.mask N) (@layoutStage (H.mask N) k) s0 st) : StageStop (layoutStage k) s0 st := stageOf_unmask h (by decide +kernel)

/-- **A named stop of the build at the masked host is one at the first host.** -/
theorem buildStop_unmask {kR cd ka : Nat} {s0 st : MachineState} (h : @StageStop (H.mask N) (@buildStage (H.mask N) (@runCalls (H.mask N) kR) cd ka) s0 st) : StageStop (buildStage (runCalls kR) cd ka) s0 st := by
  have adr : ∀ n, @Host.addrOf (H.mask N) n = Host.addrOf n := fun n ↦ mask_addrOf n
  cases h with
  | lib mem at_ answered =>
    obtain ⟨c, r, h1, h2, h3, h4, h5, h6, h7⟩ := answered
    rcases List.mem_append.1 mem with hc | hc
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      have h1' := callsAt_unmask h1
      dsimp only [LibSite.c] at h1' h3
      rw [adr] at h1' h3
      exact .lib (buildStage_malloc hd) (vecExit_unmask at_) ⟨c, r, h1', reaches_unmask h2, h3, h4, h5, trivial, reaches_unmask h7⟩
    · obtain rfl := List.mem_singleton.1 hc
      have h1' := callsAt_unmask h1
      dsimp only [LibSite.through] at h1' h3 h6
      rw [adr] at h1' h3 h6
      exact .lib buildStage_rustAlloc (vecExit_unmask at_) ⟨c, r, h1', reaches_unmask h2, h3, h4, h5, rustAlloc_unmask h6, reaches_unmask h7⟩
  | sub mem call entry ends =>
    rw [mask_inst] at entry
    rcases List.mem_append.1 mem with hd | hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · obtain ⟨kf, h1, h2⟩ := ends
        exact .sub ProverAsm.Layout.X64.Build.reserveSub_mem (reaches_unmask call) entry ⟨kf, placed_unmask (by decide +kernel) h1, fg_unmask h2⟩
      · exact ends.elim
      · obtain ⟨e, h1⟩ := ends
        exact .sub ProverAsm.Layout.X64.Build.blockLanesSub_mem (reaches_unmask call) entry ⟨e, bl_unmask h1⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hd
      obtain ⟨e, h1⟩ := ends
      exact .sub (buildStage_padding hv) (reaches_unmask call) entry ⟨e, calloc_unmask h1⟩
  | claim mem arrives at_ run null =>
    obtain rfl := List.mem_singleton.1 mem
    have e : @runCalls (H.mask N) kR = runCalls kR := by
      unfold runCalls
      simp only [mask_addrOf, vecExit_mask]
    dsimp only [runDisp] at at_ null
    rw [e] at null
    rw [adr] at at_
    exact .claim buildStage_run (reaches_unmask arrives) at_ (reaches_unmask run) (claimNull_unmask null)
  | record mem => exact absurd mem List.not_mem_nil

end

/-! ## The start of the build -/

section
variable [H : Host]

/-- **The start of the build (118) in a call of Prove from `b`**, in the state `st`, for the execution `ex` of the input: what the build asks there (`Entry`, `BuildRest`, the program's powers), with the runtime at `σ`, the ready state's memory `M'` and the arguments `a`;
what is known at the call of `cpu::prove` before it (`CallKnown`), where the output's buffer is as at the entry; and what the run from that call has kept (`BuildStartFrom`). -/
def BuildEntry (b : ProverX64V3Clmul.Shim.Ctx) (x : ProverAsm.Statement.Input) (R M : BitVec 64 → Prop) (t : Option ProverX64V3Clmul.Hints.GPowHdr) (tb : BitVec 64) (off cd : Nat) (ex : Execution x.prog) (σ : RtState) (M' : BitVec 64 → Prop) (a : BuildArgs) (st : MachineState) : Prop :=
  ∃ (pi : BitVec 64) (Rp : ReplayFacts x.prog x.input ex) (hold : List (BitVec 64 × Nat)) (σ0 : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData),
    st.pc = Host.addrOf (cd + 118) ∧ ProverAsm.Contract.Prove.Handoff.Entry b.rt (execStack b + 8) σ tb off x pi ex.memory Rp.steps hold a st.data ∧ BuildRest (execStack b + 8) σ tb off a st.data ∧ ProgramPowersAt σ st.data.dmem ∧
    CallKnown b tb off x R M t σ0 program bl ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ∧ b.SameBuf b.m0 m ∧
    ∃ (e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit)) (ks : Blocks) (ebl kbl : List HeapBlock) (σL : RtState) (d : MachineData) (HL : BitVec 64 → Prop),
      BuildStartFrom b tb off program bl e ks ebl kbl x.rho σ0 (callMem tb M t m.dmem) m σL d σ HL a M' st.data

/-- **The output's buffer at the end of the build** (`built`), from its start at `st`. -/
theorem BuildEntry.buffer {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M M' : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {tb cell : BitVec 64} {off cd k : Nat} {ex : Execution x.prog} {σ : RtState} {a : BuildArgs} {st : MachineState}
    (h : BuildEntry b x R M t tb off cd ex σ M' a st) (I : LegalCall b x R tb cell off M t) {σ' : RtState} {T : Nat} {pool wp p w : BitVec 64} {sc : Scratches} {msg : List K} {W : LeanVM.Prover.Witness} {len : Nat} {built : MachineState}
    (hE : AtBuildEnd k b.rt (execStack b + 8) σ' T pool wp tb off sc msg x W p len w built) (hK : KeptTo (execStack b + 8) σ M' tb off a st.data σ' T pool wp sc built.data) :
    ∀ q, InRange b.buf b.cap q → built.data.dmem.get? q = b.m0.dmem.get? q ∧ Untouched (execStack b + 8) σ' T pool wp sc (ProverAsm.Contract.Layout.traceBlocks built.data.dmem (frameAt built.data 536)) built.data q := by
  intro q hq
  obtain ⟨_, _, _, σ0, _, _, m, -, F, -, -, hC, hsame, _, _, _, _, _, _, _, hfrom⟩ := h
  obtain ⟨_, h1, h2, h3⟩ := hfrom.memory
  obtain ⟨c1, c2, c3, c4⟩ := hC.buffer hq
  have hcap : b.cap ≠ 0 := fun h0 ↦ by rw [h0] at hq; exact Nat.not_lt_zero _ hq
  have hmap : (m.dmem.get? q).isSome := by
    rw [hsame q hq]
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_offset hq
    exact (I.hyp.output.2.2.2.2 hcap).2.2.1 i (by rw [Nat.one_mul]; exact hi)
  have hbs := hE.start.lend.live
  obtain ⟨e1, e2⟩ := untouched_build h1 h2 h3 hmap c1 c2 c3 c4 (fun p hp ↦ .inl (.inr hp)) F.frame F.stackOffLive (Nat.le_add_left _ _) F.runtime.1.1 hK.retained hK.stays hK.rsp fun b hb ↦ ⟨hK.freed b hb, hbs b hb⟩
  exact ⟨e1.trans (hsame q hq), e2⟩

/-- **The pool at the end of the build** (`built`), from its start at `st`, against Prove's entry. -/
theorem BuildEntry.pool {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M M' : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {tb cell : BitVec 64} {off cd : Nat} {ex : Execution x.prog} {σ : RtState} {a : BuildArgs} {st : MachineState}
    (h : BuildEntry b x R M t tb off cd ex σ M' a st) (I : LegalCall b x R tb cell off M t) {σ' : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {built : MachineState}
    (hr : PoolReady σ' T pool wp (tb + addrOf workerIdDtpoffLabel) sc built.data.dmem) (hp : PoolFrom σ st.data.dmem σ' T pool wp) :
    (∀ T0, TopologyAt T0 b.m0.dmem → T = T0) ∧ (¬ PoolUninit b.m0.dmem → SameThreads b.σ₀ σ') ∧
      (T = 1 ∨ 2 ≤ T ∧ PoolAt pool wp T built.data.dmem ∧ (PoolUninit b.m0.dmem → ∀ i, 0 < i → i < T → b.σ₀.tls i = 0 ∧ σ'.tls i ≠ 0) ∧ (¬ PoolUninit b.m0.dmem → PoolAt pool wp T b.m0.dmem)) := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, hC, -, _, _, _, _, _, _, _, hfrom⟩ := h
  have hp := hC.pool hfrom.args I.ready.toReadyState hp
  refine ⟨hp.1, fun hu ↦ (hp.2 hu).1, ?_⟩
  obtain ⟨_, _, -, -, -, -, h1⟩ := id hr.1.1
  by_cases h2 : 2 ≤ T
  swap
  · exact .inl (by omega)
  refine .inr ⟨h2, (hr.1.2.1 h2).pool, fun hu i h0 hi ↦ ⟨?_, (hr.2.2.2.1 h2).2.1 i h0 hi⟩, fun hu ↦ ?_⟩
  all_goals rcases I.ready.pool with hc | ⟨T', p', wp', sc', -, -, hw, -, -⟩
  · exact hc.threads i h0
  · obtain rfl := hp.1 _ hw.1.1
    exact absurd hu (PoolWords.of_ready hw h2).not_uninit
  · exact absurd hc.once hu
  · obtain rfl := hp.1 _ hw.1.1
    obtain ⟨rfl, rfl⟩ := ((hp.2 hu).2 h2).eq hw h2
    exact (hw.1.2.1 h2).pool

/-- **The place `s` of `r` is the start of the build (118)**, inside the call, with the facts of `BuildEntry`. They are at the host with data at the return address. -/
def StartPlace (c : PacketCall) (r : Nat → MachineState) (s : Nat) (σ : RtState) (M : BitVec 64 → Prop) (a : BuildArgs) : Prop :=
  NotLeft r s ∧ @BuildEntry (exitOf c.b) c.b c.x c.R c.M c.t c.tb c.off c.cd c.ex σ M a (r s)

/-- The end of the build at a place of `r`, with its names in being; the caller's buffer there is as at the entry, and no stage from there on writes it; and the pool there is that of the entry, if it had one (`PoolOf`). -/
def EndPlace (c : PacketCall) (r : Nat → MachineState) (b : Nat) : Prop :=
  ∃ σ T pool wp sc msg p len w, AtBuildEnd c.cd c.b.rt (execStack c.b + 8) σ T pool wp c.tb c.off sc msg c.x c.W p len w (r b) ∧ BufferKept c σ T pool wp sc (r b).data ∧ PoolOf c σ T pool wp (r b)

/-- **`r` up to the place where it leaves the call**, and it stands still from there on. -/
noncomputable abbrev inCall (c : PacketCall) (r : Nat → MachineState) : Nat → MachineState := haltAt (· ∈ [retOf c.b.m0]) r

/-- An end of the front, at or after the place `i` and inside the call. -/
def EndFromPlace (c : PacketCall) (e : BitVec 64) (r : Nat → MachineState) (i : Nat) : Prop := ∃ j, i ≤ j ∧ NotLeft r j ∧ FrontEnd c.b c.cd c.ka c.kR c.kl e r j

/-- **What an execution `u` of the call `c` came to before the start of the build**, at the host with data at the return address (`PublicationEnds`), or it asks for random bytes for ever. -/
def FrontWay (c : PacketCall) (kp : Nat) (e : BitVec 64) (u : Nat → MachineState) : Prop :=
  letI : Host := exitOf c.b
  PublicationEnds u Unit PagesOf (ProverX64V3Clmul.DispKit.TopoOwn u c.b.rt c.tb) (PoolOwn u c.b.rt c.tb c.off) (LayoutStop u c.b.rt (execStack c.b) c.cd) kp c.cd c.b c.tb c.off c.R c.M c.t (PoolStartAt u c.b c.cd c.tb c.off c.x) c.x ∨
    ∃ k, ProverX64V3Clmul.Shim.StartK.StartEndlessAt c.b e u k

/-- **`start` failed in the execution `u` of the call `c`**, at the host with data at the return address: Prove returned with status 4 before its call of `cpu::prove`; or `u` is at its first failed allocation, before this call and before a return of Prove. -/
def StartStops (c : PacketCall) (u : Nat → MachineState) : Prop :=
  letI : Host := exitOf c.b
  (∃ i n, i ≤ n ∧ StartReturned ProverAsm.Model.End.Repr.shimRepr c.b c.tb c.x (u i) ∧ EarlyBack (Block := Unit) noRun c.b c.tb c.off c.M c.x (u n) ∧ ProverAsm.Statement.status (u n).data = 4) ∨
    ∃ n, ProverX64V3Clmul.Runtime.AllocAbort (u n) ∧ (∀ j < n, ¬ ProverX64V3Clmul.Runtime.AllocAbort (u j)) ∧ ProverX64V3Clmul.DispKit.NoneYet (LeftStart u Unit c.b c.tb c.off c.R c.M c.t c.x) n

/-- **The publication failed in the execution `u` of the call `c`**, at the host with data at the return address: after the call of `cpu::prove` at the place `k`, `u` is at its first listed stop (`ListedStop`: a failed allocation, or an end of a setup that `u` calls), and the call had no result up to there. -/
def ExecuteStops (c : PacketCall) (kp : Nat) (u : Nat → MachineState) : Prop :=
  letI : Host := exitOf c.b
  ∃ i k n σ program bl m, CallPlace u c.b c.tb c.off c.R c.M c.t c.x i k σ program bl m ∧ k ≤ n ∧ ListedStop (TopoOwn u c.b.rt c.tb) (PoolOwn u c.b.rt c.tb c.off) c.b c.tb c.off (u n) ∧
    CleanTo u (TopoOwn u c.b.rt c.tb) (PoolOwn u c.b.rt c.tb c.off) c.b c.tb c.off k n ∧ ProverX64V3Clmul.DispKit.NoneYet (ResultAt u Unit PagesOf kp c.cd c.b c.tb c.off (callMem c.tb c.M c.t m.dmem) c.x σ program bl m k false) n

/-- **`r` comes to no start of the build**, and no request of it for random bytes was refused or has no answer. -/
def NoBuild (c : PacketCall) (e : BitVec 64) (r : Nat → MachineState) : Prop :=
  (∀ s σ M a, ¬ StartPlace c r s σ M a) ∧
    ∀ i, ¬ @ProverX64V3Clmul.Shim.StartK.StartRefusedAt (exitOf c.b) c.b anyAnswer e (inCall c r) i ∧ ¬ @ProverX64V3Clmul.Shim.StartK.StartBlockedAt (exitOf c.b) c.b (inCall c r) i

/-- **What is open of C5.08, for an execution `r` of the call `c`.** In the first three `r` comes to no start of the build (`NoBuild`), and must have a named end.

- `start`: a failed `start` (`StartStops`). Open is the cause: that a request for memory inside the call was refused;
- `execute`: a listed stop after the call of `cpu::prove` (`ExecuteStops`). Open are the cause of a failed allocation in `execute_with`, and that `r` itself has an end of a setup;
- `again`: `start` asks for random bytes again for ever. `StartEndlessAt` says only that there is always one more answer that asks again;
- `setup`: for a build that finds no pool and has two threads or more, and an end of the pool's setup, which the build calls: `r` comes from the start to a named stop, or to the end of the build. The end may be one of a call that came back (`OwnEnd.other`), so it alone is no named stop;
- `backing`: `transform` gives the plan of the commitment, but the commitment's end does not carry it. -/
structure PacketOpen (c : PacketCall) (e : BitVec 64) (r : Nat → MachineState) : Prop where
  start : NoBuild c e r → StartStops c (inCall c r) → EndFromPlace c e r 0
  execute : ∀ kp, NoBuild c e r → ExecuteStops c kp (inCall c r) → EndFromPlace c e r 0
  again : ∀ k, NoBuild c e r → @ProverX64V3Clmul.Shim.StartK.StartEndlessAt (exitOf c.b) c.b e (inCall c r) k → EndFromPlace c e r 0
  setup : ∀ s σ M a j, StartPlace c r s σ M a → PoolUninit (r s).data.dmem ∧ (∃ T, 2 ≤ T ∧ TopologyAt T (r s).data.dmem) → s ≤ j → NotLeft r j →
    @PoolOwn (exitOf c.b) (inCall c r) c.b.rt c.tb c.off (r j) → Next r (fun j ↦ FrontEnd c.b c.cd c.ka c.kR c.kl e r j) s (EndPlace c r)
  backing : ∀ b σ T pool wp sc msg p len w, NotLeft r b → AtBuildEnd c.cd c.b.rt (execStack c.b + 8) σ T pool wp c.tb c.off sc msg c.x c.W p len w (r b) → BackingAt3748 c r T msg

/-- The facts at the end of the build, back at the first host. -/
theorem atBuildEnd_unmask {b : ProverX64V3Clmul.Shim.Ctx} {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb : BitVec 64} {off : Nat} {sc : Scratches} {msg : List K} {x : ProverAsm.Statement.Input} {W : LeanVM.Prover.Witness} {p w : BitVec 64} {len : Nat}
    {st : MachineState} (h : @AtBuildEnd (exitOf b) k rt S σ T pool wp tb off sc msg x W p len w st) : AtBuildEnd k rt S σ T pool wp tb off sc msg x W p len w st := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  rw [mask_inst] at h5 h6 h7
  exact ⟨h1.trans (mask_addrOf _), h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

variable {c : PacketCall} {e : BitVec 64} {r : Nat → MachineState} {km ke kp kf : Nat}

private theorem placed_exit (hr : c.Runs e r) {f : String × Program} (hf : f ∈ ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMain) {k : Nat} (h : Placed f.2 k) : @Placed (exitOf c.b) f.2 k :=
  h.mask fun i hi _ hb ↦ hr.outside f hf k h i hi (List.mem_singleton.1 hb).symm

private theorem content_exit {b : ProverX64V3Clmul.Shim.Ctx} {σ : RtState} {d : DataMem} (h : ProverX64V3Clmul.Shim.StaticsContent σ d) : @ProverX64V3Clmul.Shim.StaticsContent (exitOf b) σ d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k hk ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [mask_inst]; exact h1
  · rw [mask_inst]; exact h2
  · rw [mask_inst]; exact h3
  · rw [mask_inst]; exact h4
  · rw [mask_inst]; exact h5
  · rw [mask_inst]; exact h6
  · rw [mask_inst]; exact h7
  · have h := h8 k (placed_unmask (by decide +kernel) hk)
    unfold ProverX64V3Clmul.Shim.DecodeOp.TableAt ProverX64V3Clmul.Shim.DecodeOp.tab at h ⊢
    simp only [mask_addrOf]
    rw [mask_inst]
    exact h
  · rw [mask_inst]; exact h9
  · rw [mask_inst]; exact h10
  · rw [mask_inst]; exact h11
  · rw [mask_inst]; exact h12

/-- The entry's state without the runtime: the same. -/
private theorem entryBase_exit {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} (h : ProverX64V3Clmul.Shim.EntryBase b x R) : @ProverX64V3Clmul.Shim.EntryBase (exitOf b) b x R := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  refine @ProverX64V3Clmul.Shim.EntryBase.mk (exitOf b) _ _ _ h1 h2 h3 h4 h5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h15 ?_ ?_
  · unfold ProverX64V3Clmul.Shim.JumpTableAt at h6 ⊢
    simp only [mask_addrOf]
    rw [mask_inst]
    exact h6
  · rw [mask_inst]; exact h7
  · rw [mask_inst]; exact h8
  · rw [mask_inst]; exact h9
  · rw [mask_inst]; exact h10
  · rw [mask_inst]; exact h11
  · rw [mask_inst]; exact h12
  · rw [mask_inst]; exact h13
  · rw [mask_inst]; exact h14
  · rw [mask_inst]; exact h16
  · rw [mask_inst]; exact h17

/-- The data that `start` reads speaks of labels, of memory and of the placed code only. -/
private theorem statics_exit {b : ProverX64V3Clmul.Shim.Ctx} {σ : RtState} {d : DataMem} {stk : BitVec 64 × Nat} {objs : List (BitVec 64 × Nat)} (h : ProverX64V3Clmul.Shim.StartStatics σ d stk objs) : @ProverX64V3Clmul.Shim.StartStatics (exitOf b) σ d stk objs := by
  obtain ⟨h1, gb, h2, h3, h4⟩ := h
  refine ⟨content_exit h1, gb, fun d' hd ↦ content_exit (h2 d' ?_), ?_, ?_⟩
  · rwa [mask_inst] at hd
  all_goals rw [mask_inst]; assumption

/-- **A legal call is one at the host with data at the return address.** -/
theorem legalCall_exit {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} (I : LegalCall b x R tb cell off M t) :
    @LegalCall (exitOf b) b x R tb cell off M t := by
  obtain ⟨⟨a1, a2, a3⟩, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12⟩ := I
  refine @LegalCall.mk (exitOf b) _ _ _ _ _ _ _ _ (@ProverX64V3Clmul.Shim.EntryHyp.mk (exitOf b) _ _ _ (entryBase_exit a1) ?_ (statics_exit a3)) ?_ i3 ?_ ?_ i6 ?_ i8 ?_ ?_ i11 i12
  all_goals rwa [mask_inst]

/-- What the stages from here on leave alone speaks of labels and of memory only. -/
private theorem untouched_unmask {S T : Nat} {σ : RtState} {pool wp : BitVec 64} {sc : Scratches} {freed : List (BitVec 64 × Nat)} {m : MachineData} {q : BitVec 64} {N : Nat → Prop} [DecidablePred N]
    (h : @Untouched (H.mask N) S σ T pool wp sc freed m q) : Untouched S σ T pool wp sc freed m q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, ?_, h4, h5⟩
  unfold PoolOff at h3 ⊢
  rwa [mask_inst] at h3

/-- The end of the build back at the first host, with the buffer. -/
private theorem endPlace_of {s j : Nat} {σ σ' : RtState} {M : BitVec 64 → Prop} {a : BuildArgs} {T : Nat} {pool wp p w : BitVec 64} {sc : Scratches} {msg : List K} {len : Nat} (hB : @BuildEntry (exitOf c.b) c.b c.x c.R c.M c.t c.tb c.off c.cd c.ex σ M a (r s))
    (I : @LegalCall (exitOf c.b) c.b c.x c.R c.tb (c.tb + addrOf workerIdDtpoffLabel) c.off c.M c.t) (hE : @AtBuildEnd (exitOf c.b) c.cd c.b.rt (execStack c.b + 8) σ' T pool wp c.tb c.off sc msg c.x c.W p len w (r j))
    (hK : @KeptTo (exitOf c.b) (execStack c.b + 8) σ M c.tb c.off a (r s).data σ' T pool wp sc (r j).data) : EndPlace c r j := by
  have hU := letI : Host := exitOf c.b
    hB.buffer I hE hK
  have hP := letI : Host := exitOf c.b
    hB.pool I hE.ready hK.pool
  rw [mask_inst] at hP
  exact ⟨σ', T, pool, wp, sc, msg, p, len, w, atBuildEnd_unmask hE, fun q hq ↦ ⟨(hU q hq).1, untouched_unmask (hU q hq).2⟩, hP⟩

/-- **From the start of the build to its end**: each stop is a named one of the build, or an end of the pool's setup, if the build found no pool and has two threads or more. -/
theorem start_to_buildEnd (L : c.Legal) (hq : EvalPlaces km ke kp kf) (hr : c.Runs e r) {s : Nat} {σ : RtState} {M : BitVec 64 → Prop} {a : BuildArgs} (h : StartPlace c r s σ M a) :
    Next r (fun j ↦ FrontEnd c.b c.cd c.ka c.kR c.kl e r j ∨ (PoolUninit (r s).data.dmem ∧ ∃ T, 2 ≤ T ∧ TopologyAt T (r s).data.dmem) ∧ @PoolOwn (exitOf c.b) (inCall c r) c.b.rt c.tb c.off (r j)) s (EndPlace c r) := by
  obtain ⟨hs, hB⟩ := h
  have hB' := hB
  obtain ⟨_, _, _, _, _, _, _, h118, F, hR, hpow, -, -, _, _, _, _, _, _, _, hfrom⟩ := hB'
  obtain ⟨_, hfrom, -, -⟩ := letI : Host := exitOf c.b
    hfrom.memory
  have I := legalCall_exit L.call
  obtain ⟨a1, a2, a3, -, -⟩ := code_exit L hr hq
  have h0 : (r 0).data = c.b.m0 := by rw [hr.start]
  have B := hr.library
  have hka := placed_exit hr (f := (ProverX64V3Clmul.Isa.RustcRustAlloc.entryLabel, _)) (List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 4) rfl, List.mem_of_getElem? (i := 42) rfl⟩)) L.alloc
  have hkR := placed_exit hr (f := (ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.entryLabel, _)) (List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 6) rfl, List.mem_of_getElem? (i := 43) rfl⟩)) L.blocks
  have hclaim : @NoWrap (@addrOf (@instLabelsOfHost (exitOf c.b)) claimOnceVtableLabel) (vtableCallMut + 8) := by rw [mask_inst]; exact L.link.claim
  have hW := L.witness
  have hst : r s = ⟨(r s).data, @Host.addrOf (exitOf c.b) (c.cd + 118)⟩ := by rw [← h118]
  have ht : @Trace (exitOf c.b) (inCall c r) := hr.trace.haltAt fun _ ha ↦ List.mem_singleton.1 ha ▸ hr.back
  have hub : (inCall c r 0).data.fsBase = @Host.tp (exitOf c.b) := by
    show (haltAt _ r 0).data.fsBase = _
    rw [haltAt_zero, h0]
    exact hr.base
  have run := letI : Host := exitOf c.b
    have hC := ColdLibsDf.of_contracts B.contracts B.df (by have := B.build; show c.b.rt.budget + 124488 ≤ c.b.S - 3968 + 8; omega) B.worker
    show Eventually (step1 Host.exe) (fun st ↦ (StageStop (buildStage (runCalls c.kR) c.cd c.ka) ⟨(r s).data, Host.addrOf (c.cd + 118)⟩ st ∨
        (PoolUninit (r s).data.dmem ∧ ∃ T, 2 ≤ T ∧ TopologyAt T (r s).data.dmem) ∧ OrOff (PoolOwn (inCall c r) c.b.rt c.tb c.off) (inCall c r) st) ∨
      st.pc = Host.addrOf (c.cd + 2656) ∧ ∃ cut, RetainedCut c.b.rt (execStack c.b + 8) c.cd σ _ c.tb c.off c.x _ _ a (r s).data cut st) ⟨(r s).data, Host.addrOf (c.cd + 118)⟩ from by
      by_cases hu : PoolUninit (r s).data.dmem ∧ ∃ T, 2 ≤ T ∧ TopologyAt T (r s).data.dmem
      · exact (packets_retained_cold ((setupsEnd_own ht hub B.df).hole B.df (Nat.le_add_right _ 8) (pool_at_build B)) (runCode a1 a2 a3) hka hkR F hC hpow hR hfrom.ready hu).mono fun _ h ↦ h.imp_left fun h ↦ h.imp_right fun ⟨_, _, h⟩ ↦ ⟨hu, h.1⟩
      · exact (packets_retained_named (runCode a1 a2 a3) hka hkR F hC hpow hR hfrom.ready hfrom.safe hu).mono fun _ h ↦ h.imp_left .inl
  rw [← hst] at run
  obtain ⟨j, h1, h2, h3⟩ := next_of_eventually (E := fun _ ↦ False) hr.trace (by rw [h0]; exact hr.base) (by rw [h0]; exact hr.back) hs (by rw [h0]; exact run)
  refine ⟨j, h1, h2, (h3.resolve_left id).imp (fun hj ↦ hj.imp (fun hj ↦ .build h1 (h118.trans (mask_addrOf _)) (buildStop_unmask hj)) fun ⟨hu, hj⟩ ↦ ⟨by rwa [mask_inst] at hu, ?setup⟩) fun ⟨hpc, cut, hcut⟩ ↦ ?built⟩
  case setup =>
    obtain ⟨φ, P⟩ := haltAt_places (· ∈ [retOf c.b.m0]) r
    have own : inCall c r j = r j := (P.at_ j).trans (congrArg r (P.own_off fun l hl hx ↦ h2 l hl (by rw [h0]; exact List.mem_singleton.1 hx)))
    rw [← own] at hj ⊢
    exact letI : Host := exitOf c.b
      hj.on
  case built =>
    obtain ⟨σ', T, pool, wp, sc, msg, p, len, hE, hK⟩ := letI : Host := exitOf c.b
      RetainedCut.atBuildEnd hcut hpc F hR (Nat.le_add_left _ _) hclaim hW
    exact endPlace_of hB I hE hK

/-! ## The join -/

/-- **The start of the build that `call_ends` names is a `StartPlace`**: so in `FrontWay` the case of a published run at 118 is no case of an execution with no start of the build. -/
theorem startPlace_of_built (L : c.Legal) (hr : c.Runs e r) {i k d z P : Nat} {σ0 σL σB : RtState} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {m : MachineData} {y : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow} {es : List ProverAsm.Model.Trace.Emit}
    {HL M : BitVec 64 → Prop} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs}
    (at_ : @CallPlace (exitOf c.b) (inCall c r) c.b c.tb c.off c.R c.M c.t c.x i k σ0 program bl m) (pc : (inCall c r z).pc = @Host.addrOf (exitOf c.b) (c.cd + 118))
    (args : @BuildStartFrom _ (exitOf c.b) Unit c.b c.tb c.off program bl (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ ebl kbl c.x.rho σ0 (@callMem (@instLabelsOfHost (exitOf c.b)) c.tb c.M c.t m.dmem) m σL (inCall c r d).data σB HL a M (inCall c r z).data)
    (known : @BuildKnown (exitOf c.b) c.b c.tb c.off c.x σB pi hold a (inCall c r z).data) : ∃ s, StartPlace c r s σB M a := by
  have h0 : (r 0).data = c.b.m0 := by rw [hr.start]
  obtain ⟨φ, Q⟩ := haltAt_places (· ∈ [retOf c.b.m0]) r
  refine ⟨φ z, fun l hl hx ↦ Q.off z l hl (by rw [hx, h0]; exact List.mem_singleton_self _), ?_⟩
  obtain ⟨ex, Rp, hx, F, R, hpow⟩ := known
  obtain rfl : c.ex = ex := Except.ok.inj (L.halts.symm.trans hx)
  rw [show inCall c r z = r (φ z) from Q.at_ z] at pc args F R hpow
  have hC := letI : Host := exitOf c.b
    at_.known
  have hU := letI : Host := exitOf c.b
    at_.buffer
  exact ⟨pi, Rp, hold, σ0, program, bl, m, pc, F, R, hpow, hC, hU, _, _, ebl, kbl, σL, _, HL, args⟩

/-- **Each execution comes to the start of the build, or has an end before it with no call named, or gets no random bytes.** -/
theorem front_each (L : c.Legal) (hq : EvalPlaces km ke kp kf) (hr : c.Runs e r) :
    (∃ s σ M a, StartPlace c r s σ M a) ∨ (∃ kp, FrontWay c kp e (inCall c r)) ∨
      ∃ i, @ProverX64V3Clmul.Shim.StartK.StartRefusedAt (exitOf c.b) c.b anyAnswer e (inCall c r) i ∨ @ProverX64V3Clmul.Shim.StartK.StartBlockedAt (exitOf c.b) c.b (inCall c r) i := by
  have h0 : (r 0).data = c.b.m0 := by rw [hr.start]
  obtain ⟨a1, a2, a3, -, -⟩ := code_exit L hr hq
  have pick : ∀ {f : String × Program} {k : Nat}, f ∈ ProverAsm.Statement.X64.proverFunctions → Placed f.2 k → @Placed (exitOf c.b) f.2 k := fun hf ↦ placed_exit hr (List.mem_append_left _ hf)
  have hp := pick (f := (ProverX64V3Clmul.Prove.LeanvmProverProve.entryLabel, _)) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 9) rfl, List.mem_of_getElem? (i := 10) rfl⟩) L.shim
  obtain ⟨kp, hkp⟩ := a1 (ProverX64V3Clmul.Prove.CpuProve.entryLabel, _) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 9) rfl, List.mem_of_getElem? (i := 0) rfl⟩)
  obtain ⟨szs, secs, sp, sq, sv, hsec⟩ := L.secs
  have lk : @BuildRunLink (@instLabelsOfHost (exitOf c.b)) := by rw [mask_inst]; exact L.link.toBuildRunLink
  have E : @LayoutSecs (@instLabelsOfHost (exitOf c.b)) szs secs sp sq sv := by rw [mask_inst]; exact hsec
  have hlk : @ExecLink (@instLabelsOfHost (exitOf c.b)) := by rw [mask_inst]; exact L.execLink
  have hxo : @ExecOnlyAt (@instLabelsOfHost (exitOf c.b)) c.b.σ₀ c.tb (ProverX64V3Clmul.Shim.frameSize + c.b.S) 1 c.R c.b.buf c.b.cap c.b.m0 := by rw [mask_inst]; exact L.execOnly
  have hT0 : @addrOf (@instLabelsOfHost (exitOf c.b)) ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0 := by rw [mask_inst]; exact L.tables
  have hoff : ∀ q, c.M q → ¬ InRegions (@Image.readOnly (@instLabelsOfHost (exitOf c.b)) ProverX64V3Clmul.Execute.ExecOnce.execOnly) q := by rw [mask_inst]; exact L.keptOff
  have hmask : @ProverAsm.Runtime.Hrk.PathMaskAt (@instLabelsOfHost (exitOf c.b)) c.b.m0.dmem := by rw [mask_inst]; exact L.mask
  have I := legalCall_exit L.call
  have cellEq : c.tb + addrOf workerIdDtpoffLabel = c.tb + @addrOf (@instLabelsOfHost (exitOf c.b)) workerIdDtpoffLabel := by rw [mask_inst]
  have hu : @Trace (exitOf c.b) (inCall c r) := hr.trace.haltAt fun _ ha ↦ List.mem_singleton.1 ha ▸ hr.back
  have hub : (inCall c r 0).data.fsBase = @Host.tp (exitOf c.b) := by
    show (haltAt _ r 0).data.fsBase = _
    rw [haltAt_zero, h0]
    exact hr.base
  have hu0 : inCall c r 0 = ⟨c.b.m0, @Host.addrOf (exitOf c.b) c.b.k⟩ := by
    show haltAt _ r 0 = _
    rw [haltAt_zero, hr.start, mask_addrOf]
  have hH : @ProverAsm.Runtime.Hrk.HrkCallsOn (exitOf c.b) (inCall c r) c.b.rt c.b.rt.budget e anyAnswer := by
    obtain ⟨R0, R1, R2, R3, R4⟩ := hr.random
    exact @ProverAsm.Runtime.Hrk.HrkCallsWith.mk (exitOf c.b) _ _ _ _ _ _ R0 (fun σ m hm ↦ (R1 σ m hm).haltAt) (fun σ m hm ↦ (R2 σ m hm).haltAt) (fun σ m hm ↦ (R3 σ m hm).haltAt) fun σ m hm ↦ (R4 σ m hm).haltAt
  have hB := hr.library
  have hge := hr.profile
  have f1 := L.fits
  have f2 := L.walkStack
  have f3 := L.workerStack
  have f4 := L.onceStack
  have f5 := L.valid
  have f6 := L.rate
  have f7 := L.halts
  have f8 := L.replay
  have hrep : ∀ ex, c.x.execution = .ok ex → ∃ Rp : ReplayFacts c.x.prog c.x.input ex, ReplayParts c.x.prog c.x.input c.x.adv ex Rp.steps := fun ex hx ↦ by
    obtain rfl : c.ex = ex := Except.ok.inj (f7.symm.trans hx)
    exact ⟨c.Rp, f8⟩
  have run := letI : Host := exitOf c.b
    publication_ends_run (Block := Unit) f1 a1 a2 hp a3 hkp lk E hlk hxo hB hge f2 f3 f4 ⟨I.hyp.align, I.hyp.df⟩ I hoff f5 (Nat.lt_of_le_of_lt f6.2 (by decide)) hu hub hu0 hH hmask hT0 hrep
  rcases run with run | ⟨i, h | h | h⟩
  rotate_left
  · exact .inr (.inr ⟨i, .inl h⟩)
  · exact .inr (.inl ⟨kp, .inr ⟨i, h⟩⟩)
  · exact .inr (.inr ⟨i, .inr h⟩)
  by_cases hs : ∃ s σ M a, StartPlace c r s σ M a
  · exact .inl hs
  exact .inr (.inl ⟨kp, .inl run⟩)

/-- **Random bytes that `start` does not get are a named end**, if the system refused the request or does not answer it. -/
theorem random_end (hr : c.Runs e r) {i : Nat}
    (h : @ProverX64V3Clmul.Shim.StartK.StartRefusedAt (exitOf c.b) c.b anyAnswer e (inCall c r) i ∨ @ProverX64V3Clmul.Shim.StartK.StartBlockedAt (exitOf c.b) c.b (inCall c r) i) : EndFromPlace c e r 0 := by
  have h0 : (r 0).data = c.b.m0 := by rw [hr.start]
  obtain ⟨φ, P⟩ := haltAt_places (· ∈ [retOf c.b.m0]) r
  have P : Halted (· = retOf (r 0).data) r (inCall c r) φ := P.congr fun _ ↦ by rw [h0]; exact List.mem_singleton
  refine ⟨φ i, Nat.zero_le _, fun l hl ↦ P.off i l hl, ?_⟩
  rcases h with ⟨a, h, m, mh, -, h2, -, -, h3⟩ | ⟨a, h, m, mh, -, h2, -, -, kh, ko, k1, k2, k3, k4, l, d, k5, k6, k7, k8⟩
  · have h4 := ProverX64V3Clmul.Shim.ExecuteJoin.entropy_back P hr.outside (by rw [h0]) (ProverX64V3Clmul.Shim.ExecuteJoin.entropy_unmask h3)
    have h5 : (r (φ h)).data = mh := by
      cases h4 with
      | fatal _ _ e => rw [e]
      | device _ _ e => rw [e]
    exact .refused (P.mono h2) (h5.symm ▸ h4)
  · have h5 : @ProverAsm.Statement.Closed.RandomRequest (exitOf c.b) (inCall c r) h i l := ⟨kh, ko, k1, k2, k4, by rw [k3], by rw [k7], by rw [k7]; exact k5, by rw [k3, k7]; exact k6⟩
    exact .silent (ProverX64V3Clmul.Shim.ExecuteJoin.request_back P (ProverX64V3Clmul.Shim.ExecuteJoin.request_unmask h5)) (ProverX64V3Clmul.Shim.ExecuteJoin.silent_back P fun j hj _ ↦ by rw [k7]; exact k8 j hj)

omit [Host] in
private theorem layout_label : ProverX64V3Clmul.Witness.LayoutLayoutOf.code[0]? = some (.label ProverAsm.Contract.Bus.Callees.layoutOfLabel) := by decide +kernel

/-- **An execution that comes to no start of the build has a named end, or one of the three open ways** (`PacketOpen`). A return with an error of the input is none: the call is legal, so the rate is one of 1 to 4, the executor halts and the stack fits. A failed allocation in `layout_of` is a named stop of its stage. -/
theorem front_named (L : c.Legal) (hr : c.Runs e r) (none : ∀ s σ M a, ¬ StartPlace c r s σ M a) {kq : Nat} (h : FrontWay c kq e (inCall c r)) :
    EndFromPlace c e r 0 ∨ StartStops c (inCall c r) ∨ ExecuteStops c kq (inCall c r) ∨ ∃ k, @ProverX64V3Clmul.Shim.StartK.StartEndlessAt (exitOf c.b) c.b e (inCall c r) k := by
  have h0 : (r 0).data = c.b.m0 := by rw [hr.start]
  have noError : ∀ {P : Prop}, (∃ pc ft, c.x.execution = .error (pc, ft)) → P := fun ⟨_, _, hx⟩ ↦ nomatch L.halts.symm.trans hx
  rcases h with h | h
  swap
  · exact .inr (.inr (.inr h))
  cases h with
  | early order started back status => exact .inr (.inl (.inl ⟨_, _, order, started, back, status.resolve_right fun h ↦ h.1 L.rate⟩))
  | startup stop first before => exact .inr (.inl (.inr ⟨_, stop, first, before⟩))
  | rate _ bad => exact absurd L.rate bad
  | rateStop _ bad => exact absurd L.rate bad
  | called at_ _ ends =>
    have execute : ∀ {P : Prop}, ExecuteStops c kq (inCall c r) → P ∨ StartStops c (inCall c r) ∨ ExecuteStops c kq (inCall c r) ∨ ∃ k, @ProverX64V3Clmul.Shim.StartK.StartEndlessAt (exitOf c.b) c.b e (inCall c r) k := fun h ↦ .inr (.inr (.inl h))
    cases ends with
    | reached res =>
      cases res with
      | built _ _ _ _ pc args _ known _ =>
        obtain ⟨s, hs⟩ := startPlace_of_built L hr at_ pc args known
        exact absurd hs (none _ _ _ _)
      | large at23 _ large =>
        obtain ⟨_, hser⟩ := letI : Host := exitOf c.b
          at23.serial
        have hmade := letI : Host := exitOf c.b
          at_.call.call.made
        exact nomatch L.witness.symm.trans (large.no_witness L.valid hmade hser L.halts c.Rp L.replay)
      | unwritten _ _ fails => exact noError fails
      | fault _ fails => exact noError ⟨_, _, fails⟩
    | layoutStop _ _ _ stop =>
      obtain ⟨u, -, -, ⟨hle, -, _, hent, -⟩, k, hk, hs⟩ := stop
      obtain ⟨φ, P⟩ := haltAt_places (· ∈ [retOf c.b.m0]) r
      have left : ∀ i, NotLeft r (φ i) := fun i l hl hx ↦ P.off i l hl (by rw [hx, h0]; exact List.mem_singleton_self _)
      have hkl := placed_exit hr (f := (ProverX64V3Clmul.Witness.LayoutLayoutOf.entryLabel, _)) (List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 15) rfl, List.mem_of_getElem? (i := 15) rfl⟩)) L.layout
      obtain rfl : k = c.kl := letI : Host := exitOf c.b
        ProverAsm.Threads.Start.Placed.eq_of_label hk hkl layout_label
      have hpc := hent.1
      have hs := layoutStop_unmask hs
      rw [show (⟨(inCall c r u).data, _⟩ : MachineState) = inCall c r u by rw [← hpc]] at hs
      rw [show inCall c r u = r (φ u) from P.at_ u, show inCall c r _ = r (φ _) from P.at_ _] at hs
      rw [show inCall c r u = r (φ u) from P.at_ u, mask_inst] at hpc
      exact .inl ⟨_, Nat.zero_le _, left _, .layout (P.mono hle) hpc hs⟩
    | publishedStop at23 order stop first before => exact execute ⟨_, _, _, _, _, _, _, at_, Nat.le_trans (@RunAt23.order _ (exitOf c.b) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ at23) order, stop, first, before⟩
    | stopped order _ stop first before => exact execute ⟨_, _, _, _, _, _, _, at_, order, stop, first, before⟩
    | faultStop _ fails => exact noError fails

/-- **C5.08 from its open pieces** (`PacketOpen`). -/
theorem packetReturn_of_open (open_ : ∀ c : PacketCall, c.Legal → ∀ e r, c.Runs e r → PacketOpen c e r) : PacketReturn := by
  intro c L km ke kp kf hq e r hr
  have O := open_ c L e r hr
  have h0 : (r 0).data = c.b.m0 := by rw [hr.start]
  by_cases hs : ∃ s σ M a, StartPlace c r s σ M a
  swap
  · obtain ⟨j, h1, h2, h3⟩ : EndFromPlace c e r 0 := by
      by_cases hx : ∃ i, @ProverX64V3Clmul.Shim.StartK.StartRefusedAt (exitOf c.b) c.b anyAnswer e (inCall c r) i ∨ @ProverX64V3Clmul.Shim.StartK.StartBlockedAt (exitOf c.b) c.b (inCall c r) i
      · exact random_end hr hx.choose_spec
      · obtain ⟨kp, h⟩ := ((front_each L hq hr).resolve_left hs).resolve_right hx
        have no : NoBuild c e r := ⟨fun s σ M a h ↦ hs ⟨s, σ, M, a, h⟩, fun i ↦ not_or.1 fun h ↦ hx ⟨i, h⟩⟩
        rcases front_named L hr no.1 h with h | h | h | ⟨k, h⟩
        · exact h
        · exact O.start no h
        · exact O.execute kp no h
        · exact O.again k no h
    exact ⟨j, h1, h2, .inl ⟨trivial, h3⟩⟩
  obtain ⟨s, σ, M, a, hS⟩ := hs
  have hS' := hS.2
  obtain ⟨_, _, _, _, _, _, _, h118, -⟩ := hS'
  refine ⟨s, Nat.zero_le _, hS.1, .inr ⟨h118.trans (mask_addrOf _), ?_⟩⟩
  have build : Next r (fun j ↦ FrontEnd c.b c.cd c.ka c.kR c.kl e r j) s (EndPlace c r) := by
    obtain ⟨j, h1, h2, (h | ⟨hu, h⟩) | h⟩ := start_to_buildEnd L hq hr hS
    · exact ⟨j, h1, h2, .inl h⟩
    · exact O.setup s σ M a j hS hu h1 h2 h
    · exact ⟨j, h1, h2, .inr h⟩
  refine build.imp (fun _ _ _ h ↦ ⟨trivial, h⟩) fun b _ hb h ↦ ?_
  obtain ⟨σ', T, pool, wp, sc, msg, p, len, w, hA, hU, hP⟩ := h
  exact ⟨σ', T, pool, wp, sc, msg, p, len, w, trivial, hA, hP, buildEnd_to_packet L hq hr hb hA hU (O.backing b σ' T pool wp sc msg p len w hb hA)⟩

end

#guard_axioms buildStop_unmask
#guard_axioms BuildEntry.buffer
#guard_axioms BuildEntry.pool
#guard_axioms start_to_buildEnd
#guard_axioms startPlace_of_built
#guard_axioms random_end
#guard_axioms layoutStop_unmask
#guard_axioms front_named
#guard_axioms packetReturn_of_open

end Deployment.C5.Target
