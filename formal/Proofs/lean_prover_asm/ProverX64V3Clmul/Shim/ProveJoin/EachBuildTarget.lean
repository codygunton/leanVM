import ProverX64V3Clmul.Shim.ProveJoin.EachCommitTarget
import ProverAsm.Contract.Prove.Handoff.RetainedNamed
import ProverX64V3Clmul.Runtime.FirstArrival
import ProverX64V3Clmul.Shim.ExecuteJoin.FirstReturn
import ProverAsm.Heavy

/-!
# C5.08 from the entry to the end of the build, on each execution (x86-64)

- **`start_to_buildEnd`**: an execution of a legal call that is at the start of the build (118) inside the call, with a pool that is ready or with one thread, comes to the end of the build (2656), or to a named stop of the build (`FrontEnd.build`).
- **`packetReturn_of_open`**: `PacketReturn`, that is C5.08, from the four pieces that have no proof (`PacketOpen`). With `buildEnd_to_packet` nothing else is open.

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
open ProverX64V3Clmul.DispKit (Trace PoolOwn TopoOwn Runs haltAt haltAt_places haltAt_zero Halted)
open ProverX64V3Clmul.Mle.EvalPar (evalParCalls)

/-! ## The named stops of the build at the masked host -/

section
variable [H : Host] {N : Nat → Prop} [DecidablePred N]

private theorem vecExit_unmask {st : MachineState} (h : @VecExit (@instLabelsOfHost (H.mask N)) st) : VecExit st := by rwa [mask_inst] at h

private theorem rustAlloc_unmask {ka : Nat} {e : Int64} {s t : MachineState} (h : @Stage.FailedIn (H.mask N) (@rustAllocStage (H.mask N) ka e) s t) : (rustAllocStage ka e).FailedIn s t := by
  obtain ⟨d, hd, c, r, h1, h2, h3, h4, h5, -, h6⟩ := h
  have hm : d ∈ (rustAllocStage ka e).libs := by
    simpa only [rustAllocStage, mask_addrOf] using hd
  refine ⟨d, hm, c, r, callsAt_unmask h1, reaches_unmask h2, h3, h4, h5, ?_, reaches_unmask h6⟩
  simp only [rustAllocStage, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> trivial

private theorem fg_unmask {kf : Nat} {s t : MachineState} (h : @StageStop (H.mask N) (@fgStage (H.mask N) kf (@VecExit (@instLabelsOfHost (H.mask N)))) s t) : StageStop (fgStage kf VecExit) s t := by
  have e : @fgStage (H.mask N) kf (@VecExit (@instLabelsOfHost (H.mask N))) = fgStage kf VecExit := by
    unfold fgStage
    simp only [mask_addrOf]
    rw [mask_inst]
  rw [e] at h
  refine stageStop_unmask (fun c hc ↦ ⟨hc, ?_⟩) (fun _ h ↦ absurd h List.not_mem_nil) rfl h
  simp only [fgStage, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

private theorem bl_unmask {e : Int64} {s t : MachineState} (h : @StageStop (H.mask N) (@blStage (H.mask N) e) s t) : StageStop (blStage e) s t := by
  have e' : @blStage (H.mask N) e = blStage e := by
    unfold blStage
    rw [mask_inst]
  rw [e'] at h
  refine stageStop_unmask (fun c hc ↦ ⟨hc, ?_⟩) (fun _ h ↦ absurd h List.not_mem_nil) rfl h
  simp only [blStage, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

private theorem calloc_unmask {e : Int64} {s t : MachineState} (h : @StageStop (H.mask N) (@callocStage (H.mask N) e) s t) : StageStop (callocStage e) s t := by
  have e' : @callocStage (H.mask N) e = callocStage e := by
    unfold callocStage
    rw [mask_inst]
  rw [e'] at h
  refine stageStop_unmask (fun c hc ↦ ⟨hc, ?_⟩) (fun _ h ↦ absurd h List.not_mem_nil) rfl h
  obtain rfl := List.mem_singleton.1 hc
  rfl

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
      simp only [mask_addrOf]
      rw [mask_inst]
    dsimp only [runDisp] at at_ null
    rw [e] at null
    rw [adr] at at_
    exact .claim buildStage_run (reaches_unmask arrives) at_ (reaches_unmask run) (claimNull_unmask null)

end

/-! ## The start of the build -/

section
variable [H : Host]

/-- **The place `s` of `r` is the start of the build (118)**, after the entry of `prove_execution` at the place `q`, both inside the call, with the facts of `BuildStart`. They are at the host with data at the return address. -/
def StartPlace (c : PacketCall) (r : Nat → MachineState) (q s : Nat) (σ : RtState) (M : BitVec 64 → Prop) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) : Prop :=
  NotLeft r q ∧ NotLeft r s ∧ @BuildStart (exitOf c.b) c.b (sharedMem c.tb c.M c.t) c.tb c.off c.cd c.x _ c.ex.memory c.Rp.steps (r q) (r s) σ M hold a

/-- The end of the build at a place of `r`, with its names in being. -/
def EndPlace (c : PacketCall) (r : Nat → MachineState) (b : Nat) : Prop :=
  ∃ σ T pool wp sc msg p len w, AtBuildEnd c.cd c.b.rt (execStack c.b + 8) σ T pool wp c.tb c.off sc msg c.x c.W p len w (r b)

/-- **The end of the build with the pool against the entry**: one choice of the names for both. -/
def EndPool (c : PacketCall) (r : Nat → MachineState) (b : Nat) : Prop :=
  ∃ σ T pool wp sc msg p len w, AtBuildEnd c.cd c.b.rt (execStack c.b + 8) σ T pool wp c.tb c.off sc msg c.x c.W p len w (r b) ∧ PoolOf c σ T pool wp (r b)

/-- **`r` up to the place where it leaves the call**, and it stands still from there on. -/
noncomputable abbrev inCall (c : PacketCall) (r : Nat → MachineState) : Nat → MachineState := haltAt (· ∈ [retOf c.b.m0]) r

/-- An end of the front, at or after the place `i` and inside the call. -/
def EndFromPlace (c : PacketCall) (e : BitVec 64) (r : Nat → MachineState) (i : Nat) : Prop := ∃ j, i ≤ j ∧ NotLeft r j ∧ FrontEnd c.b c.cd c.ka c.kR c.kl e r j

/-- **What is open of C5.08, for an execution `r` of the call `c`.**

- `front`: if `r` comes to no start of the build, then it has an end with no call named (`EarlierEnd`: a return of Prove before, a failed allocation or a stop of a setup at some place, or random bytes that are asked for again for ever), and from this it must have a named end. A refused request and one with no answer are named already (`random_end`). Here are the causes of a failed `start` and of a failed `execute_with`, and the names of the calls of
  `layout_of`;
- `cold`: for a build that finds no pool and has two threads or more, and a stop with no call named: `r` comes from the start to a named stop, or to the end of the build;
- `pool`: from the start of the build, if `r` comes to its end, then it comes to an end with the pool against the entry (`PoolOf`);
- `buffer`: the caller's buffer at 3748 is as at the entry. -/
structure PacketOpen (c : PacketCall) (e : BitVec 64) (r : Nat → MachineState) : Prop where
  front : ∀ (Block : Type) (C₀ : ProverAsm.Model.Orch.Callees (EntryTypes RunTrace Block)), (∀ q s σ M hold a, ¬ StartPlace c r q s σ M hold a) →
    @EarlierEnd (exitOf c.b) .alloc Block C₀ c.b c.tb c.off c.cd c.M c.t c.x anyAnswer e (inCall c r) →
    (∀ i, ¬ @ProverX64V3Clmul.Shim.StartK.StartRefusedAt (exitOf c.b) c.b anyAnswer e (inCall c r) i ∧ ¬ @ProverX64V3Clmul.Shim.StartK.StartBlockedAt (exitOf c.b) c.b (inCall c r) i) → EndFromPlace c e r 0
  cold : ∀ q s σ M hold a j, StartPlace c r q s σ M hold a → PoolUninit (r s).data.dmem ∧ (∃ T, 2 ≤ T ∧ TopologyAt T (r s).data.dmem) → s ≤ j → NotLeft r j →
    @BuildStopOf (exitOf c.b) (@PoolOwn (exitOf c.b) (inCall c r) c.b.rt c.tb c.off) c.b.rt c.cd c.tb c.off (r s).data (r j) → Next r (fun j ↦ FrontEnd c.b c.cd c.ka c.kR c.kl e r j) s (EndPlace c r)
  pool : ∀ q s σ M hold a, StartPlace c r q s σ M hold a → Next r (fun j ↦ FrontEnd c.b c.cd c.ka c.kR c.kl e r j) s (EndPlace c r) → Next r (fun j ↦ FrontEnd c.b c.cd c.ka c.kR c.kl e r j) s (EndPool c r)
  buffer : BufferAt3748 c r

/-- The facts at the end of the build, back at the first host. -/
theorem atBuildEnd_unmask {b : ProverX64V3Clmul.Shim.Ctx} {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb : BitVec 64} {off : Nat} {sc : Scratches} {msg : List K} {x : ProverAsm.Statement.Input} {W : LeanVM.Prover.Witness} {p w : BitVec 64} {len : Nat}
    {st : MachineState} (h : @AtBuildEnd (exitOf b) k rt S σ T pool wp tb off sc msg x W p len w st) : AtBuildEnd k rt S σ T pool wp tb off sc msg x W p len w st := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  rw [mask_inst] at h5 h6 h7
  exact ⟨h1.trans (mask_addrOf _), h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

variable {c : PacketCall} {e : BitVec 64} {r : Nat → MachineState} {km ke kp kf : Nat}

private theorem placed_exit (hr : c.Runs e r) {f : String × Program} (hf : f ∈ ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMain) {k : Nat} (h : Placed f.2 k) : @Placed (exitOf c.b) f.2 k :=
  h.mask fun i hi _ hb ↦ hr.outside f hf k h i hi (List.mem_singleton.1 hb).symm

/-- **From the start of the build to its end, with a pool that is ready or with one thread**: each stop is a named one of the build. -/
theorem start_to_buildEnd (L : c.Legal) (hq : EvalPlaces km ke kp kf) (hr : c.Runs e r) {q s : Nat} {σ : RtState} {M : BitVec 64 → Prop} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} (h : StartPlace c r q s σ M hold a)
    (hu : ¬ (PoolUninit (r s).data.dmem ∧ ∃ T, 2 ≤ T ∧ TopologyAt T (r s).data.dmem)) : Next r (fun j ↦ FrontEnd c.b c.cd c.ka c.kR c.kl e r j) s (EndPlace c r) := by
  obtain ⟨-, hs, h⟩ := h
  obtain ⟨-, h118, F, hR, hpow, _, _, _, _, _, _, _, _, _, _, -, -, -, hfrom, -, -⟩ := h
  obtain ⟨a1, a2, a3, -, -⟩ := code_exit L hr hq
  have h0 : (r 0).data = c.b.m0 := by rw [hr.start]
  have B := hr.library
  have hka := placed_exit hr (f := (ProverX64V3Clmul.Isa.RustcRustAlloc.entryLabel, _)) (List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 4) rfl, List.mem_of_getElem? (i := 42) rfl⟩)) L.alloc
  have hkR := placed_exit hr (f := (ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.entryLabel, _)) (List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 6) rfl, List.mem_of_getElem? (i := 43) rfl⟩)) L.blocks
  have hclaim : @NoWrap (@addrOf (@instLabelsOfHost (exitOf c.b)) claimOnceVtableLabel) (vtableCallMut + 8) := by rw [mask_inst]; exact L.link.claim
  have hu' : ¬ (@PoolUninit (@instLabelsOfHost (exitOf c.b)) (r s).data.dmem ∧ ∃ T, 2 ≤ T ∧ @TopologyAt (@instLabelsOfHost (exitOf c.b)) T (r s).data.dmem) := by rw [mask_inst]; exact hu
  have hW := L.witness
  have hst : r s = ⟨(r s).data, @Host.addrOf (exitOf c.b) (c.cd + 118)⟩ := by rw [← h118]
  have run := letI : Host := exitOf c.b
    packets_retained_named (runCode a1 a2 a3) hka hkR F (ColdLibsDf.of_contracts B.contracts B.df (by have := B.build; show c.b.rt.budget + 124488 ≤ c.b.S - 3968 + 8; omega) B.worker) hpow hR hfrom.ready hfrom.safe hu'
  rw [← hst] at run
  obtain ⟨j, h1, h2, h3⟩ := next_of_eventually (E := fun _ ↦ False) hr.trace hs (by rw [h0]; exact run)
  refine ⟨j, h1, h2, (h3.resolve_left id).imp (fun hj ↦ .build h1 (h118.trans (mask_addrOf _)) (buildStop_unmask hj)) fun ⟨hpc, cut, hcut⟩ ↦ ?_⟩
  obtain ⟨σ', T, pool, wp, sc, msg, p, len, hE⟩ := letI : Host := exitOf c.b
    RetainedCut.atBuildEnd hcut hpc F hR (Nat.le_add_left _ _) hclaim hW
  exact ⟨σ', T, pool, wp, sc, msg, p, len, _, atBuildEnd_unmask hE⟩

/-! ## The join -/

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

/-- **Each execution comes to the start of the build, or has an end before it with no call named.** -/
theorem front_each (L : c.Legal) (hq : EvalPlaces km ke kp kf) (hr : c.Runs e r) {Block : Type} (C₀ : ProverAsm.Model.Orch.Callees (EntryTypes RunTrace Block)) :
    (∃ q s σ M hold a, StartPlace c r q s σ M hold a) ∨ @EarlierEnd (exitOf c.b) .alloc Block C₀ c.b c.tb c.off c.cd c.M c.t c.x anyAnswer e (inCall c r) := by
  have h0 : (r 0).data = c.b.m0 := by rw [hr.start]
  obtain ⟨a1, a2, a3, -, -⟩ := code_exit L hr hq
  have pick : ∀ {f : String × Program} {k : Nat}, f ∈ ProverAsm.Statement.X64.proverFunctions → Placed f.2 k → @Placed (exitOf c.b) f.2 k := fun hf ↦ placed_exit hr (List.mem_append_left _ hf)
  have hp := pick (f := (ProverX64V3Clmul.Prove.LeanvmProverProve.entryLabel, _)) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 9) rfl, List.mem_of_getElem? (i := 10) rfl⟩) L.shim
  have hpl := pick (f := (ExecuteExecuteOnce.entryLabel, _)) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 2) rfl, List.mem_of_getElem? (i := 8) rfl⟩) L.once
  have hks := pick (f := (SegmentsRun.entryLabel, _)) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 2) rfl, List.mem_of_getElem? (i := 67) rfl⟩) L.run
  have hke := pick (f := (ExecuteMem.entryLabel, _)) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 2) rfl, List.mem_of_getElem? (i := 16) rfl⟩) L.walk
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
  have hu : @Trace (exitOf c.b) (inCall c r) := hr.trace.haltAt
  have hu0 : inCall c r 0 = ⟨c.b.m0, @Host.addrOf (exitOf c.b) c.b.k⟩ := by
    show haltAt _ r 0 = _
    rw [haltAt_zero, hr.start, mask_addrOf]
  have hH : @ProverAsm.Runtime.Hrk.HrkCallsOn (exitOf c.b) (inCall c r) c.b.rt c.b.rt.budget e anyAnswer := by
    obtain ⟨R0, R1, R2, R3, R4⟩ := hr.random
    exact @ProverAsm.Runtime.Hrk.HrkCallsWith.mk (exitOf c.b) _ _ _ _ _ _ R0 (fun σ m hm ↦ (R1 σ m hm).haltAt) (fun σ m hm ↦ (R2 σ m hm).haltAt) (fun σ m hm ↦ (R3 σ m hm).haltAt) fun σ m hm ↦ (R4 σ m hm).haltAt
  obtain ⟨φ, P⟩ := haltAt_places (· ∈ [retOf c.b.m0]) r
  have left : ∀ i, NotLeft r (φ i) := fun i l hl hx ↦ P.off i l hl (by rw [hx, h0]; exact List.mem_singleton_self _)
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
  have run := letI : Host := exitOf c.b
    prove_build_on (C₀ := C₀) (md := .alloc) f1 a1 a2 hp a3 hpl hks hke lk E hlk hxo hT0 hB hge f2 f3 f4 I hoff f5 f6 f7 c.Rp f8 hu hu0 hH hmask
  rcases run with
    (⟨i0, i1, σ, M', hold, a, -, h, -⟩ | ⟨-, ⟨i, h⟩ | ⟨i, program, m1, y, es, h1, h2, h⟩ | ⟨i, h, -⟩⟩) | ⟨-, i, h⟩
  · rw [show inCall c r i0 = r (φ i0) from P.at_ i0, show inCall c r i1 = r (φ i1) from P.at_ i1] at h
    rw [mask_inst] at h
    exact .inl ⟨φ i0, φ i1, σ, M', hold, a, left _, left _, h⟩
  · exact .inr (letI : Host := exitOf c.b; .early h)
  · exact .inr (letI : Host := exitOf c.b; .late h1 h2 h)
  · exact .inr (letI : Host := exitOf c.b; .listed h)
  · exact .inr (letI : Host := exitOf c.b; .random h)

/-- **Random bytes that `start` does not get are a named end**, if the system refused the request or does not answer it. -/
theorem random_end (hr : c.Runs e r) {i : Nat}
    (h : @ProverX64V3Clmul.Shim.StartK.StartRefusedAt (exitOf c.b) c.b anyAnswer e (inCall c r) i ∨ @ProverX64V3Clmul.Shim.StartK.StartBlockedAt (exitOf c.b) c.b (inCall c r) i) : EndFromPlace c e r 0 := by
  have h0 : (r 0).data = c.b.m0 := by rw [hr.start]
  obtain ⟨φ, P⟩ := haltAt_places (· ∈ [retOf c.b.m0]) r
  have P : Halted (· = retOf (r 0).data) r (inCall c r) φ := P.congr fun _ ↦ by rw [h0]; exact List.mem_singleton
  refine ⟨φ i, Nat.zero_le _, fun l hl ↦ P.off i l hl, ?_⟩
  rcases h with ⟨a, h, m, mh, -, h2, -, -, h3⟩ | ⟨a, h, m, mh, -, h2, -, -, kh, ko, k1, k2, k3, k4, l, d, k5, k6, k7, k8⟩
  · have h4 := ProverX64V3Clmul.Shim.ExecuteJoin.entropy_back P (by rw [h0]; exact hr.outside) (ProverX64V3Clmul.Shim.ExecuteJoin.entropy_unmask h3)
    have h5 : (r (φ h)).data = mh := by
      cases h4 with
      | fatal _ _ e => rw [e]
      | device _ _ e => rw [e]
    exact .refused (P.mono h2) (h5.symm ▸ h4)
  · have h5 : @ProverAsm.Statement.Closed.RandomRequest (exitOf c.b) (inCall c r) h i l := ⟨kh, ko, k1, k2, k4, by rw [k3], by rw [k7], by rw [k7]; exact k5, by rw [k3, k7]; exact k6⟩
    exact .silent (ProverX64V3Clmul.Shim.ExecuteJoin.request_back P (ProverX64V3Clmul.Shim.ExecuteJoin.request_unmask h5)) (ProverX64V3Clmul.Shim.ExecuteJoin.silent_back P fun j hj _ ↦ by rw [k7]; exact k8 j hj)

/-- **C5.08 from its four open pieces** (`PacketOpen`). -/
theorem packetReturn_of_open (open_ : ∀ c : PacketCall, c.Legal → ∀ e r, c.Runs e r → PacketOpen c e r) : PacketReturn := by
  intro c L km ke kp kf hq e r hr
  have O := open_ c L e r hr
  have h0 : (r 0).data = c.b.m0 := by rw [hr.start]
  by_cases hs : ∃ q s σ M hold a, StartPlace c r q s σ M hold a
  swap
  · have none : ∀ q s σ M hold a, ¬ StartPlace c r q s σ M hold a := fun q s σ M hold a h ↦ hs ⟨q, s, σ, M, hold, a, h⟩
    obtain ⟨j, h1, h2, h3⟩ : EndFromPlace c e r 0 := by
      by_cases hx : ∃ i, @ProverX64V3Clmul.Shim.StartK.StartRefusedAt (exitOf c.b) c.b anyAnswer e (inCall c r) i ∨ @ProverX64V3Clmul.Shim.StartK.StartBlockedAt (exitOf c.b) c.b (inCall c r) i
      · exact random_end hr hx.choose_spec
      · exact O.front Unit noRun none ((front_each L hq hr noRun).resolve_left hs) fun i ↦ not_or.1 fun h ↦ hx ⟨i, h⟩
    exact ⟨j, h1, h2, .inl ⟨trivial, h3⟩⟩
  obtain ⟨q, s, σ, M, hold, a, hS⟩ := hs
  refine ⟨s, Nat.zero_le _, hS.2.1, .inr ⟨hS.2.2.2.1.trans (mask_addrOf _), ?_⟩⟩
  have build : Next r (fun j ↦ FrontEnd c.b c.cd c.ka c.kR c.kl e r j) s (EndPlace c r) := by
    by_cases hu : PoolUninit (r s).data.dmem ∧ ∃ T, 2 ≤ T ∧ TopologyAt T (r s).data.dmem
    swap
    · exact start_to_buildEnd L hq hr hS hu
    obtain ⟨a1, a2, a3, -, -⟩ := code_exit L hr hq
    have hclaim : @NoWrap (@addrOf (@instLabelsOfHost (exitOf c.b)) claimOnceVtableLabel) (vtableCallMut + 8) := by rw [mask_inst]; exact L.link.claim
    obtain ⟨φ, P⟩ := haltAt_places (· ∈ [retOf c.b.m0]) r
    have left : ∀ i, NotLeft r (φ i) := fun i l hl hx ↦ P.off i l hl (by rw [hx, h0]; exact List.mem_singleton_self _)
    have own : ∀ {i}, NotLeft r i → φ i = i := fun hi ↦ P.own_off fun l hl hx ↦ hi l hl (by rw [h0]; exact List.mem_singleton.1 hx)
    have at_ : ∀ {i}, NotLeft r i → inCall c r i = r i := fun hi ↦ by rw [show inCall c r _ = r (φ _) from P.at_ _, own hi]
    have h := hS.2.2
    rw [← at_ hS.1, ← at_ hS.2.1] at h
    have B := hr.library
    have hW := L.witness
    have ht : @Trace (exitOf c.b) (inCall c r) := hr.trace.haltAt
    obtain ⟨i, h1, h2⟩ := letI : Host := exitOf c.b
      BuildStart.to_buildEnd h ht a1 a2 a3 B hclaim hW
    have hle : s ≤ φ i := own hS.2.1 ▸ P.mono h1
    rw [show inCall c r i = r (φ i) from P.at_ i, at_ hS.1, at_ hS.2.1] at h2
    rcases h2 with h2 | ⟨σ', T, pool, wp, sc, msg, p, len, hE⟩
    · exact O.cold q s σ M hold a (φ i) hS hu hle (left i) h2
    · exact ⟨φ i, hle, left i, .inr ⟨σ', T, pool, wp, sc, msg, p, len, _, atBuildEnd_unmask hE⟩⟩
  refine (O.pool q s σ M hold a hS build).imp (fun _ _ _ h ↦ ⟨trivial, h⟩) fun b _ hb h ↦ ?_
  obtain ⟨σ', T, pool, wp, sc, msg, p, len, w, hA, hP⟩ := h
  exact ⟨σ', T, pool, wp, sc, msg, p, len, w, trivial, hA, hP, buildEnd_to_packet L hq hr O.buffer hb hA⟩

end

#guard_axioms buildStop_unmask
#guard_axioms start_to_buildEnd
#guard_axioms random_end
#guard_axioms packetReturn_of_open

end Deployment.C5.Target
