import ProverX64V3Clmul.Shim.ProveJoin.Rows.StageEnds
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.RunToPacket
import ProverX64V3Clmul.Shim.ProveJoin.ToPacketTarget
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Start
import ProverAsm.Contract.Prove.LayoutStage
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The stops before 3748 as ends of `prove_execution`

The stages before the packet name their stops each in its own way. Here each is an end of the row (`ExecRefused`): a stop in `layout_of` (`layout_end`), of the build's stage (`build_end`), and of the run from 2656 to 3748 (`run_end`), or the end for the count of threads (`RunStops`' last case at `StopIf`).
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Commit.X64.Ood (transcriptStage oodCallStage)
open ProverAsm.Runtime.X64.ReserveFs (growStage)
open ProverAsm.Transcript.X64Tier.SampleVec (sampleStage)
open ProverAsm.Statement.TranscriptTier (reserveSym addRootSym sampleVecSym)
open ProverAsm.Contract.Commit.MleEvalPar (mleEvalParLabel)
open ProverAsm.Commit.X64.Keep (transformCalls transformCalls_exits)
open ProverAsm.Witness.X64.Tramp.Run (runCalls)
open ProverX64V3Clmul.Runtime (AllocAbort MemoryAbort)
open ProverX64V3Clmul.Mle.EvalPar (evalParCalls)
open ProverX64V3Clmul.Shim.ProveJoin.Rows

variable [Host] {cd : Nat} {calls : List LibSite} {s0 c s st : MachineState}

/-- **The stage of the code `F`**, which is `prove_execution`'s, with all its calls: those that let a `Vec` grow are at the end of the code. `calls`: the allocations of its jobs. -/
abbrev toPacketStage (F : List Directive) (cd : Nat) (calls : List LibSite) : Stage := { stageOf F cd 0 F.length with disps := [⟨Kraken.label! ProverAsm.Contract.Prove.proveExecutionLabel, calls⟩] }

/-- **A refused allocation of `witness::run`'s job** is one of the calls that the row reads from the job's code. -/
theorem run_claims {k : Nat} (h : ClaimNull (runCalls k) st) : ClaimNull (regAllocsOf ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code k) st := by
  obtain ⟨y, hy, r, h1, h2, h3, h4⟩ := h
  have e : regAllocsOf ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code k = [⟨"calloc", Host.addrOf (k + 88), (· = 0), RefusedExit, fun _ _ ↦ True⟩, ⟨"calloc", Host.addrOf (k + 94), (· = 0), RefusedExit, fun _ _ ↦ True⟩] := by
    unfold regAllocsOf
    rw [runJob_allocs.1]
    rfl
  rw [e]
  unfold runCalls at hy
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact ⟨_, List.mem_cons_self, r, h1, h2, h3, .inl h4.1, h4.2⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, r, h1, h2, h3, .inl h4.1, h4.2⟩

/-- The functions that the run calls by their names before the packet, and that can refuse an allocation. -/
def toPacketCallees : List Label := [ProverAsm.Contract.Bus.Callees.layoutOfLabel, ProverAsm.Statement.RawVec.coreReserveSym, "_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness16block_lanes_into", reserveSym, addRootSym, sampleVecSym,
  mleEvalParLabel, ProverAsm.Contract.Commit.Merkle.newLabel, ProverAsm.Statement.Commit.X64.standardLabel, ProverAsm.Statement.Commit.X64.transformLabel, ProverAsm.Contract.Commit.Merkle.finishLabel]

/-- **The calls of `F` that the run up to the packet can have refused.** `prove_execution` has them (`exec_calls`). -/
structure ToPacketCalls (F : List Directive) : Prop where
  named : ∀ l ∈ toPacketCallees, l ∈ (((callsIn F 0 F.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup
  mallocs : ∀ d ∈ 3496 :: buildMallocs, (d, "malloc@GOTPCREL") ∈ (callsIn F 0 F.length).map fun c ↦ (c.1, c.2.getD "")
  rustAlloc : (915, rustAllocLabel) ∈ (callsIn F 0 F.length).map fun c ↦ (c.1, c.2.getD "")
  transform : ProverAsm.Statement.Commit.X64.transformLabel ∈ dtorsOf F 0 F.length

omit [Host] in
set_option maxHeartbeats 2000000 in
theorem exec_named : ∀ l ∈ toPacketCallees, l ∈ (((callsIn execCode 0 execCode.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup := by heavy_decide

omit [Host] in
set_option maxHeartbeats 2000000 in
theorem exec_mallocs : ∀ d ∈ 3496 :: buildMallocs, (d, "malloc@GOTPCREL") ∈ (callsIn execCode 0 execCode.length).map fun c ↦ (c.1, c.2.getD "") := by heavy_decide

omit [Host] in
set_option maxHeartbeats 2000000 in
theorem exec_rustAlloc : (915, rustAllocLabel) ∈ (callsIn execCode 0 execCode.length).map fun c ↦ (c.1, c.2.getD "") := by heavy_decide

omit [Host] in
set_option maxHeartbeats 2000000 in
theorem exec_transform : ProverAsm.Statement.Commit.X64.transformLabel ∈ dtorsOf execCode 0 execCode.length := by heavy_decide

omit [Host] in
theorem exec_calls : ToPacketCalls execCode := ⟨exec_named, exec_mallocs, exec_rustAlloc, exec_transform⟩

variable {F : List Directive} (N : ToPacketCalls F)
include N

/-- **A callee's refused allocation** is an end. -/
theorem callee_end {l : Label} (hl : l ∈ toPacketCallees) (h0 : Reaches s0 c) (hc : c.pc = Kraken.label! l) (h : Reaches c st) (ha : AllocAbort st) : StageStop (toPacketStage F cd calls) s0 st :=
  .sub (d := SubSite.place l AllocAbort) (ProverAsm.Contract.Prove.EntryImage.stageOf_sub (k := cd) (N.named l hl)) h0 hc ⟨h, ha⟩

/-- A refused call of `malloc` in the code of `prove_execution` is an end. -/
theorem malloc_end {d : Nat} (hd : d ∈ 3496 :: buildMallocs) (h0 : Reaches s0 s) (at_ : VecExit st) {why : MachineState → MachineState → Prop} (h : AnsweredVia s "malloc" (Host.addrOf (cd + (d + 1))) (· = 0) why st) :
    StageStop (toPacketStage F cd calls) s0 st := by
  obtain ⟨c, r, h1, h2, h3, h4, h5, -, h7⟩ := h
  exact .lib (ProverAsm.Contract.Prove.EntryImage.stageOf_lib (k := cd) (l := "malloc@GOTPCREL") (f := "malloc") (fails := (· = 0)) rfl (N.mallocs d hd)) (.inl at_) ⟨c, r, ⟨h0.trans h1.1, h1.2⟩, h2, h3, h4, h5, trivial, h7⟩

omit N in
/-- **A stop of a stage that has only calls of allocations** is a refused one, in the run. -/
theorem libStop {G : Stage} (hs : G.subs = []) (hd : G.disps = []) (ht : G.dtors = []) (hx : ∀ x ∈ G.libs, x.exit = VecExit) (h : StageStop G s st) : Reaches s st ∧ AllocAbort st := by
  cases h with
  | lib mem at_ answered =>
    obtain ⟨c, r, h1, h2, -, -, -, -, h7⟩ := answered
    rw [hx _ mem] at at_
    exact ⟨h1.1.trans (h2.trans h7), .of_raw at_.1 at_.2.1 at_.2.2⟩
  | sub mem => exact absurd (hs ▸ mem) List.not_mem_nil
  | claim mem => exact absurd (hd ▸ mem) List.not_mem_nil
  | record mem => exact absurd (ht ▸ mem) List.not_mem_nil

omit N in
theorem allocStage_stop {k : Nat} {cs : List (Label × Nat)} (h : StageStop (allocStage k cs) s st) : Reaches s st ∧ AllocAbort st :=
  libStop rfl rfl rfl (fun x hx ↦ by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; rfl) h

/-- **A stop in `layout_of`** from the state at 69 is an end. -/
theorem layout_end {rt : Runtime} {S : Nat} {d : MachineData} (h0 : Reaches s0 ⟨d, Host.addrOf (cd + 69)⟩) (h : LayoutStopAlloc rt S cd d st) : StageStop (toPacketStage F cd calls) s0 st := by
  obtain ⟨_, ⟨-, m, -, h1, h2⟩, ha⟩ := h
  exact callee_end N (l := ProverAsm.Contract.Bus.Callees.layoutOfLabel) (c := ⟨m, _⟩) (List.mem_of_getElem? (i := 0) rfl) (h0.trans (ProverAsm.Runtime.Runs.reaches h1)) rfl (ProverAsm.Runtime.Runs.reaches (h2.mono fun _ h ↦ h.elim)) ha

/-- **A named stop of the build** from the state `s` in the run is an end, where the jobs have the calls of `witness::run`'s job. -/
theorem build_end {kR ka : Nat} (hc : ∀ {st}, ClaimNull (runCalls kR) st → ClaimNull calls st) (h0 : Reaches s0 s) (hs : s0.pc = Kraken.label! ProverAsm.Contract.Prove.proveExecutionLabel) (h : StageStop (buildStage (runCalls kR) cd ka) s st) :
    StageStop (toPacketStage F cd calls) s0 st ∨ PaddingRefused s0 st := by
  cases h with
  | lib mem at_ answered =>
    left
    rcases List.mem_append.1 mem with hm | hm
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hm
      exact malloc_end N (List.mem_cons_of_mem _ hd) h0 at_ answered
    · obtain rfl := List.mem_singleton.1 hm
      obtain ⟨c, r, h1, h2, h3, h4, h5, -, h7⟩ := answered
      exact .lib (ProverAsm.Contract.Prove.EntryImage.stageOf_lib (k := cd) (j := 915) (l := rustAllocLabel) (f := rustAllocLabel) (fails := (· = 0)) rfl N.rustAlloc) (.inl at_)
        ⟨c, r, ⟨h0.trans h1.1, h1.2⟩, h2, h3, h4, h5, trivial, h7⟩
  | @sub d c mem call entry ends =>
    rcases List.mem_append.1 mem with hd | hd
    · left
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · obtain ⟨kf, -, h2⟩ := ends
        have h := libStop rfl rfl rfl (fun x hx ↦ fgStage_exit hx) h2
        exact callee_end N (List.mem_of_getElem? (i := 1) rfl) (h0.trans call) entry h.1 h.2
      · exact ends.elim
      · obtain ⟨e, h2⟩ := ends
        have h := libStop rfl rfl rfl (fun x hx ↦ by simp only [blStage, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> rfl) h2
        exact callee_end N (List.mem_of_getElem? (i := 2) rfl) (h0.trans call) entry h.1 h.2
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hd
      obtain ⟨e, h2⟩ := ends
      have h := libStop rfl rfl rfl (fun x hx ↦ by obtain rfl := List.mem_singleton.1 hx; rfl) h2
      exact .inr ⟨v, hv, c, h0.trans call, entry, h.1, h.2⟩
  | claim mem arrives _ run null =>
    obtain rfl := List.mem_singleton.1 mem
    exact .inl (.claim List.mem_cons_self (.refl _) hs ((h0.trans arrives).trans run) (hc null))
  | record mem => exact absurd mem List.not_mem_nil

/-- A stop of the transcript's start is an end. -/
theorem transcript_end {kh : Nat} (h0 : Reaches s0 s) (h : StageStop (transcriptStage kh) s st) : StageStop (toPacketStage F cd calls) s0 st := by
  cases h with
  | lib mem => exact absurd mem List.not_mem_nil
  | sub mem call entry ends =>
    obtain rfl := List.mem_singleton.1 mem
    have h := allocStage_stop ends
    exact callee_end N (List.mem_of_getElem? (i := 3) rfl) (h0.trans call) entry h.1 h.2
  | claim mem => exact absurd mem List.not_mem_nil
  | record mem => exact absurd mem List.not_mem_nil

/-- **A named stop of the commitment** is an end, where the jobs have the calls of `transform`'s claims. -/
theorem commit_end {kg kc kn ks kf : Nat} (hc : ∀ x ∈ transformCalls kg kc, x ∈ calls) (hs : s0.pc = Kraken.label! ProverAsm.Contract.Prove.proveExecutionLabel) (h0 : Reaches s0 s)
    (h : StageStop (commitStage (transformCalls kg kc) cd kn ks kf) s st) : StageStop (toPacketStage F cd calls) s0 st := by
  cases h with
  | lib mem at_ answered =>
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 mem
    obtain rfl := List.mem_singleton.1 hd
    exact malloc_end N List.mem_cons_self h0 at_ answered
  | sub mem call entry ends =>
    simp only [commitStage, commitWith, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact ends.elim
    · have h := allocStage_stop ends
      exact callee_end N (List.mem_of_getElem? (i := 7) rfl) (h0.trans call) entry h.1 h.2
    · have h := allocStage_stop ends
      exact callee_end N (List.mem_of_getElem? (i := 8) rfl) (h0.trans call) entry h.1 h.2
    · obtain ⟨h1, h2 | h2⟩ := ends
      · exact .claim List.mem_cons_self (.refl _) hs ((h0.trans call).trans h1) (h2.mono hc)
      · exact .record N.transform (h0.trans call) entry h1 h2
    · have h := allocStage_stop ends
      exact callee_end N (List.mem_of_getElem? (i := 10) rfl) (h0.trans call) entry h.1 h.2
  | claim mem => exact absurd mem List.not_mem_nil
  | record mem => exact absurd mem List.not_mem_nil

/-- **A named stop after the commitment** is an end. -/
theorem ood_end {kh kv km ke kp kf : Nat} (h0 : Reaches s0 s) (h : StageStop (oodCallStage kh kv (SubSite.stage mleEvalParLabel (failStage (evalParCalls km ke kp kf)))) s st) : StageStop (toPacketStage F cd calls) s0 st := by
  cases h with
  | lib mem => exact absurd mem List.not_mem_nil
  | sub mem call entry ends =>
    simp only [oodCallStage, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · cases ends with
      | lib mem => exact absurd mem List.not_mem_nil
      | sub mem call' entry' ends =>
        obtain rfl := List.mem_singleton.1 mem
        have h := allocStage_stop ends
        exact callee_end N (List.mem_of_getElem? (i := 4) rfl) (h0.trans call) entry (call'.trans h.1) h.2
      | claim mem => exact absurd mem List.not_mem_nil
      | record mem => exact absurd mem List.not_mem_nil
    · have h := allocStage_stop ends
      exact callee_end N (List.mem_of_getElem? (i := 5) rfl) (h0.trans call) entry h.1 h.2
    · have h := libStop rfl rfl rfl (fun x hx ↦ by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; rfl) ends
      exact callee_end N (List.mem_of_getElem? (i := 6) rfl) (h0.trans call) entry h.1 h.2
    · have h := allocStage_stop ends
      exact callee_end N (List.mem_of_getElem? (i := 3) rfl) (h0.trans call) entry h.1 h.2
  | claim mem => exact absurd mem List.not_mem_nil
  | record mem => exact absurd mem List.not_mem_nil

omit N in
theorem abort_atStop (h : AllocAbort st) : AtStop st :=
  let ⟨⟨l, hl, h⟩, _⟩ := h
  ⟨l, (by decide +kernel : ∀ l ∈ ProverAsm.Statement.allocFailureEntries, l ∈ stopEntries) l hl, h⟩

omit N in
/-- A stop after the commitment is a stop entry, for any count of threads. -/
theorem ood_atStop {kh kv : Nat} (h : StageStop (oodCallStage kh kv (SubSite.place mleEvalParLabel AtStop)) s st) : AtStop st := by
  cases h with
  | lib mem => exact absurd mem List.not_mem_nil
  | sub mem call entry ends =>
    simp only [oodCallStage, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · cases ends with
      | lib mem => exact absurd mem List.not_mem_nil
      | sub mem call' entry' ends =>
        obtain rfl := List.mem_singleton.1 mem
        exact abort_atStop (allocStage_stop ends).2
      | claim mem => exact absurd mem List.not_mem_nil
      | record mem => exact absurd mem List.not_mem_nil
    · exact abort_atStop (allocStage_stop ends).2
    · exact ends.2
    · exact abort_atStop (allocStage_stop ends).2
  | claim mem => exact absurd mem List.not_mem_nil
  | record mem => exact absurd mem List.not_mem_nil

/-- **A stop of the run from 2656 to 3748** is an end, or one of those after the commitment, `Eo`. -/
theorem run_end {Eo : MachineState → Prop} {kh kg kc kn ks kf : Nat} (hc : ∀ x ∈ transformCalls kg kc, x ∈ calls) (hs : s0.pc = Kraken.label! ProverAsm.Contract.Prove.proveExecutionLabel) (h0 : Reaches s0 s)
    (h : RunStops (transcriptStage kh) (commitStage (transformCalls kg kc) cd kn ks kf) (fun root st ↦ Reaches s0 root → Eo st) cd s st) : StageStop (toPacketStage F cd calls) s0 st ∨ Eo st := by
  rcases h with h | ⟨_, h1, -, h⟩ | ⟨_, h1, -, h⟩
  · exact .inl (transcript_end N h0 h)
  · exact .inl (commit_end N hc hs (h0.trans h1) h)
  · exact .inr (h (h0.trans h1))

#guard_axioms run_claims
#guard_axioms layout_end
#guard_axioms build_end
#guard_axioms run_end

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
