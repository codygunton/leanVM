module

public import ProverX64V3Clmul.Execute.SegRun.Top.ClaimsJoin
public import ProverX64V3Clmul.Execute.SegRun.Top.EventsWalk
public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchNested
public import ProverX64V3Clmul.Execute.SegRun.Top.OnceCallees
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.EntryHead
import ProverAsm.Heavy

/-!
# P.06, clause 2 of `completedEvents`: from the loop's head to the launch, with the callees' contracts proved (x86-64)

The frozen clause 2 says: from `segments::run`'s entry, or from the loop's head of a later pass, the machine reaches the launch (2006) with `LaunchSeed`, or ends at a failed allocation.
`head_launched` has this, with `LoopBy`, `CallLib`, `LaunchLib` and `Face44` as premises. Here the last three are not premises any more:

- `libs_of_entry`: `CallLib` and `LaunchLib` from the runtime's contracts, the placed code and the entry's facts (what `onceLibs_of_contracts_at` does for `execute_once`'s calls, here for any call);
- `Face44`: from the entry, `segRun_head`; for a later pass it is the premise `Head` (the frozen `Base`, `GoOk`, `ObjsAt` do not say the pool's state `PoolAt` nor the frame's words `HeadSlots`);
- `LaunchClause`, `launchClause`: the clause in this form. Its differences from the frozen text are listed in `LaunchClause`'s docstring.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine execDriver execInterp prep reach Walk)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun (workerFrame)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Runtime.X64
open ProverX64V3Clmul.Execute.WalkMem (WalkMemSpecIn walkMemCode walkHintsCode walkFmtCode)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (StartPre)
open ProverX64V3Clmul.Execute.ExecOnce (topoEnv)

/-- A body is in `workerCode`. -/
local macro "wcode" : tactic => `(tactic| simp only [workerCode, walkCode, mergeCode, errorFormatCode, dispatchCode, List.mem_append, List.mem_cons, true_or, or_true])

public section

/-- **`segments::run`'s bodies are in `workerCode`.** -/
theorem segRunCode_sub : segRunCode ⊆ workerCode := by
  refine List.append_subset.2 ⟨List.append_subset.2 ⟨walkMemCode_sub, ?_⟩, ?_⟩
  · intro b hb
    simp only [Merge.mergeFnCodes, List.mem_cons, List.not_mem_nil, or_false] at hb
    repeat' (rcases hb with hb | hb)
    all_goals wcode
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    repeat' (rcases hb with hb | hb)
    all_goals wcode

end

/-- A body is in `segRunCode` or `extraCode`. -/
local macro "scode" : tactic => `(tactic| simp only [segRunCode, walkMemCode, walkHintsCode, walkFmtCode, Merge.mergeFnCodes, extraCode, DropGlue.RunVec2.oCode,
  DropGlue.RowSet.rsCode, DropGlue.Seg.sCode, List.mem_append, List.mem_cons, true_or, or_true])

public section

variable [Host] {S0 Sw Sc off : Nat} {tls cell : BitVec 64} {c : Ctx}

/-- **`CallLib` and `LaunchLib` of a call, from the runtime's contracts, the placed code and the entry's facts.** `onceLibs_of_contracts_at` for `execute_once`'s calls, here for any call `c`
that has `StartPre`, `Layout`, `ReadsOff` and `RoOff` and the environment `topoEnv`. -/
theorem libs_of_entry (hRC : RuntimeContracts c.rt S0 Sw tls cell off) (h : SegRunPlaced) (hx : ExtraPlaced) (hdf : ProverX64V3Clmul.DispKit.LibDf c.rt S0 tls off)
    (hal : ∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0) (hal' : (addrOf ".LCPI195_0").toNat % 32 = 0) (htab : (addrOf Hints.tableLabel).toNat % 8 = 0)
    (h1 : S0 + 6128 ≤ Sc) (h2 : Sc + workerFrame ≤ Sw) (h3 : Sc + workerFrame + drainFrame + 232 ≤ c.S + walkFrame) (hp : Placed SegmentsRun.code c.k)
    (hSP : StartPre c) (hL : Layout c) (hks : ∀ q, c.KSreads q → c.K.reads q) (hfit : ScratchDtpoff off) (hro : RoOff c) (hrd : ReadsOff c) (henv : ∃ W, c.E = topoEnv W)
    (htls : c.σ0.tls 0 = tls) : CallLib c tls cell off (Sc + workerFrame) ∧ LaunchLib c off Sc := by
  subst htls
  have hS : S0 + 3344 ≤ c.S := by
    have h3 : Sc + 2096 + 128 + 232 ≤ c.S + 2688 := h3
    omega
  have U := contracts_up hRC.1 (show S0 ≤ c.S + walkFrame by omega)
  have J : JoinLib c := joinLib_of_contracts {
    placed := hp
    pre := hSP.entry
    layout := hL
    kit := .of_reads fun q hq ↦ .inr (.inl (hks q hq))
    align := hal
    malloc := U.2.2.2.2.1
    free := U.2.2.2.2.2.2.2.2.1 } hRC h hx hdf.bcmp hS
  have W : WalkMemSpecIn c.K c.rt c.S := WalkMem.walkMem_placed (fns := walkMemCode.map fun b ↦ ("", b)) hRC hal' (by
      rw [List.map_map]
      exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩) (fun f hf ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
      exact h.walk b hb) hS
  exact ⟨.of_contracts J W hRC h.merge (h.finish hx) (h _ (by scode)) hdf.bcmp (by omega) (by omega) h2 (by unfold workerFrame; omega) h3 rfl hfit hro hrd,
    .of_contracts hRC hdf.pool rfl (h _ (by scode)) htab J.counts.own (gpowNew_of_contracts hRC h hS) (workerPlaced_of_codes h hx hal') h1 h2 h3 henv⟩

/-- **P.06, clause 2** (changed form). From `segments::run`'s entry, or from the loop's head of a later pass, the machine reaches the launch (2006) with `LaunchSeed` and the pool as `PoolAt` says, or ends at a failed allocation.
Differences from the frozen clause 2, each a premise or a form:
- environment: `∃ W, c.E = topoEnv W` with `ReadsOff c` (the dispatch writes none that the call reads) in place of `SeedDispatchEnv c`, which writes `TOPOLOGY` and also reads it, so `ReadsOff` is false of it (`not_readsOff`). Caller's assumption;
- `StartPre c` for `SegRunPre`: two facts more of the caller's entry (`tabReads`, `planOff`); `RoOff c`: the call's read-only bytes are off the pool and what a dispatch writes; `PoolRest`: the pool's state at the entry (used only for the entry arm);
- `ScratchDtpoff off`, `NoWrap (addrOf topologyLabel) 20`, the alignments `runRoData` and `lcpi0`, `lcpi1` (16), `extraCode ⊆ fns.map Prod.snd`: facts of the linked file and the loader;
- stack: `Sc` is a claim's stack: `libcStack + 6128 ≤ Sc`, `Sc + workerFrame ≤ workerStack`, and room under the call for the worker, the drain and the dispatch; the frozen `libcStack + 3344 ≤ c.S` follows from these;
- `LoopBy s` (the bounds of the model's state by steps: counts and sizes) in place of `CountsBy s`; the entry arm does not say `steps = 0`;
- later pass: `Head c s es bl σ tb entry` in place of `Base`, `CountsBy`, `GoOk`, `ObjsAt`: those do not say the pool's state `PoolAt` nor the frame's words;
- stops: `AllocAbort` as for clause 1. -/
def LaunchClause (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  RuntimeContracts rt libcStack workerStack tls cell off →
  (addrOf ".LCPI195_0").toNat % 32 = 0 →
  (addrOf ProverX64V3Clmul.Hints.tableLabel).toNat % 8 = 0 →
  PinnedCalleePlacement fns workerCode → extraCode ⊆ fns.map Prod.snd → DfKept →
  (∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0) →
  ((addrOf lcpi0).toNat % 16 = 0 ∧ (addrOf lcpi1).toNat % 16 = 0) → NoWrap (addrOf topologyLabel) 20 → ScratchDtpoff off →
  ∀ (c : SegRun.Top.Ctx) (Sc : Nat) (s t v : WalkState GPow) (p : Prediction Arg) (n : Nat) (entry : MachineState),
    c.rt = rt → c.σ0.tls 0 = tls →
    libcStack + 6128 ≤ Sc → Sc + workerFrame ≤ workerStack → Sc + workerFrame + drainFrame + 232 ≤ c.S + walkFrame →
    Placed SegmentsRun.code c.k → NoWrap c.pl 48 → (∃ W, c.E = topoEnv W) → ReadsOff c → RoOff c → (∀ q, c.KSreads q → c.K.reads q) →
    StartPre c → PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem → LoopBy s →
    (s = c.x0 ∧ entry.data = c.m0 ∧ entry.pc = Host.addrOf c.k ∨ ∃ es bl σ tb, Head c s es bl σ tb entry) →
    Walk (execDriver c.plan).toInterp .first s (.ok (true, t)) →
    prep (execDriver c.plan) c.threads t (.ready p n v) →
    Eventually (step1 Host.exe) (fun st ↦ AllocAbort st ∨
      ∃ es bl own σ tb ob, LaunchSeed c s t ((execDriver c.plan).prepare v (reach p n)) p n es bl own σ tb ob st ∧ PoolAt c σ tb (bl ++ own) st.data.dmem) entry

/-- **`LaunchClause` with `LibDf` in the place of `DfKept`**: `bcmp` and the two setups return with the direction flag clear. -/
def LaunchClauseLibDf (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  RuntimeContracts rt libcStack workerStack tls cell off →
  (addrOf ".LCPI195_0").toNat % 32 = 0 →
  (addrOf ProverX64V3Clmul.Hints.tableLabel).toNat % 8 = 0 →
  PinnedCalleePlacement fns workerCode → extraCode ⊆ fns.map Prod.snd → ProverX64V3Clmul.DispKit.LibDf rt libcStack tls off →
  (∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0) →
  ((addrOf lcpi0).toNat % 16 = 0 ∧ (addrOf lcpi1).toNat % 16 = 0) → NoWrap (addrOf topologyLabel) 20 → ScratchDtpoff off →
  ∀ (c : SegRun.Top.Ctx) (Sc : Nat) (s t v : WalkState GPow) (p : Prediction Arg) (n : Nat) (entry : MachineState),
    c.rt = rt → c.σ0.tls 0 = tls →
    libcStack + 6128 ≤ Sc → Sc + workerFrame ≤ workerStack → Sc + workerFrame + drainFrame + 232 ≤ c.S + walkFrame →
    Placed SegmentsRun.code c.k → NoWrap c.pl 48 → (∃ W, c.E = topoEnv W) → ReadsOff c → RoOff c → (∀ q, c.KSreads q → c.K.reads q) →
    StartPre c → PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem → LoopBy s →
    (s = c.x0 ∧ entry.data = c.m0 ∧ entry.pc = Host.addrOf c.k ∨ ∃ es bl σ tb, Head c s es bl σ tb entry) →
    Walk (execDriver c.plan).toInterp .first s (.ok (true, t)) →
    prep (execDriver c.plan) c.threads t (.ready p n v) →
    Eventually (step1 Host.exe) (fun st ↦ AllocAbort st ∨
      ∃ es bl own σ tb ob, LaunchSeed c s t ((execDriver c.plan).prepare v (reach p n)) p n es bl own σ tb ob st ∧ PoolAt c σ tb (bl ++ own) st.data.dmem) entry

/-- **`LaunchClauseLibDf` holds**, from `libs_of_entry`, `segRun_head` and `head_launched`. -/
theorem launchClause_libDf {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {libcStack workerStack off : Nat} {tls cell : BitVec 64} :
    LaunchClauseLibDf fns rt libcStack workerStack tls cell off := by
  intro hRC hal' htab hpin hin hdf hal hlcpi hnw hfit c Sc s t v p n entry hrt htls h1 h2 h3 hp hpl henv hrd hro hks hSP hpool hLoop hstart hw hpr
  have hx : ExtraPlaced := .of_inventory hin hpin.2
  have hseg : SegRunPlaced := fun b hb ↦ by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (hpin.1 (segRunCode_sub hb))
    exact hpin.2 g hg
  subst hrt
  have so0 := Leave.Sofar.entry hSP
  have hL : Layout c := (entryFacts hSP.toSegRunPre hks hpl hnw (.inl rfl) so0 hlcpi).layout
  obtain ⟨L0, F⟩ := libs_of_entry hRC hseg hx hdf hal hal' htab h1 h2 h3 hp hSP hL hks hfit hro hrd henv htls
  rcases hstart with ⟨rfl, hd, hpc⟩ | ⟨es, bl, σ, tb, hh⟩
  · obtain ⟨d, pc⟩ := entry
    cases hd
    cases hpc
    have hS : libcStack ≤ c.S := by
      have h3' : Sc + 2096 + 128 + 232 ≤ c.S + 2688 := h3
      omega
    refine (segRun_head hp hSP hL hRC.1 hS htls.symm hpool).bind fun st1 h1' ↦ ?_
    obtain ⟨σ, hh, -⟩ := h1'
    exact head_launched L0 F hLoop hw hpr ⟨[], c.bl0, σ, c.tb0, hh⟩
  · exact head_launched L0 F hLoop hw hpr ⟨es, bl, σ, tb, hh⟩

/-- **It holds**, from its own premises only: `launchClause_libDf`, with `LibDf` from the contracts and `DfKept`. -/
theorem launchClause {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {libcStack workerStack off : Nat} {tls cell : BitVec 64} :
    LaunchClause fns rt libcStack workerStack tls cell off :=
  fun hRC hal' htab hpin hin hdf ↦ launchClause_libDf hRC hal' htab hpin hin (.of_contracts hdf hRC)

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRunCode_sub
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.libs_of_entry
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.launchClause
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.launchClause_libDf
