import ProverX64V3Clmul.Execute.SegRun.Top.OnceCallees
import ProverX64V3Clmul.Execute.Wave0.ClaimsJoin

/-!
# PROPOSED form of `completedEvents`' second clause, and its proof (x86-64)

`SeedLaunch` is clause 2 of the frozen `completedEvents` (`Execution.lean`, sha256 `bf20649f8ba4…`), its text copied, with these premises more:

- the image: the 16-byte alignment of `segments::run`'s constant pools (E39), `TOPOLOGY` does not wrap, and `extraCode` is in the inventory `fns` (E40, E42);
- the call: fewer than `2 ^ 64` threads (the code adds `TOPOLOGY`'s two counts in 64 bits), `TOPOLOGY` is off `TABLE`, the plan's first word is off `TABLE` and off what the call writes;
- both arms: the lists of the model's state are within its steps (`SizesBy`; E31, E33);
- the arm at the loop's head (44; E38): no block of the function's own, the frame's words (`HeadSlots`), and `segments::run`'s precondition for the state there.

The clause has no premise on the pool, and the proof has none: the environment is the frozen one, which reads what it writes (`not_readsOff`), so the pool's state (`PoolAt`) is not
asked of it. The frozen clause is not proved here, and no credit on it follows.
-/

namespace Wave0.Execution

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (Input SliceAt AtAllocFailure OutputWritten)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (Plan Mem Run WalkState ExecError maxCells planNew walk)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine execDriver mergeAll reach prep Walk
  segmentCount parLo)
open ProverAsm.Model.Trace (Emit)
open LeanVM.Semantics (KeccakState)
open ProverX64V3Clmul
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.DispKit (ColdStop)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top

open ProverAsm.Model.Segments (SizesBy)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (pass_ready lib_of_entry walkFails_of_mem)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (StartPre)

/-- A code is in `workerCode`. -/
local macro "wcode" : tactic => `(tactic| simp only [dispatchCode, errorFormatCode, mergeCode, walkCode, workerCode, List.mem_append, List.mem_cons, true_or, or_true])

/-- **The bodies that `segments::run` reaches are in the frozen list.** -/
theorem segRunPlaced_of [Host] {fns : List (Kraken.Label × List Directive)} (h : PinnedCalleePlacement fns workerCode) : SegRunPlaced := by
  have P : ∀ {b : List Directive}, b ∈ workerCode → ∃ k, NativeRustcX64.Placed b k := placed_of h
  unfold SegRunPlaced
  simp only [segRunCode, WalkMem.walkMemCode, WalkMem.walkHintsCode, WalkMem.walkFmtCode, Merge.mergeFnCodes, List.cons_append, List.nil_append,
    List.forall_mem_cons]
  repeat' apply And.intro
  all_goals first
    | exact P (by wcode)
    | exact fun _ h ↦ absurd h List.not_mem_nil

/-- **P.06, clause 2** (proposed): see the module's docstring for each difference from the frozen text. -/
def SeedLaunch [Host] (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  RuntimeContracts rt libcStack workerStack tls cell off →
  (addrOf ".LCPI195_0").toNat % 32 = 0 →
  (addrOf ProverX64V3Clmul.Hints.tableLabel).toNat % 8 = 0 →
  (∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0) → NoWrap (addrOf topologyLabel) 20 →
  PinnedCalleePlacement fns workerCode → extraCode ⊆ fns.map Prod.snd → DfKept →
  ∀ (c : SegRun.Top.Ctx) (s t v : WalkState GPow) (p : Prediction Arg) (n : Nat) (entry : MachineState),
    c.rt = rt → c.σ0.tls 0 = tls → libcStack + 3344 ≤ c.S → Placed SegmentsRun.code c.k →
    NoWrap c.pl 48 → SeedDispatchEnv c → (∀ q, c.KSreads q → c.K.reads q) →
    ExecOnce.SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0 →
    c.threads < 2 ^ 64 → (∀ q, c.E.reads c.m0 q → ¬ ProverX64V3Clmul.Hints.TableMem c.tb0 q) →
    (∀ q, InRange c.pl 8 q → ¬ ProverX64V3Clmul.Hints.TableMem c.tb0 q ∧ ¬ WalkMem.WalkW c.m0 c.bl0 q) →
    (s = c.x0 ∧ c.x0.2.1.steps = 0 ∧ SizesBy c.x0 ∧ entry.data = c.m0 ∧ entry.pc = Host.addrOf c.k ∨
      ∃ es bl own σ tb, Base c 44 σ (bl ++ own) tb entry ∧ Prep.CountsBy s ∧
        Cont c s ∧ ContE c s es ∧
        GoOk c s (c.es0 ++ es) ∧ WalkMem.ObjsAt c.K entry.data.dmem c.ma c.ra c.la s
          (c.es0 ++ es) bl ∧ own = [] ∧ SizesBy s ∧
        HeadSlots c (c.σ0.tls 0 + addrOf inTaskDtpoffLabel) entry.data.dmem ∧
        ExecOnce.SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads s (c.es0 ++ es) bl tb (c.virt entry.data.dmem)) →
    Walk (execDriver c.plan).toInterp .first s (.ok (true, t)) →
    prep (execDriver c.plan) c.threads t (.ready p n v) →
    Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨
      ∃ es bl own σ tb ob, LaunchSeed c s t ((execDriver c.plan).prepare v (reach p n))
        p n es bl own σ tb ob st) entry

/-- **It holds**, from its own premises only. -/
theorem seedLaunch [Host] {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {libcStack workerStack off : Nat} {tls cell : BitVec 64} :
    SeedLaunch fns rt libcStack workerStack tls cell off := by
  intro hRC hal' _ hal htn hpin hin hdk c s t v p n entry hrt htls hS hp hpl hEnv hks h0 hT hTab hOff harm hw hpr
  subst hrt
  have hn : ¬ ReadsOff c := not_readsOff hEnv rfl rfl
  have hst : StartPre c := { h0 with tabReads := hTab, planOff := hOff }
  have hx : ExtraPlaced := .of_inventory hin hpin.2
  have hsr := segRunPlaced_of hpin
  have L : Serial.Lib c := lib_of_entry hp hst hks hpl htn hal hRC.1 (by omega)
  have J := joinLib_of_contracts L hRC hsr hx hdk hS
  have W : Serial.WalkFails c := walkFails_of_mem (WalkMem.walkMem_placed (fns := WalkMem.walkMemCode.map fun b ↦ ("", b)) hRC hal' (by
    rw [List.map_map]
    exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩) (fun f hf ↦ by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
    exact hsr.walk b hb) hdk hS)
  -- from the loop's head on, the two arms are one
  have key : ∀ {es : List Emit} {bl : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState}, Head c s es bl σ tb st → SizesBy s → Prep.CountsBy s →
      Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨ ∃ es bl own σ tb ob, LaunchSeed c s t ((execDriver c.plan).prepare v (reach p n)) p n es bl own σ tb ob st) st :=
    fun h hz hcnt ↦ (pass_ready J W hz hw hpr ⟨_, _, _, _, h⟩).bind fun st1 h1 ↦ by
      rcases h1 with h1 | ⟨es', bl, own, σ, tb, hR, hP⟩
      · exact .done _ (.inl h1)
      · refine (Prep.ready_toLaunch hp L.layout J.counts.own J.counts.alloc (contracts_up hRC.1 (show libcStack ≤ c.S + WalkMem.walkFrame by omega)).1
          (gpowNew_of_contracts hRC hsr hS) hR hP).mono fun st2 h2 ↦ ?_
        rcases h2 with h2 | ⟨bl1, own1, σ1, it, bp, ob, hm, pg, hLa, hP1, hr, hF, hK, hbx, h112⟩
        · exact .inl h2
        · exact .inr ⟨es', bl1, own1, σ1, tb, ob, (seed_of_ready L.layout hcnt hLa hP1 hr hF hK hbx h112).1⟩
  rcases harm with ⟨rfl, h1, hz, h2, h3⟩ | ⟨es, bl, own, σ, tb, hb, hcnt, hc, hcE, -, -, rfl, hz, hs, hpre⟩
  · obtain ⟨m, pc⟩ := entry
    obtain rfl : m = c.m0 := h2
    obtain rfl : pc = Host.addrOf c.k := h3
    have hcnt : Prep.CountsBy c.x0 := ⟨fun k ↦ by
      have h4 := h0.counts.1.1 k
      have h5 := h0.counts.1.2.1
      rw [h1] at h5
      omega, by rw [h1]; exact Nat.zero_le _⟩
    exact (segRun_head hp hst L.layout hRC.1 (by omega) htls.symm ⟨fun h ↦ (hn h).elim, fun h ↦ (hn h).elim, fun h ↦ (hn h).elim, hT⟩).bind fun st1 ⟨_, h, _⟩ ↦ key h hz hcnt
  · rw [List.append_nil] at hb
    exact key ⟨hb, hpre, ⟨_, hs⟩, ⟨fun h ↦ (hn h).elim, hs.inTask, fun h ↦ (hn h).elim, fun h ↦ (hn h).elim, hT⟩, hc, hcE⟩ hz hcnt

end Wave0.Execution

#guard_axioms Wave0.Execution.segRunPlaced_of
#guard_axioms Wave0.Execution.seedLaunch
