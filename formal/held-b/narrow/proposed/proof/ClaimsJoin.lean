import ProverX64V3Clmul.Execute.Wave0.Placed

/-!
# PROPOSED form of `completedEvents`' third clause, and its proof (x86-64)

`ClaimsJoin` is clause 3 of the frozen `completedEvents` (`Execution.lean`, sha256 `bf20649f8ba4…`), its text copied, with these changes only:

- the pool set up: `IN_TASK` is clear at 2006 (E34);
- no pool: the environment writes the dispatcher's scratch line (E35);
- `ClaimRoom'`: 160 bytes more for a claim (S3); `JoinStop`: an allocation failure's entry, whatever RDI is (E26);
- `extraCode`: the functions of a claim that `workerCode` does not name are in the inventory `fns` (E40), whose functions `PinnedCalleePlacement` places.

The environment is the frozen one, `SeedDispatchEnv`: it writes `TOPOLOGY`, which it also reads. `not_readsOff`: so the facts that `finish` takes of the pool (`PoolHeld`)
are not asked of it. The frozen clause is not proved here, and no credit on it follows.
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

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop)

/-- **The frozen environment reads what it writes** (`TOPOLOGY`). `h1`, `h2`: a call with `e`'s environment and entry, as `e.rebase` is. -/
theorem not_readsOff [Host] {c e : SegRun.Top.Ctx} (hE : SeedDispatchEnv e) (h1 : c.E = e.E) (h2 : c.m0 = e.m0) : ¬ ReadsOff c := fun h ↦ by
  have hq : InRange (addrOf topologyLabel) topoBytes (addrOf topologyLabel) := by
    show (addrOf topologyLabel - addrOf topologyLabel).toNat < 20
    rw [BitVec.sub_self]
    decide
  obtain ⟨k1, k2⟩ := seed_env_topology hE hq
  exact h c.m0 _ (by rw [h1]; exact k2 _) (.inl (by rw [h1, h2]; exact k1))

/-- **What a dispatch writes in a process with no pool is in the frozen environment**, but for the dispatcher's line (`hl`). -/
theorem coldWr_seed [Host] {c : SegRun.Top.Ctx} {off : Nat} {line : BitVec 64 × Nat} (hE : SeedDispatchEnv c) (hoff : ScratchDtpoff off)
    (hl : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q) (q : BitVec 64)
    (h : ColdWr (c.σ0.tls 0) c.threads off line q) : c.E.writes c.m0 q := by
  rcases h with h | ⟨l, hm, h⟩ | h | h
  · obtain ⟨_, _, -, -, e1, e⟩ := hE
    rw [e]
    exact .inr (e1 ▸ h)
  · obtain ⟨_, _, -, -, -, e⟩ := hE
    rw [e]
    exact .inl (.inl ⟨(addrOf l.1, l.2), List.mem_map.mpr ⟨l, List.mem_append_right _ hm, rfl⟩, h⟩)
  · obtain ⟨_, _, -, -, e1, e⟩ := hE
    rw [e]
    rw [ProverAsm.Contract.Prove.EntryImage.scratchCell_obj hoff, e1] at h
    exact .inl (.inr (.inl ⟨_, List.mem_map.mpr ⟨(scratchDtpoffLabel, scratchCellBytes), List.mem_cons_self, rfl⟩, h⟩))
  · exact hl q h

/-- **P.06, clause 3** (proposed): see the module's docstring for each difference from the frozen text. -/
def ClaimsJoin [Host] (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  RuntimeContracts rt libcStack workerStack tls cell off →
  (addrOf ".LCPI195_0").toNat % 32 = 0 →
  (addrOf ProverX64V3Clmul.Hints.tableLabel).toNat % 8 = 0 →
  PinnedCalleePlacement fns workerCode → extraCode ⊆ fns.map Prod.snd → DfKept →
  ∀ (c : SegRun.Top.Ctx) (kw : Nat) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState)
    (ob : BitVec 64) (s' : WalkState GPow) (gs : List SegOut),
    c.rt = rt → σ.tls 0 = tls → libcStack + 3344 ≤ c.S →
    Placed SegmentsRun.code c.k → Placed ExecuteRunClosure0.code kw →
    Kraken.label! ExecuteRunClosure0.entryLabel = Host.addrOf kw →
    NoWrap c.pl 48 → SeedDispatchEnv c → (∀ q, c.KSreads q → c.K.reads q) →
    ExecOnce.SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0 →
    LaunchSeed c s t yp p n es bl own σ tb ob st →
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
    (let joined := fun (c' : SegRun.Top.Ctx) (st' : MachineState) ↦ JoinStop st' ∨
       ∃ bl' own' σ' tb', JoinedEvents c' s t yp p n es bl' own' σ' tb' ob gs st'
     (∀ P l, PoolSite c P σ l tb (bl ++ own) st.data.dmem →
       P.tbs 0 = tls → P.cell = cell → P.off = off →
       WarmDispatchFrame c P σ l st.data.dmem →
       WordAt st.data.dmem (tls + addrOf inTaskDtpoffLabel) 1 0 →
       ClaimReadsHeld c st.data.dmem (QuietRo (site c P σ l st.data.dmem))
         (site c P σ l st.data.dmem).Still →
       ClaimRoom' libcStack workerStack P.Sd (c.S + WalkMem.walkFrame) →
       Eventually (step1 Host.exe) (joined c) st) ∧
     (∀ I line Sd, ColdSite I c σ tls off line st.data.dmem →
       ColdHeld c σ tls line tb (bl ++ own) st.data.dmem →
       ClaimReadsHeld c st.data.dmem (Plain c σ tls line st.data.dmem)
         (Plain c σ tls line st.data.dmem) →
       WordAt st.data.dmem (tls + addrOf inTaskDtpoffLabel) 1 0 →
       (∀ q, ColdSetupWrites tls c.threads q →
         c.E.writes c.m0 q ∧ ¬ ProverX64V3Clmul.Hints.TableMem tb q ∧
         ¬ c.E.reads (c.virt st.data.dmem) q ∧ ¬ RoByte c q) →
       (∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q) →
       ClaimRoom' libcStack workerStack Sd (c.S + WalkMem.walkFrame) →
       Eventually (step1 Host.exe) (fun warm ↦ ColdStop warm ∨
         ∃ σ1 pn, ColdSetupAt c σ σ1 pn st warm ∧
           Eventually (step1 Host.exe) (joined (c.rebase σ1 pn)) warm) st))

/-- **It holds**, from its own premises only. -/
theorem claimsJoin [Host] {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {libcStack workerStack off : Nat} {tls cell : BitVec 64} :
    ClaimsJoin fns rt libcStack workerStack tls cell off := by
  intro hRC hal' hal hpin hin hdk c kw s t yp p n es bl own σ tb st ob s' gs hrt htls _ hp hps _ hpl hEnv hks h0 hS hrun
  have hx : ExtraPlaced := .of_inventory hin hpin.2
  obtain ⟨W, hE⟩ : ∃ W, c.E = ExecOnce.topoEnv W := by
    obtain ⟨_, _, -, -, -, e⟩ := id hEnv
    exact ⟨_, e⟩
  refine ⟨fun P l A h1 h2 h3 hF hclear hR hroom ↦ ?_, fun I line Sd C held hR hit hW hl hroom ↦ ?_⟩
  · exact (warm_joins hRC hal hrt htls hp hps hpl hE hks h0 hS hrun A (fun q hq ↦ .inl (hF q (siteW_warm hq))) (fun h ↦ (not_readsOff hEnv rfl rfl h).elim)
      h1 h2 h3 hR hroom hclear (claimCallees_of hRC hrt hpin hal' hx hroom)).mono fun _ h ↦ h.imp_right fun ⟨bl', own', σ', tb', h, _⟩ ↦ ⟨bl', own', σ', tb', h⟩
  · have ht : c.σ0.tls 0 = tls := (congrFun hS.1.sofar.threads.1 0).symm.trans htls
    exact (cold_joins hRC hal hdk hrt htls hp hps hpl hE hks h0 hS hrun C held hR hit hW hroom (fun q hq ↦ coldWr_seed hEnv C.cold.loader.scratch hl q (ht.symm ▸ hq))
      (fun {σ1 pn _} _ ↦ claimCallees_of (c := c.rebase σ1 pn) hRC hrt hpin hal' hx hroom)).mono fun _ h ↦ h.imp_right fun ⟨σ1, pn, h1, h2⟩ ↦
        ⟨σ1, pn, h1, h2.mono fun _ h ↦ h.imp_right fun ⟨bl', own', σ', tb', h, _⟩ ↦ ⟨bl', own', σ', tb', h⟩⟩

end Wave0.Execution

#guard_axioms Wave0.Execution.not_readsOff
#guard_axioms Wave0.Execution.claimsJoin
