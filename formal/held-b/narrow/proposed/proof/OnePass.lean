import ProverX64V3Clmul.Execute.Wave0.Proposed

/-!
# One pass of `segments::run` with a dispatch, at the call's OWN write set (x86-64)

The real call's environment writes exactly what a dispatch writes of the pool that is there (`OwnCall`; `pool_exact`), not the frozen `DispatchWrites`. There the cuts of P.06 and P.07 compose:

- `ownCall_of_share`: what `execute_once` gives at the call (`CallShare`) is an `OwnCall`;
- `pass_at_head`: from the loop's head (44) of ANY pass of such a call to `finish`'s entry (3625), through 1873, 2006, 2028 (a cold process) and 2131;
- `first_pass`: the same from directive 0.

The receipts between the cuts are the frozen ones: `LaunchSeed`, `ColdSetupAt`, `JoinedEvents`. The way from 3625 to the loop's head, and the passes after a cold setup, are the landed
`segRun_libs`, `segRun_once`.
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

open ProverAsm.Model.Segments (SizesBy LinksBy)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (pass_ready lib_of_entry walkFails_of_mem)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (StartPre)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld)

/-- **A call of `segments::run` with its own write set**: its environment writes what a dispatch writes of the pool in memory at the call, no more and no less (`PoolCall`). -/
structure OwnCall [Host] (c : SegRun.Top.Ctx) (cell : BitVec 64) (off Sd : Nat) : Prop where
  env : ∃ (e : SegRun.Top.Ctx) (W : BitVec 64 → Prop), c = e.withW W
  pre : StartPre c
  pool : PoolCall c cell off Sd
  inTask : WordAt c.m0.dmem (c.σ0.tls 0 + addrOf inTaskDtpoffLabel) 1 0
  links : ExecOnce.LinksStatic c.m0.dmem c.ma
  roOff : RoOff c
  fit : ScratchDtpoff off

/-- The stack parts of `finish` fit the callee's stack `S`. The bound on the claims' stack is the pool site's own. -/
def PartsFit (z : StackParts) (S : Nat) : Prop := z.Sr ≤ S ∧ z.Sm ≤ S ∧ z.Sa ≤ S ∧ z.Sw ≤ z.Sap ∧ z.Sap + 232 = S

/-- **At `finish`'s entry (3625)**: the conclusion of P.07's `finishFrame`, for some blocks and some pool, with what the pool's environment writes. -/
def FinishAt [Host] (c : SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (gs : List SegOut) (z : StackParts) (fin : MachineState) : Prop :=
  ∃ es bl own σ tb P l ob obl fx sb,
    let F := finG c P σ l fin.data.dmem obl fx z
    c.At 3625 fin ∧ AtFin c s t yp p n es bl own σ tb fin ∧ AtSite c P σ l tb (bl ++ own) fin.data.dmem ∧ (ReadsOff c → PoolHeld c P σ l fin.data.dmem) ∧
      z.Fit (c.S + WalkMem.walkFrame) P.Sd ∧ F.base = ob ∧ F.L = gs.length ∧ 0 < F.L ∧ WordAt fin.data.dmem (c.R + 984#64) 8 (2 ^ 55 - 2) ∧ WalkMem.InsMatch c.plan c.prog ∧
      F.FinPre c.rt ∧ F.OutsHeap obl ∧ PassOff F c.ra ∧ F.FinEntry ∧ F.FixPre sb ∧ F.CntPre c.ra ∧ F.SrcPcs ∧ F.RowSetForm fin.data.dmem

section
variable [Host] {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {libcStack workerStack off Sd kw n : Nat} {tls cell : BitVec 64} {c e : SegRun.Top.Ctx}
  {s t v yp s' w : WalkState GPow} {p : Prediction Arg} {es : List Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState} {ob : BitVec 64}
  {gs : List SegOut} {z : StackParts}

theorem OwnCall.reads (h : OwnCall c cell off Sd) : ReadsOff c := by
  obtain ⟨⟨e, W, rfl⟩, h1, h2, -⟩ := h
  exact fun m q hq ↦ h2.reads h1 m hq

theorem OwnCall.rest (h : OwnCall c cell off Sd) : PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem := h.pool.rest h.fit h.inTask h.links

/-- **From the joined segments (2131) to `finish`'s entry (3625).** `hO`: the call is `e`, or `e` after a cold setup. -/
theorem finish_at (hRC : RuntimeContracts c.rt libcStack workerStack tls cell off) (hS : libcStack ≤ c.S) (hpl : SegRunPlaced) (hdk : DfKept) (hp : Placed SegmentsRun.code c.k)
    (he : ExecOnce.SegRunPre e.K e.E e.rt e.S e.σ0 e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.tb0 e.m0) (hks : ∀ q, e.KSreads q → e.K.reads q) (hpw : NoWrap e.pl 48)
    (hO : Origin e c) (hz : PartsFit z (c.S + WalkMem.walkFrame)) (hsz : LinksBy s) (hJ : JoinedEvents c s t yp p n es bl own σ tb ob gs st) (hs : SiteIn c σ tb (bl ++ own) st.data.dmem)
    (hr : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (hm : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = some w) :
    Eventually (step1 Host.exe) (fun fin ↦ AllocationAbort fin ∨ FinishAt c s t yp p n gs z fin) st := by
  have L := mergeLib_placed (S := c.S + WalkMem.walkFrame) hRC (by unfold WalkMem.walkFrame; omega) hpl.merge hdk
  refine (finish_frame_of_pre L hp he hks hpw hO hJ.1 hsz hJ.2.2.1 hr hm hs fun P l A ↦ ?_).mono fun _ h ↦ h.imp_right fun ⟨bl', own', σ', tb', P, l, obl, fx, sb, h⟩ ↦
    ⟨es, bl', own', σ', tb', P, l, ob, obl, fx, sb, h⟩
  obtain ⟨z1, z2, z3, z4, z5⟩ := hz
  have hsd : P.Sd + drainFrame + 232 ≤ c.S + WalkMem.walkFrame := A.1.ctx.stack.sd
  exact ⟨z1, z2, z3, by omega, z4, by omega⟩

/-- **A pass with a dispatch, from the loop's head (44) to `finish`'s entry (3625)**, at the call's own write set, whatever the pool. The model's pass: the walk to the loop's end, the prediction, the
segments' runs and their merge. With no pool the call goes on as the rebased one after the setup. The stops are those of a dispatch and of the pool's setup. -/
theorem pass_at_head (hRC : RuntimeContracts rt libcStack workerStack tls cell off) (hal' : (addrOf ".LCPI195_0").toNat % 32 = 0) (hal8 : (addrOf Hints.tableLabel).toNat % 8 = 0)
    (hal : ∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0) (htn : NoWrap (addrOf topologyLabel) 20) (hpin : PinnedCalleePlacement fns workerCode)
    (hx : ExtraPlaced) (hdk : DfKept) (hO : OwnCall c cell off Sd) (hrt : c.rt = rt) (htls : c.σ0.tls 0 = tls) (hp : Placed SegmentsRun.code c.k)
    (hps : Placed ExecuteRunClosure0.code kw) (hpl : NoWrap c.pl 48) (hks : ∀ q, c.KSreads q → c.K.reads q) (hroom : ClaimRoom' libcStack workerStack Sd (c.S + WalkMem.walkFrame))
    (hz : PartsFit z (c.S + WalkMem.walkFrame)) (h : Head c s es bl σ tb st) (hsz : SizesBy s) (hcnt : Prep.CountsBy s)
    (hw : Walk (execDriver c.plan).toInterp .first s (.ok (true, t))) (hpr : prep (execDriver c.plan) c.threads t (.ready p n v))
    (hr : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 ((execDriver c.plan).prepare v (reach p n)) (some (s', gs)))
    (hm : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = some w) :
    Eventually (step1 Host.exe) (fun fin ↦ (JoinStop fin ∨ ColdStop fin) ∨ FinishAt c s t ((execDriver c.plan).prepare v (reach p n)) p n gs z fin ∨
      ∃ σ1 pn, FinishAt (c.rebase σ1 pn) s t ((execDriver c.plan).prepare v (reach p n)) p n gs z fin) st := by
  subst hrt
  have hS : libcStack + 3344 ≤ c.S := by
    obtain ⟨r1, -, r3⟩ := hroom
    unfold WalkMem.walkFrame at r3
    omega
  have hsr := segRunPlaced_of hpin
  have h0 := hO.pre.toSegRunPre
  have L : Serial.Lib c := lib_of_entry hp hO.pre hks hpl htn hal hRC.1 (by omega)
  have J := joinLib_of_contracts L hRC hsr hx hdk hS
  have W : Serial.WalkFails c := walkFails_of_mem (WalkMem.walkMem_placed (fns := WalkMem.walkMemCode.map fun b ↦ ("", b)) hRC hal' (by
    rw [List.map_map]
    exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩) (fun f hf ↦ by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
    exact hsr.walk b hb) hdk hS)
  refine (pass_ready J W hsz hw hpr ⟨_, _, _, _, h⟩).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨es', bl, own, σ, tb, hR, hP⟩
  · exact .done _ (.inl (.inl (.inl h1.1)))
  obtain ⟨e, W, hc⟩ := hO.env
  refine (ready_joins_placed hc hRC hpin hx hal8 hal' hdk rfl htls hp hps hpl hO.roOff hO.reads hO.fit hks h0 L.layout hroom hcnt hR hP hr).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨bl', own', σ', tb', ob, hJ, hs, -⟩ | h2 | ⟨σ0, σ1, pn, launch, ob, -, ⟨⟨lv, tb0, so⟩, -, hpn, H⟩, h2⟩
  · exact .done _ (.inl (.inl h2))
  · exact (finish_at hRC (by omega) hsr hdk hp h0 hks hpl (.inl rfl) hz hsz.links hJ hs hr hm).mono fun _ h ↦ h.imp (fun h ↦ .inl (.inl h.1)) .inl
  · exact .done _ (.inl (.inr h2))
  · refine h2.bind fun st3 h3 ↦ ?_
    rcases h3 with h3 | ⟨bl', own', σ', tb', hJ, hs, -⟩
    · exact .done _ (.inl (.inl h3))
    · exact (finish_at (c := c.rebase σ1 pn) hRC (show libcStack ≤ c.S by omega) hsr hdk hp h0 hks hpl (.inr ⟨σ0, σ1, pn, lv, tb0, _, _, _, so, H, hpn, rfl⟩) hz hsz.links hJ hs hr hm).mono
        fun _ h ↦ h.imp (fun h ↦ .inl (.inl h.1)) fun h ↦ .inr ⟨σ1, pn, h⟩

/-- **The first pass, from directive 0.** -/
theorem first_pass (hRC : RuntimeContracts rt libcStack workerStack tls cell off) (hal' : (addrOf ".LCPI195_0").toNat % 32 = 0) (hal8 : (addrOf Hints.tableLabel).toNat % 8 = 0)
    (hal : ∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0) (htn : NoWrap (addrOf topologyLabel) 20) (hpin : PinnedCalleePlacement fns workerCode)
    (hx : ExtraPlaced) (hdk : DfKept) (hO : OwnCall c cell off Sd) (hrt : c.rt = rt) (htls : c.σ0.tls 0 = tls) (hp : Placed SegmentsRun.code c.k)
    (hps : Placed ExecuteRunClosure0.code kw) (hpl : NoWrap c.pl 48) (hks : ∀ q, c.KSreads q → c.K.reads q) (hroom : ClaimRoom' libcStack workerStack Sd (c.S + WalkMem.walkFrame))
    (hz : PartsFit z (c.S + WalkMem.walkFrame)) (hsz : SizesBy c.x0) (hcnt : Prep.CountsBy c.x0)
    (hw : Walk (execDriver c.plan).toInterp .first c.x0 (.ok (true, t))) (hpr : prep (execDriver c.plan) c.threads t (.ready p n v))
    (hr : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 ((execDriver c.plan).prepare v (reach p n)) (some (s', gs)))
    (hm : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = some w) :
    Eventually (step1 Host.exe) (fun fin ↦ (JoinStop fin ∨ ColdStop fin) ∨ FinishAt c c.x0 t ((execDriver c.plan).prepare v (reach p n)) p n gs z fin ∨
      ∃ σ1 pn, FinishAt (c.rebase σ1 pn) c.x0 t ((execDriver c.plan).prepare v (reach p n)) p n gs z fin) ⟨c.m0, Host.addrOf c.k⟩ := by
  have hS : libcStack ≤ c.S := by
    obtain ⟨r1, -, r3⟩ := hroom
    unfold WalkMem.walkFrame at r3
    omega
  have L : Serial.Lib c := lib_of_entry hp hO.pre hks hpl htn hal (hrt ▸ hRC.1) hS
  exact (segRun_head hp hO.pre L.layout (hrt ▸ hRC.1) hS htls.symm hO.rest).bind fun st1 ⟨_, h, _⟩ ↦
    pass_at_head hRC hal' hal8 hal htn hpin hx hdk hO hrt htls hp hps hpl hks hroom hz h hsz hcnt hw hpr hr hm

/-- **What `execute_once` gives at its call of `segments::run` is a call with its own write set** (`ExecOnce.seed_run`, `seed_end`): the pool that is in memory there, also one that `Plan::new` has
just set up. -/
theorem ownCall_of_share {G G' : BitVec 64 → Prop} {σs r : RtState} {ms m : MachineData} {S T k : Nat} {R : BitVec 64 → Prop} {plan : Plan} {prog : LeanVM.Semantics.LeanIsaProgram}
    {x : WalkState GPow} {hd : Option GPowHdr} (h : ExecOnce.CallShare tls cell off σs ms G S T r hd m R bl)
    (hP : ∀ W : BitVec 64 → Prop, (∀ q, W q → G' q) → ExecOnce.SegRunPre (fixedKit R rowsHeld) (ExecOnce.topoEnv W) rt S r plan prog T x [] bl hd m)
    (hG : ∀ q, G q → G' q) (hSd : Sd + drainFrame + 232 ≤ S + WalkMem.walkFrame) :
    ∃ c : SegRun.Top.Ctx, (c.K = fixedKit R rowsHeld ∧ c.KSreads = R ∧ c.rt = rt ∧ c.S = S ∧ c.σ0 = r ∧ c.plan = plan ∧ c.prog = prog ∧ c.threads = T ∧ c.x0 = x ∧ c.es0 = [] ∧
      c.bl0 = bl ∧ c.tb0 = hd ∧ c.m0 = m ∧ c.k = k) ∧ c.σ0.tls 0 = tls ∧ OwnCall c cell off Sd := by
  let e0 : SegRun.Top.Ctx := { K := fixedKit R rowsHeld, KSreads := R, KSentries := fun _ _ _ ↦ True, E := ExecOnce.topoEnv fun _ ↦ False, rt := rt, S := S, σ0 := r, plan := plan,
                               prog := prog, threads := T, x0 := x, es0 := [], bl0 := bl, tb0 := hd, m0 := m, k := k }
  obtain ⟨W, -, h1, h2, h3, h4, h5, h6, h7⟩ := pool_of_call (c := e0) (Sd := Sd) h hP hG hSd
  exact ⟨e0.withW W, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h6, ⟨⟨e0, W, rfl⟩, h1, h2, h3.clear h5, h.links, h4, h7⟩⟩

end

end Wave0.Execution

#guard_axioms Wave0.Execution.finish_at
#guard_axioms Wave0.Execution.pass_at_head
#guard_axioms Wave0.Execution.first_pass
#guard_axioms Wave0.Execution.ownCall_of_share
