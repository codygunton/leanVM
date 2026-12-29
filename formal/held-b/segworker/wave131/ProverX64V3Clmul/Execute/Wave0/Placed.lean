import ProverX64V3Clmul.Execute.Wave0.A2Supply
import ProverX64V3Clmul.Execute.Wave0.Joined
import ProverX64V3Clmul.Execute.Wave0.WorkerCode

/-!
# P.06, clause 3: the claim's callees from the clause's own placement (x86-64)

`claimCallees_of`: `ClaimCallees` from `PinnedCalleePlacement fns workerCode`, the alignment of `place_value`'s constant and a claim's stack, all premises of the
clause, and `ExtraPlaced`: the placed functions that the frozen lists do not name.
`ready_joins_placed`: `ready_joins` with every callee's contract from the clause's placement and `RuntimeContracts`.
-/

namespace Wave0.Execution

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (ClaimCallees claim_callees)

/-- **`hcal`'s producer**, at the stack that `ClaimRoom'` leaves a claim. -/
theorem claimCallees_of [Host] {rt : Runtime} {libcStack workerStack Sd S : Nat} {tls cell : BitVec 64} {off : Nat} {c : SegRun.Top.Ctx}
    {fns : List (Kraken.Label × List Directive)} (hRC : RuntimeContracts rt libcStack workerStack tls cell off) (hrt : c.rt = rt)
    (h : PinnedCalleePlacement fns workerCode) (hal : (addrOf ".LCPI195_0").toNat % 32 = 0) (hx : ExtraPlaced) (hroom : ClaimRoom' libcStack workerStack Sd S) :
    ClaimCallees c (Sd - SegRun.workerFrame) := by
  obtain ⟨⟨⟨hbud, -⟩, -⟩, -⟩ := hRC
  obtain ⟨r1, -⟩ := hroom
  exact claim_callees (workerPlaced_of h hal hx) (by rw [hrt]; omega)

/-- **From `Ready` (1873) to the joined segments, at `execute_once`'s call**: `ready_joins`, the callees' contracts from the clause's placement and the C library's. -/
theorem ready_joins_placed [Host] {rt : Runtime} {libcStack workerStack Sd off kw n : Nat} {tls cell : BitVec 64} {c e : SegRun.Top.Ctx} {W : BitVec 64 → Prop}
    {fns : List (Kraken.Label × List Directive)} {s t yp s' : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow}
    {p : ProverAsm.Model.Segments.Prediction ProverAsm.Model.Segments.Arg} {es : List ProverAsm.Model.Trace.Emit}
    {bl own : List ProverAsm.Statement.TranscriptTier.Region} {σ : RtState} {tb : Option ProverX64V3Clmul.Hints.GPowHdr} {st : MachineState}
    {gs : List ProverAsm.Model.Segments.SegOut} (hc : c = e.withW W) (hRC : RuntimeContracts rt libcStack workerStack tls cell off)
    (h : PinnedCalleePlacement fns workerCode) (hx : ExtraPlaced) (hal : (addrOf Hints.tableLabel).toNat % 8 = 0) (hal' : (addrOf ".LCPI195_0").toNat % 32 = 0) (hdk : DfKept)
    (hrt : c.rt = rt) (htls : c.σ0.tls 0 = tls) (hp : Placed SegmentsRun.code c.k) (hps : Placed ExecuteRunClosure0.code kw) (hpl : NoWrap c.pl 48)
    (hRo : SegRun.Top.RoOff c) (hr : SegRun.Top.ReadsOff c) (hoff : ScratchDtpoff off) (hks : ∀ q, c.KSreads q → c.K.reads q)
    (h0 : ExecOnce.SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0) (hL : SegRun.Top.Layout c)
    (hroom : ClaimRoom' libcStack workerStack Sd (c.S + WalkMem.walkFrame)) (hcnt : SegRun.Top.Prep.CountsBy s)
    (hR : SegRun.Top.Ready c s t yp p n es bl own σ tb st) (hP : SegRun.Top.PoolAt c σ tb (bl ++ own) st.data.dmem)
    (hrun : ProverAsm.Model.Segments.RunSegs (ProverAsm.Model.Segments.segMachine c.plan) p (SegRun.Top.Pass.bs n c.threads) 0 yp (some (s', gs))) :
    Eventually (step1 Host.exe) (fun st1 ↦ SegRun.Top.Prep.JoinStop st1 ∨
      (∃ bl' own' σ' tb' ob, JoinedEvents c s t yp p n es bl' own' σ' tb' ob gs st1 ∧ SegRun.Top.SiteIn c σ' tb' (bl' ++ own') st1.data.dmem ∧
        ExecOnce.LinksStatic st1.data.dmem c.ma) ∨ ProverX64V3Clmul.DispKit.ColdStop st1 ∨
      ∃ σ0 σ1 pn launch ob, c.At 2006 launch ∧ ColdSetupAt c σ0 σ1 pn launch st1 ∧ Eventually (step1 Host.exe) (fun st' ↦ SegRun.Top.Prep.JoinStop st' ∨
        ∃ bl' own' σ' tb', JoinedEvents (c.rebase σ1 pn) s t yp p n es bl' own' σ' tb' ob gs st' ∧
          SegRun.Top.SiteIn (c.rebase σ1 pn) σ' tb' (bl' ++ own') st'.data.dmem ∧ ExecOnce.LinksStatic st'.data.dmem c.ma) st1) st := by
  have hS : libcStack + 3344 ≤ c.S := by
    obtain ⟨r1, -, r3⟩ := hroom
    unfold WalkMem.walkFrame at r3
    omega
  have A := a2Lib_of_clause hRC h hdk hrt hS
  exact ready_joins hc hRC hal hdk hrt htls hp hps hpl hRo hr hoff hks h0 hL (fun c' h' ↦ claimCallees_of (c := c') hRC h' h hal' hx hroom) hroom A.own A.alloc
    (contracts_up hRC.1 (show libcStack ≤ c.S + WalkMem.walkFrame by omega)).1 (gpowNew_of_clause hRC h hrt hS) hcnt hR hP hrun

end Wave0.Execution

#guard_axioms Wave0.Execution.claimCallees_of
#guard_axioms Wave0.Execution.ready_joins_placed
