module

public import ProverX64V3Clmul.Shim.P08.Append
public import ProverX64V3Clmul.Execute.SegRun.Top.RanFin
public import ProverX64V3Clmul.Execute.SegRun.Top.SitePlaceDef
public import ProverX64V3Clmul.Shim.Spec
import ProverAsm.Heavy

/-!
# From the joined segments to the end of the outputs' drops, or to the return with `Ok(false)` (x86-64)

`ran_drops`: `ran_fin`, then `p08AppendCountFixup`. From the end of the segments' dispatch (`AtRan`, 2131), whatever the model's merge does:

- every output is merged and `finish` fixes the traces up, counts, appends the outputs' rows and drops the outputs (`DropsEnd`, 4690);
- the model's dispatch fails, and `segments::run` is at its epilogue (4843) with `Ok(false)` written (`RetFalse`);
- a stop entry (`AtStop`).

The pool's place at 3625 is not the one at 2131, but the thread's block, `WORKER_ID` and the word of `SCRATCH`'s offset are those of the entry. So the premises
on the callees (`AppendCalls`) name them, and one stack `Sd` for a claim. The second half of an output's merge (`MergeWrites`) is a premise.
-/

namespace ProverX64V3Clmul.Wave0

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Segments (Prediction Arg LinksBy)
open ProverAsm.Model.Trace (Emit RowSet)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame MemGrowHoleSpec)
open ProverX64V3Clmul.Execute.SegRun.Args (ArgsSpecAbort argsFrame)
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (AtRan KitImage MergeWrites)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre DispatchCounts)
open ProverX64V3Clmul.Pool.FinishCall

@[expose] public section

/-- **What `finish` takes of the program and of the runtime `rt`** (`P08AppendCountFixup`'s premises on them), with `S` bytes of stack for `segments::run`'s callees and
`Sd` for a claim, for the calling thread's block `tls` and `SCRATCH` at the offset `off`; `z`: the stacks of the callees. -/
structure AppendCalls [Host] (rt : Runtime) (S Sd : Nat) (tls : BitVec 64) (off : Nat) (z : StackParts) : Prop where
  fit : z.Fit S Sd
  h208 : 208 ≤ Sd
  budget : rt.budget ≤ Sd
  t02 : ∃ k, Placed Execute.ExecuteRunClosure02.code k
  c20 : ∃ k, Placed Execute.FinishClosure2Closure0.code k
  append : ∃ k, Placed Execute.RowSetAppend.code k
  d0 : ∃ k, Placed Execute.TraceRowsClosure0.code k
  d03 : ∃ k, Placed Execute.TraceRowsClosure03.code k
  d02 : ∃ k, Placed Execute.TraceRowsClosure02.code k
  outDrop : ∃ k, Placed DropGlue.RunVec2.oCode k
  rowSet : ∃ k, Placed DropGlue.RowSet.rsCode k
  seg : ∃ k, Placed DropGlue.Seg.sCode k
  drains : ClaimDrains rt Sd (tls + addrOf workerIdDtpoffLabel) off
  reserve : ReserveSpecFor coreReserveSym 200 8 true rt z.Sr
  memcpy : MemcpySpec z.Sm
  alloc : RustAllocSpec rt z.Sa
  grow : GrowOneSpecFor eventGrowOneSym 32 8 rt z.Sap
  malloc : MallocSpec rt z.Sap
  reserve24 : ReserveSpecFor coreReserveSym 24 8 true rt z.Sap
  tlsGet : TlsGetAddrSpec rt z.Sap tls
  plt : PltJmp "__tls_get_addr"
  free : FreeSpec rt z.Sap
  freeOut : ∃ Sf, FreeSpec rt Sf ∧ Sf + 80 ≤ z.Sap

/-- **The end of the outputs' drops** (4690) from `finish`'s values `F`: the conclusion of `P08AppendCountFixup`. -/
def DropsEnd [Host] (c : Ctx) (F : FinG) (obl : Nat → List Region) (st' : MachineState) : Prop :=
  ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64)
    (σ' : RtState) (pp : BitVec 64) (m : MachineData) (σE : RtState) (l : Nat → BitVec 64 × Nat),
    F.FixOut c.rt σ1 l1 m1 ∧ F.CntOut c.rt σ1 l1 m1 σ2 l2 m2 b ∧ AtR c.k 4690 F.R st' ∧
    F.Left c.rt l2 m2 σ' pp m (F.dropped obl pp b F.L) F.cntW σE l st'.data.dmem ∧
    (∀ r : RowSet, r.WF → RowSetIn F.d F.rows r.toTables → RowSetIn st'.data.dmem F.rows (r.append (F.readParts m2)).toTables) ∧
    ∃ (d1 dS : DataMem) (hh : VecHdr), F.Here c.rt σ2 l2 m2 d1 dS σ' hh pp m ∧ (∀ b0 ∈ hh.block 200, b0 ∈ σE.live) ∧
      BytesAt st'.data.dmem hh.ptr ((F.C σ2 m2).at d1).BE

end

public section

/-- **From the joined segments (2131) to the end of the outputs' drops (4690), or to the epilogue (4843) with `Ok(false)`**, or to a stop entry. In the first end `fin` is
the machine at `finish` (3625): `AtFin` and the pool there, `finish`'s values read from its memory.

The premises are `ran_fin`'s (with `hW`, **the second half of each output's merge**, not proved), those of P.08 (`h0`, `A`), and two that tie the pool's place at 3625
to the entry's: the environment reads nothing that a dispatch may change (`hro`), and `off` is the offset that the link fixes (`hoff`). -/
theorem ran_drops [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} {Sd off : Nat} {z : StackParts}
    (hp : Placed Execute.SegmentsRun.code c.k) (hL : Layout c) (hpre : EntryPre c) (hdc : DispatchCounts c)
    (hfree : FreeSpec c.rt (c.S + walkFrame)) (hcpy : MemcpySpec (c.S + walkFrame)) (halloc : RustAllocSpec c.rt (c.S + walkFrame))
    (hcmp : BcmpSpec (c.S + walkFrame)) (hdk : DfKept) (hargs : ArgsSpecAbort c.rt (c.S + walkFrame - argsFrame))
    (hgrow : MemGrowHoleSpec c.rt (c.S + walkFrame))
    (hout : DropGlue.RunVec2.RunVec2DropSpecH c.rt (c.S + walkFrame)) (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame))
    (htab : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hks : ∀ q, c.KSreads q → c.K.reads q) (hW : ∀ [ObPin], MergeWrites c)
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (A : AppendCalls c.rt (c.S + walkFrame) Sd (c.σ0.tls 0) off z) (hro : ReadsOff c) (hoff : ScratchDtpoff off)
    (h : AtRan c s t yp p n es' bl own σ tb st) (hlk : LinksBy s) (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem)
    (hls : Execute.ExecOnce.LinksStatic st.data.dmem c.ma) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ RetFalse c p n yp st' ∨
      ∃ (bl' own' : List Region) (σ' : RtState) (tb' : Option GPowHdr) (fin : MachineState) (P : PoolPlace) (l : Nat → BitVec 64 × Nat)
        (obl : Nat → List Region) (fx : Nat → List (BitVec 64 × Nat)),
        own' ⊆ own ∧ AtFin c s t yp p n es' bl' own' σ' tb' fin ∧ AtSite c P σ' l tb' (bl' ++ own') fin.data.dmem ∧
          (finG c P σ' l fin.data.dmem obl fx z).RowSetForm fin.data.dmem ∧ DropsEnd c (finG c P σ' l fin.data.dmem obl fx z) obl st') st := by
  let _ : ObPin := ⟨fun _ ↦ True, True⟩
  refine (ran_fin hp hL hpre hdc hfree hcpy halloc hcmp hdk hargs hgrow hout hdrop htab hks trivial hW h hlk (fun _ _ ↦ trivial) hsi hls).bind fun fin h1 ↦ ?_
  rcases h1 with h1 | ⟨bl', own', σ', tb', hs, hA, ⟨P, l, S, hh⟩, -, -⟩ | h1
  · exact .done _ (.inl (Shim.atStop_of_atAllocFailure (h1.elim (·.1) (·.2))))
  · -- the pool's place, by the entry's facts
    have ho : BitVec.ofNat 64 off = BitVec.ofNat 64 P.off := hoff.trans (hh hro).fit.symm
    have hT : 0 < c.threads := by
      obtain ⟨_, _, -, -, -, -, h2⟩ := S.ready.1.1
      exact h2
    have e0 : P.tbs 0 = c.σ0.tls 0 := (S.ctx.tls 0 hT).2.2.2.2.1.symm.trans (congrFun hA.base.sofar.threads.1 0)
    have ec : P.cell = c.σ0.tls 0 + addrOf workerIdDtpoffLabel := S.ready.1.2.2.2.2.1.trans (congrArg (· + addrOf workerIdDtpoffLabel) e0)
    have hroom : Sd + drainFrame + 232 ≤ c.S + walkFrame := by
      have h1 := A.fit.sd
      have h2 := A.fit.sap
      omega
    have S' : AtSite c { P with Sd := Sd, off := off } σ' l tb' (bl' ++ own') fin.data.dmem := ⟨S.toPoolSite.withPlace hroom ho, S.inTask, S.clear⟩
    obtain ⟨_, k1⟩ := A.t02
    obtain ⟨_, k2⟩ := A.c20
    obtain ⟨_, k3⟩ := A.append
    obtain ⟨_, k4⟩ := A.d0
    obtain ⟨_, k5⟩ := A.d03
    obtain ⟨_, k6⟩ := A.d02
    obtain ⟨_, k7⟩ := A.outDrop
    obtain ⟨_, k8⟩ := A.rowSet
    obtain ⟨_, k9⟩ := A.seg
    obtain ⟨Sf, hf, hSf⟩ := A.freeOut
    obtain ⟨obl, fx, F, hF, hform, h2⟩ := p08AppendCountFixup c s t yp p n es' bl' own' σ' tb' fin { P with Sd := Sd, off := off } l z _ _ _ _ _ _ _ _ _ Sf hA h0
      S' A.fit hp k1 k2 k3 k4 k5 k6 k7 k8 k9 hdk (by
        show ClaimDrains c.rt Sd P.cell off
        rw [ec]
        exact A.drains) A.h208 A.budget A.reserve A.memcpy A.alloc A.grow A.malloc A.reserve24 (by
        show TlsGetAddrSpec c.rt z.Sap (P.tbs 0)
        rw [e0]
        exact A.tlsGet) A.plt A.free hf hSf
    subst hF
    exact h2.mono fun st2 h3 ↦ h3.imp_right fun h3 ↦ .inr ⟨bl', own', σ', tb', fin, _, l, obl, fx, hs, hA, S', hform, h3⟩
  · exact .done _ (.inr (.inl h1))

end

#guard_axioms ran_drops

end ProverX64V3Clmul.Wave0
