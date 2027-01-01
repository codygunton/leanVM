import ProverX64V3Clmul.Execute.SegRun.Top.FinDone
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsEventGrowOne
import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveCore
import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowCore
import ProverAsm.Heavy

/-!
# C6.09: `finish`, from its first block to the end of the drops

`FinishPublished`: from `finish`'s entry (directive 3625 of `segments::run`) every run comes to the tail's start (4690) with the dispatch merged and published, for the same steps, or to a failed allocation.

**No example of a state at `finish`'s entry is shown.** `Runtime.Witness.Joint.c609_host_joint` shows the premises on the host together.
-/

namespace Deployment.C6.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open LeanVM.Semantics ProverAsm.Model.Execute ProverAsm.Model.Segments
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Runtime

/-- C6.09 (`segments.rs::finish`). Scoped machine result to reuse rather than
restating: `ProverX64V3Clmul.Execute.SegRun.Top.AtFin.finish_to_drops`
(`FinDrops.lean`) reaches 4690, carries the six joined tables, fix/count outputs and
the ordered lane bytes after the drops. This caller target identifies the prefix and
new lanes from the same actual runtime outputs, and exports the represented model
finish state for continuation (not the lookup span, which belongs to C6.20).
**Not said: first arrival.** A run may come to the named address before, in another state, and may fail an allocation after that.
The caller owes the initial `AtFin`, placed code, and its runtime suppliers; and what `finish_drops` takes of the
call's environment: `EntryPre`, `Layout`, the pool's bytes (`PoolHeld`, `FinInput`) and the links' static group. The two growths are given by their
code, and by `malloc` and `realloc` on the stack of `drain`: their contracts do not say that they leave the hole alone, as the end does.
`c` is as in `RealFinishEntry`, so `SegRunPre` is no premise here either; `EntryPre` and `Layout` hold of both kinds.
The only other end is a failed allocation; if the pass starts with more Keccak states than steps, also a capacity overflow (`FailStop`). -/
def FinishPublished [Host] (c : ProverX64V3Clmul.Execute.SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) (P : PoolPlace) (l : Nat → BitVec 64 × Nat)
    (z : StackParts) (kt kc ka kd ks kk ko kr kg kE kR kF Sf : Nat) : Prop :=
  Placed SegmentsRun.code c.k → Placed ExecuteRunClosure02.code kt → Placed FinishClosure2Closure0.code kc →
  Placed RowSetAppend.code ka → Placed TraceRowsClosure0.code kd → Placed TraceRowsClosure03.code ks →
  Placed TraceRowsClosure02.code kk → Placed ProverX64V3Clmul.DropGlue.RunVec2.oCode ko →
  Placed ProverX64V3Clmul.DropGlue.RowSet.rsCode kr → Placed ProverX64V3Clmul.DropGlue.Seg.sCode kg →
  Placed SegmentsEventGrowOne.code kE → Placed ReserveCore.code kR → Placed FinishGrowCore.code kF →
  AtFin c s t yp p n es bl own σ tb st →
  AtSite c P σ l tb (bl ++ own) st.data.dmem → z.Fit (c.S + WalkMem.walkFrame) P.Sd →
  Leave.EntryPre c → Layout c → PoolHeld c P σ l st.data.dmem → FinInput c P σ l tb st.data.dmem →
  ExecOnce.LinksStatic st.data.dmem c.ma → ClaimDrains c.rt P.Sd P.cell P.off → 208 ≤ P.Sd → c.rt.budget ≤ P.Sd →
  P.Sd + 128 ≤ z.Sr → MemcpySpec c.rt z.Sm → RustAllocSpec c.rt z.Sa → MallocSpec c.rt P.Sd → ReallocSpec c.rt P.Sd →
  TlsGetAddrSpec c.rt z.Sap (P.tbs 0) →
  PltJmp "__tls_get_addr" → FreeSpec c.rt z.Sap → FreeSpec c.rt Sf → Sf + 80 ≤ z.Sap →
  Eventually (step1 Host.exe) (fun out ↦ ProverX64V3Clmul.Runtime.FailStop (¬ yp.2.2.size ≤ yp.2.1.steps) out ∨
    ∃ bl' own' σ' tb', Leave.DropsDone c s t yp p n es bl' own' σ' tb' out) st

theorem FinishPublished_holds [Host] (c : ProverX64V3Clmul.Execute.SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List ProverAsm.Model.Trace.Emit) (bl own : List Region)
    (σ : RtState) (tb : Option GPowHdr) (st : MachineState) (P : PoolPlace) (l : Nat → BitVec 64 × Nat) (z : StackParts) (kt kc ka kd ks kk ko kr kg kE kR kF Sf : Nat) :
    FinishPublished c s t yp p n es bl own σ tb st P l z kt kc ka kd ks kk ko kr kg kE kR kF Sf := by
  intro hp hpT hpC hpA hpD hpS hpK hpO hpRs hpG hpE hpR hpF h S hz hpre hLy S0 I hls hd h208 hbud hSr hcpy halloc hmal hre htls hplt hfree hfreeO hSf
  refine (h.finish_drops_steps hpre hLy S S0 I hls hz hp hpT hpC hpA hpD hpS hpK hpO hpRs hpG hpE hpR hpF hd h208 hbud hSr hcpy halloc hmal hre htls hplt hfree hfreeO hSf).mono fun out h ↦ ?_
  exact h.imp_right fun ⟨⟨bl', own', σ', tb', D, _⟩, _⟩ ↦ ⟨bl', own', σ', tb', D⟩

#guard_axioms FinishPublished_holds

end Deployment.C6.Target
