import ProverX64V3Clmul.Shim.P08.Append
import ProverAsm.Heavy

/-!
# P.08, the nonempty finish: the statement and the theorem that proves it

`p08AppendCountFixup` is `Wave0.P08AppendCountFixup` at the set of its stops, written out. That theorem holds for any set of stops with the failed allocations, and proves it
(`p08AppendCountFixup_holds`).
-/

namespace Deployment.P08.Target

open ProverX64V3Clmul
open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverAsm.Model.Trace (Emit RowSet)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Pool.FinishCall

/-- **P.08a — nonempty finish: fixups, counts and all six appends.**
Sources: `segments.rs` (`finish`), `trace.rs` (`RowSet::append`), pinned
`SegmentsRun:3625–4690`, and `AtFin.finish_to_drops`. The same precedent
contains the exact conditional body theorem on this base. P.07 supplies `AtFin`
from the successful workers; `finG` reads their real arrays, not supplied
surrogates. P.04 supplies placement, stack and memory callees; P.05 supplies
`AtSite` and the joined claim contract (including inline claims). The
`Left` result and the live lanes survive the outputs' drops. No-segment and empty-table publication is P.08b.

The only other end is a failed allocation (`AllocAbort`). Only where the run before the dispatch has more Keccak states than steps, which no run from the program's start has, it can be any allocation failure's entry (`FailStop`), so
also a capacity overflow. The three callees that grow a `Vec` have the same stops by premise, for lists in bounds: `reserve_core_if` and `event_abort` prove that from the placed code, and the bounds are proved here.
`Wave0.P08AppendCountFixup` says the same of any set of stops with the failed allocations.

That no step of the process sets the direction flag (`DfKept`) is no premise: the proof does not use it, and it is false for a C library that copies backwards.

**Why `EntryHeld c` and not `SegRunPre` of `c`.** `SegRunPre` holds of the context of the call's entry only. After a dispatch that set the pool up, the context is
`c.rebase σ1 pn`, whose blocks `pn` were not there at the entry, and `SegRunPre` is false of it. `EntryHeld` follows from `SegRunPre` (`entryHeld_of_pre`) and a setup keeps it
(`EntryHeld.rebase`).

**An example**: `Runtime.Witness.Joint.Launch.p08_met`, a state at `finish` that meets all premises, on a host with two threads. -/
def p08AppendCountFixup [Host] : Prop :=
  ∀ (c : Execute.SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es' : List Emit)
    (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState)
    (P : PoolPlace) (l0 : Nat → BitVec 64 × Nat) (z : StackParts)
    (kt kc ka kd ks kk ko kr kg Sf : Nat),
    let Stp : MachineState → Prop := ProverX64V3Clmul.Runtime.FailStop (¬ yp.2.2.size ≤ yp.2.1.steps)
    AtFin c s t yp p n es' bl own σ tb st →
    EntryHeld c →
    AtSite c P σ l0 tb (bl ++ own) st.data.dmem → z.Fit (c.S + Execute.WalkMem.walkFrame) P.Sd →
    Placed Execute.SegmentsRun.code c.k → Placed Execute.ExecuteRunClosure02.code kt →
    Placed Execute.FinishClosure2Closure0.code kc → Placed Execute.RowSetAppend.code ka →
    Placed Execute.TraceRowsClosure0.code kd → Placed Execute.TraceRowsClosure03.code ks →
    Placed Execute.TraceRowsClosure02.code kk → Placed DropGlue.RunVec2.oCode ko →
    Placed DropGlue.RowSet.rsCode kr → Placed DropGlue.Seg.sCode kg →
    ClaimDrains c.rt P.Sd P.cell P.off → 208 ≤ P.Sd → c.rt.budget ≤ P.Sd →
    ReserveStopFew Stp (fun n ↦ yp.2.2.size ≤ yp.2.1.steps → n < 2 ^ 52) coreReserveSym 200 8 c.rt z.Sr → MemcpySpec c.rt z.Sm → RustAllocSpec c.rt z.Sa →
    GrowOneStopFor Stp eventGrowOneSym 32 8 c.rt z.Sap → MallocSpec c.rt z.Sap →
    ReserveStopFor Stp coreReserveSym 24 8 c.rt z.Sap → TlsGetAddrSpec c.rt z.Sap (P.tbs 0) →
    PltJmp "__tls_get_addr" → FreeSpec c.rt z.Sap → FreeSpec c.rt Sf → Sf + 80 ≤ z.Sap →
    ∃ (obl : Nat → List Region) (fx : Nat → List (BitVec 64 × Nat)) (F : FinG),
      -- the outputs' blocks `obl` are the heap's blocks there, and the fixups `fx` the lists in the outputs' memory
      F = finG c P σ l0 st.data.dmem obl fx z ∧ F.FinPre c.rt ∧ (∃ sb, F.FixPre sb) ∧ F.RowSetForm F.d ∧
      Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
        ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem)
          (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64)
          (σ' : RtState) (pp : BitVec 64) (m : MachineData) (σE : RtState) (l : Nat → BitVec 64 × Nat),
          F.FixOut c.rt σ1 l1 m1 ∧ F.CntOut c.rt σ1 l1 m1 σ2 l2 m2 b ∧ AtR c.k 4690 F.R st' ∧
          F.Left c.rt l2 m2 σ' pp m (F.dropped obl pp b F.L) F.cntW σE l st'.data.dmem ∧
          (∀ r : RowSet, r.WF → RowSetIn F.d F.rows r.toTables →
            RowSetIn st'.data.dmem F.rows (r.append (F.readParts m2)).toTables) ∧
          ∃ (d1 dS : DataMem) (hh : VecHdr), F.Here c.rt σ2 l2 m2 d1 dS σ' hh pp m ∧
            (∀ b0 ∈ hh.block 200, b0 ∈ σE.live) ∧ BytesAt st'.data.dmem hh.ptr ((F.C σ2 m2).at d1).BE) st

theorem p08AppendCountFixup_holds [Host] : Deployment.P08.Target.p08AppendCountFixup :=
  fun c s t yp p n es' bl own σ tb st P l0 z kt kc ka kd ks kk ko kr kg Sf ↦
    let _ : AllocEnds (ProverX64V3Clmul.Runtime.FailStop (¬ yp.2.2.size ≤ yp.2.1.steps)) := ⟨.inl⟩
    ProverX64V3Clmul.Wave0.p08AppendCountFixup c s t yp p n es' bl own σ tb st P l0 z kt kc ka kd ks kk ko kr kg Sf (ProverX64V3Clmul.Runtime.FailStop (¬ yp.2.2.size ≤ yp.2.1.steps))

#guard_axioms p08AppendCountFixup_holds

end Deployment.P08.Target
