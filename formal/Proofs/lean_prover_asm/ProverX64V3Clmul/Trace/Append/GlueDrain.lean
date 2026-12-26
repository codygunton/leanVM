module

public import ProverX64V3Clmul.Trace.Append.Glue
public import ProverX64V3Clmul.Trace.Append.PublishDrain

/-!
# A table's job on the pool with its invariant, in `RowSet::append` (x86-64)

`job_drain`: `table_drain` with the job's layout `tblLayout` and its invariant from the tasks' end (`table_appendInv`).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

variable {σL : RtState} {dS : DataMem}

public section

section
variable [Host]

/-- **`drain`'s call for table `tb`'s job, its invariant discharged**: `table_drain` with the job's
layout `tblLayout`, its invariant from the tasks' end, the copy and the publication
(`table_appendInv`). -/
theorem job_drain (tb : Tbl) {kp : Nat} {rt : Runtime} {Sd off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt Sd cell off) {S Sw : Nat} {m0 : MachineData} {F : BitVec 64}
    {K Z Kr : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {Q : Parts} {start : Nat}
    {tls sf : BitVec 64} {c0 : Nat} {cp0 : Nat → BitVec 64} {hc0 : VecHdr}
    {src : Nat → Nat → BitVec 64} {bytes : Nat → Nat → UInt8}
    (hy : THyp tb.H S m0 F K Z B Q start) (ht : RTab tb m0 Kr Z B start (sf + BitVec.ofNat 64 tb.H) c0 cp0 hc0)
    (hj : JobSrc tb m0 B Q start hc0 c0 cp0 src bytes) {σT : RtState} {hv : VecHdr} {dT : DataMem}
    (hl : LoopRt rt S m0 σL dS F K Z B σT hv dT)
    (hfr : WordAt dT (slot F 64) 8 hv.ptr.toNat ∧ WordAt dT (slot F 72) 8 (Q.idx Q.P 0) ∧
      Q.idx Q.P 0 ≤ hv.cap.toNat)
    (hdone : DoneAt dT hv.ptr Q start Q.P 0)
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dC : DataMem}
    (hs : AState rt S m0 Kr (RTabCtx tb F sf tls (start + Q.rowsBefore Q.P 0) c0 cp0 σT dT hc0) σ hc cp
      (chunksOf (start + Q.rowsBefore Q.P 0)) (chunksOf (start + Q.rowsBefore Q.P 0)) dC)
    (hdst : DstAt tb σ dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp dC)
    (hdO : ∀ q, InRange dp (8 * chunksOf (start + Q.rowsBefore Q.P 0)) q →
      ¬ (InLive σT q ∧ ¬ InRegions (hc0.block 24) q))
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {p wp : BitVec 64} {T w0 : Nat}
    (hr : RowsApart tb.kind cp (Q.tpos start (Q.idx Q.P 0)) cell)
    (hjob : JobSpec rt Sd T tbs off (appendJob tb.kind (slot F 96) tb.vt (Q.idx Q.P 0)) cell
      (AppendInv tb.kind (tblLayout F Q start hv.ptr dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp src bytes))
      ((tblLayout F Q start hv.ptr dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp src bytes).J tb.kind)
      (fun _ _ ↦ True) (appendEff tb.kind cp bytes (Q.tpos start) Q.tlen (Q.idx Q.P 0)) Eq (fun _ ↦ []))
    (hsw : Sw ≤ S)
    (hoff : ∀ q, pubW tb F Sw tls p wp T dC q → (¬ InLive σ q ∨ (InLive σL q ∧ ∀ b ∈ B, ¬ InRange b.1 b.2 q)) ∧
      (low F S q → frameW tb F q ∨ wakeSt F Sw q))
    {st : MachineState}
    (h : PCall tb kp Sd rt σ F tls cell (Q.idx Q.P 0) (chunksOf (start + Q.rowsBefore Q.P 0)) dp p wp T w0 Sw dC st)
    (htls : TlsScratch σ T tbs off lines st.data.dmem)
    (hoffRt : ∀ q, (tblLayout F Q start hv.ptr dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp src bytes).J tb.kind q ∨
      scratchRet st.data (Sd + drainFrame) q → OffRt σ T tbs off lines q)
    (hJ : ∀ q, scratchRet st.data (Sd + drainFrame) q →
      ¬ (tblLayout F Q start hv.ptr dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp src bytes).J tb.kind q)
    (hcg : CellsGot T tbs off) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (kp + tb.pRet) ∧ reg st'.data .rsp = F ∧
      AppendPost tb.kind cp bytes (Q.tpos start) (Q.idx Q.P 0) Sd σ T lines st.data st'.data) ∨
      AtStop st') st :=
  table_drain tb hd (L := tblLayout F Q start hv.ptr dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp src bytes)
    (Q.tpos_consecutive start) hr hjob rfl rfl h
    (table_appendInv tb hy ht hj hl hfr hdone hs hdst hdO hoff hsw h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.1.2.1
      h.2.2.2.2.2.2.1)
    htls hoffRt hJ hcg

end

end

end ProverX64V3Clmul.Trace.Append
