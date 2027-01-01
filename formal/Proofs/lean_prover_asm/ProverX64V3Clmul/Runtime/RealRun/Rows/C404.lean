module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
public import Bridge.ProverX64V3Clmul.Code.Ntt.TransposeLaneMajorClosure0Closure0
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0
public import Bridge.ProverX64V3Clmul.Code.Ntt.TwiddlesAdditiveNttF64Closure0
public import Bridge.ProverX64V3Clmul.Code.Ntt.DeepDeepPassClosure0
public import Bridge.ProverX64V3Clmul.Code.Ntt.SourceReplicate
public import Bridge.ProverX64V3Clmul.Code.Ntt.ReplicateClosure1Closure0
public import Bridge.ProverX64V3Clmul.Code.Runtime.Register
public import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal2
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow

/-!
# C4.04: 

`ProverFV.Draft.C4.FirstData`. `transform`'s entry: the first data of the window and its transpose. The stop `entry` is the first arrival at `transform`.

The variables, and how each is read from the record:

- `c : Call`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `Ss : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `Sc : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `St : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sg : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sr : ℕ`: a stack size of the model: chosen by the row, not read from the record

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- claim Eventually (_root_.step1 exe) (fun st => AtStop st ∨ (ReadsLanes c.T c.a.N c.a.numNtts c.a.start ∧ ∃ g, c.AtTls k g st) ∨ ¬ReadsLanes c.T c.a.N c.a.numNtts c.a.start ∧ c.a.windowRows = 2 ^ c.a.N ∧ c.TpEnd k c.inTask st ∧ ∀ r < 2 ^ (c.a.N - c.a.start), ∀ l < c.a.numNtts, BytesAt st.data.dmem (Stat …

`Call.Parts` and `Call.Entry` are predicates of the call `c`, read off the window's frame at `transform`'s entry: none of their parts but `Parts.code` has a check yet.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC404 : Row :=
  let c_t := symOf (ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code)
  let s_t := c_t
  { id := "C4.04", thm := "ProverFV.Draft.C4.FirstData", work := ["C4.04"]
    stops := [{ id := s_t, sym := some c_t }]
    premises := [
      .notChecked "exe" "c.exe is the host's executable by construction of the record",
      placedPremise "Parts.code" (ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code),
      placedPremise "Parts.tile" (ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code),
      placedPremise "Parts.run" (ProverX64V3Clmul.Ntt.RunClosure0.code),
      placedPremise "Parts.handOver" (ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0.code),
      placedPremise "Parts.deepTask" (ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code),
      placedPremise "Parts.replicate" (ProverX64V3Clmul.Ntt.SourceReplicate.code),
      placedPremise "Parts.replTask" (ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0.code),
      placedPremise "Parts.register" (ProverX64V3Clmul.Runtime.Register.code),
      placedPremise "Parts.alloc" (ProverX64V3Clmul.Std.AllocGlobal2.code),
      placedPremise "Parts.finish" (ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code),
      .notChecked "Parts.numeric" "open: ∃ ks kl k0 k1 k2 kt, NumPlaced ks kl k0 k1 k2 kt",
      .notChecked "Parts.tls" "a contract over all states",
      .notChecked "Parts.tlm" "a contract over all states",
      .notChecked "Parts.lib" "a contract over all states",
      .notChecked "Parts.drain" "a contract over all states",
      .notChecked "Parts.drainRepl" "a contract over all states",
      .notChecked "Parts.memcpy" "a contract over all states",
      .notChecked "Parts.tlmStack" "free: the stacks of the model (St, c.S, tlmStack): chosen, no run fixes them",
      .notChecked "Parts.claimStack" "free: the stacks of the model (Sg, c.S): chosen, no run fixes them",
      .notChecked "Parts.replRoom" "open: c.rt.budget ≤ Sr",
      .notChecked "Parts.replTls" "free: the stacks of the model (Sc, c.S): chosen, no run fixes them",
      .notChecked "Parts.replBound" "free: the stacks of the model (Sr, c.S, drainFrame, replStack): chosen, no run fixes them",
      .notChecked "Parts.sinkStack" "free: the stacks of the model (Sg, Ss): chosen, no run fixes them",
      .notChecked "Parts.room" "open: c.rt.budget + 2384 ≤ Sg",
      .notChecked "Entry.pre.pre.df" "open: c.m0.df = false",
      .notChecked "Entry.pre.pre.eq_hMod" "open: (rspOf c.m0).toNat % 16 = 8",
      .notChecked "Entry.pre.pre.RtPre" "open: RtPre c.rt c.S c.σ c.m0",
      .notChecked "Entry.pre.pre.PoolReady" "open: PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem",
      .notChecked "Entry.pre.pre.Ready" "open: c.j.Ready c.a.firstRow c.a.windowRows (c.a.blockLog c.T) (blockRows c.",
      .notChecked "Entry.pre.pre.forall" "open: ∀ (p : BitVec 64), scratchRet c.m0 c.S p → ¬c.J p",
      .notChecked "Entry.pre.pre.forall#2" "open: ∀ i < 8 * (c.a.windowRows * c.a.numNtts), ¬c.J (off c.a.w i)",
      .notChecked "Entry.pre.pre.forall#3" "free: c.j, a law over all memories (the job is free)",
      .notChecked "Entry.pre.pre.TablesAt" "open: TablesAt c.m0 c.S transformTables",
      .notChecked "Entry.pre.pre.VtablesAt" "open: VtablesAt c.m0.dmem transformVtables",
      .notChecked "Entry.pre.pre.exists" "a contract over all states",
      .notChecked "Entry.pre.stack" "open: fsz ≤ c.S",
      .notChecked "Entry.pre.argSrc" "open: Apart (off (rspOf c.m0) 8) 8 (reg c.m0 r8) 32",
      .notChecked "Entry.pre.argRes" "open: Apart (off (rspOf c.m0) 8) 8 (reg c.m0 rdi) 48",
      .notChecked "Entry.itOk" "open: c.ItOk c.inTask",
      .notChecked "Entry.arg" "open: ∀ (q : BitVec 64), InRange (off (rspOf c.m0) 8) 8 q → ¬c.σ.own q ∧ ¬sc",
      .notChecked "Entry.offShared" "open: c.OffShared c.inTask",
      .notChecked "Entry.pub" "open: c.PubShared c.inTask",
      .notChecked "Entry.tp" "open: c.TpShared c.inTask",
      .notChecked "Entry.inl" "open: c.InlShared c.inTask",
      .notChecked "Entry.tls" "open: c.ScratchTls c.inTask",
      .notChecked "Entry.inTaskTls" "open: c.InTaskTls c.inTask",
      .notChecked "Entry.pass" "open: c.PassShared c.inTask",
      .notChecked "Entry.caller" "open: c.CallerOff c.inTask",
      .notChecked "Entry.callerPool" "open: c.CallerPool c.inTask",
      .notChecked "Entry.mid" "open: c.MidRo c.inTask",
      .notChecked "Entry.sink" "open: c.SinkOff c.inTask",
      .notChecked "Entry.vt" "open: ∀ v ∈ transformVtables, c.VtOff c.inTask v.1",
      .notChecked "Entry.clear" "open: get? c.m0.dmem c.inTask = some 0",
      .notChecked "Entry.lanes" "open: c.a.numNtts ≤ 4096",
      .notChecked "Entry.msgNe" "open: c.a.msgPtr ≠ 0",
      .notChecked "Entry.winNe" "open: c.a.w ≠ 0",
codeAt c_t s_t] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
