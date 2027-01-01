module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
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
# C4.07: 

`ProverFV.Draft.C4.KeepWindowReturn`. `commit_keeping`'s call of `transform` at `prove_execution` directive 3567 (the stop `site`) and `transform`'s entry after it (`entry`).

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `Sr : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Ss : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `lanes : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `σ0 : RtState`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `T : ℕ`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `pool : BitVec 64`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `wp : BitVec 64`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `cell : BitVec 64`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `tb : BitVec 64`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `sc : Scratches`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `msg : List K`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `m0 : MachineData`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `m : MachineData`: the state at the stop (`Stop.data`)
- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `kt : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `Sc : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `St : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sg : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sm : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `b : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `w : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `buf : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `σ : RtState`: the runtime's state at the stop, as `Stop.σ` chooses it (`rtPreB` prints it)
- `lines : ℕ → BitVec 64 × ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `cx : Ctx`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `pin : JPins`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `a : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- claim Eventually (_root_.step1 exe) (fun st => AtStop st ∨ st.pc = addrOf (k + 3568) ∧ rspOf st.data = rspOf m + 8#64 ∧ TransformPost rt Sr σ T pool wp cell { tbs := sc.tbs, off := sc.off, lines := lines } (keepArgs m0 msg b w buf) (readJobP cx σ0 T sc lanes m0 msg pin a) …

`retOf`: the return address at `transform`'s RSP is the address after the call at 3567 (directive 3568).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC407 : Row :=
  let c_p := symOf (ProverX64V3Clmul.Prove.CpuProveExecution.code)
  let s_p := s!"{c_p}@3567"
  let c_t := symOf (ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code)
  let s_t := c_t
  { id := "C4.07", thm := "ProverFV.Draft.C4.KeepWindowReturn", work := ["C4.07"]
    stops := [{ id := s_p, sym := some c_p, directive := some 3567 }, { id := s_t, sym := some c_t, after := some s_p, sameThread := true }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Prove.CpuProveExecution.code),
      .notChecked "tbs" "tb is the thread's fs_base and sc.tbs 0 is read from the same threads: no value yet",
      placedPremise "WholeParts.code" (ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code),
      placedPremise "WholeParts.tile" (ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code),
      placedPremise "WholeParts.run" (ProverX64V3Clmul.Ntt.RunClosure0.code),
      placedPremise "WholeParts.handOver" (ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0.code),
      placedPremise "WholeParts.deepTask" (ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code),
      placedPremise "WholeParts.replicate" (ProverX64V3Clmul.Ntt.SourceReplicate.code),
      placedPremise "WholeParts.replTask" (ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0.code),
      placedPremise "WholeParts.register" (ProverX64V3Clmul.Runtime.Register.code),
      placedPremise "WholeParts.alloc" (ProverX64V3Clmul.Std.AllocGlobal2.code),
      placedPremise "WholeParts.finish" (ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code),
      .notChecked "WholeParts.numeric" "open: ∃ ks kl k0 k1 k2 kt, NumPlaced ks kl k0 k1 k2 kt",
      .notChecked "WholeParts.tls" "a contract over all states",
      .notChecked "WholeParts.tlm" "a contract over all states",
      .notChecked "WholeParts.lib" "a contract over all states",
      .notChecked "WholeParts.drain" "a contract over all states",
      .notChecked "WholeParts.drainRepl" "a contract over all states",
      .notChecked "WholeParts.memcpy" "a contract over all states",
      .notChecked "WholeParts.tlmStack" "free: the stacks of the model (Sr, St, tlmStack): chosen, no run fixes them",
      .notChecked "WholeParts.claimStack" "free: the stacks of the model (Sg, Sr): chosen, no run fixes them",
      .notChecked "WholeParts.replRoom" "free: the stacks of the model (Sm, rt.budget): chosen, no run fixes them",
      .notChecked "WholeParts.replTls" "free: the stacks of the model (Sc, Sr): chosen, no run fixes them",
      .notChecked "WholeParts.replBound" "free: the stacks of the model (Sm, Sr, drainFrame, replStack): chosen, no run fixes them",
      .notChecked "WholeParts.sinkStack" "free: the stacks of the model (Sg, Ss): chosen, no run fixes them",
      .notChecked "WholeParts.room" "free: the stacks of the model (Sg, rt.budget): chosen, no run fixes them",
      retIsK s_t "retOf" (ProverX64V3Clmul.Prove.CpuProveExecution.code) 3568,
      .notChecked "le" "open: b ≤ 1",
      .notChecked "lt" "open: 0 < w",
      .notChecked "le#2" "open: w ≤ 2 ^ b",
      .notChecked "DispatchRt.RtAt" "open: RtAt rt σ m.dmem",
      .notChecked "DispatchRt.forall" "open: ∀ b ∈ σ0.live, b ∉ sc.blocks T → b ∉ [] → b ∈ σ.live",
      .notChecked "DispatchRt.PoolReady" "open: PoolReady σ T pool wp cell { tbs := sc.tbs, off := sc.off, lines := li",
      .notChecked "DispatchRt.forall#2" "open: ∀ (q : BitVec 64), PoolMem pool wp T m.dmem q → PoolMem pool wp T m0.d",
      .notChecked "DispatchRt.forall#3" "open: ∀ i < T, ∀ (p : BitVec 64), InRange (lineBlock (lines i)).1 (lineBlock",
      .notChecked "DispatchRt.forall#4" "open: ∀ b ∈ σ.live, b ∉ σ0.live → ∀ (p : BitVec 64), InRange b.1 b.2 p → RtM",
      .notChecked "DispatchRt.forall#5" "open: ∀ (p : BitVec 64), σ.own p → σ0.own p ∨ (get? m0.dmem p).isNone = true",
      .notChecked "DispatchRt.SameThreads" "open: SameThreads σ0 σ",
      .notChecked "exists" "open: ∃ σp mp, PinStart rt σ0 T pool wp cell lanes sc m0 pin σp mp",
      .notChecked "TransformPreOnce.forall" "open: ∀ (q : BitVec 64), scratchRet m Sr q → ¬InHole q ∧ ¬(readJobP cx σ0 T ",
      .notChecked "TransformPreOnce.forall#2" "open: ∀ (q : BitVec 64), JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin",
      .notChecked "TransformPreOnce.forall#3" "open: ∀ (q : BitVec 64), HeapAt (readHeap lanes m0 pin) m.dmem q → ¬Dispatch",
      .notChecked "TransformPreOnce.forall#4" "open: ∀ (q : BitVec 64), (readJobP cx σ0 T sc lanes m0 msg pin a).Fresh q → ",
      .notChecked "TransformPreOnce.forall#5" "open: ∀ (d d' : DataMem), (readJobP cx σ0 T sc lanes m0 msg pin a).Same d d'",
      .notChecked "TransformPreOnce.DispatchOff" "open: DispatchOff Sr σ T pool wp { tbs := sc.tbs, off := sc.off, lines := li",
      .notChecked "TransformPreOnce.JobOff" "open: JobOff Sr σ T pool wp cell { tbs := sc.tbs, off := sc.off, lines := li",
      .notChecked "TransformPreOnce.InTaskOff" "open: InTaskOff ({ tbs := sc.tbs, off := sc.off, lines := lines }.tbs 0 + ad",
      .notChecked "TransformPreOnce.exists" "a contract over all states",
      .notChecked "TransformPreOnce.SinkAdmissibleOnce" "a contract over all states",
      .notChecked "TransformPreOnce.CallerMem" "open: CallerMem Sr σ T pool wp cell { tbs := sc.tbs, off := sc.off, lines :=",
      .notChecked "SinkSpec" "a contract over all states",
      .notChecked "Steps" "open: (readJobP cx σ0 T sc lanes m0 msg pin a).Steps",
      .notChecked "Composes.refl" "free: c.j, a law over all memories (the job is free)",
      .notChecked "Composes.symm" "free: c.j, a law over all memories (the job is free)",
      .notChecked "Composes.writes" "free: c.j, a law over all memories (the job is free)",
      .notChecked "Composes.heap" "free: c.j, a law over all memories (the job is free)",
      .notChecked "Composes.mapped" "free: c.j, a law over all memories (the job is free)",
      .notChecked "Composes.inv" "free: c.j, a law over all memories (the job is free)",
      .notChecked "Composes.invSame" "free: c.j, a law over all memories (the job is free)",
      .notChecked "Composes.notDone" "free: c.j, a law over all memories (the job is free)",
      .notChecked "Composes.notDoneSame" "free: c.j, a law over all memories (the job is free)",
      .notChecked "Composes.fits" "free: c.j, a law over all memories (the job is free)",
      .notChecked "Composes.fitsSame" "free: c.j, a law over all memories (the job is free)",
      .notChecked "Composes.pre" "free: c.j, a law over all memories (the job is free)",
      .notChecked "Composes.preSame" "free: c.j, a law over all memories (the job is free)",
      .notChecked "Composes.step" "free: c.j, a law over all memories (the job is free)",
      .notChecked "forall" "open: ∀ (q : BitVec 64), InRange buf (8 * winWords m0 b) q → ¬(readJobP cx σ",
codeAt c_p s_p,
codeAt c_t s_t] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
