module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Ntt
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
public import Bridge.ProverX64V3Clmul.Code.Ntt.StageFill
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64RunLayers
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure4
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Twiddle

/-!
# C4.07: 

`Deployment.C4.Target.KeepWindowReturn`. `commit_keeping`'s call of `transform` at `prove_execution` directive 3567 (the stop `site`) and `transform`'s entry after it (`entry`).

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

- claim Eventually (step1 exe) (fun st => AllocAbort st ∨ st.pc = addrOf (k + 3568) ∧ rspOf st.data = rspOf m + 8#64 ∧ TransformPost rt Sr σ T pool wp cell { tbs := sc.tbs, off := sc.off, lines := lines } (keepArgs m0 msg b w buf) (readJobP cx σ0 T sc lanes m0 msg pin a) …

`retOf`: the return address at `transform`'s RSP is the address after the call at 3567 (directive 3568).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC407 : Row :=
  let c_p := symOf (ProverX64V3Clmul.Prove.CpuProveExecution.code)
  let s_p := s!"{c_p}@3567"
  let c_t := symOf (ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code)
  let s_t := c_t ++ "="
  { id := "C4.07", thm := "Deployment.C4.Target.KeepWindowReturn", work := ["C4.07"]
    stops := [{ id := s_p, sym := some c_p, directive := some 3567 }, { id := s_t, sym := some c_t, after := some s_p, sameThread := true }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Prove.CpuProveExecution.code),
      atStop s_t "tbs" (fun _ ↦ true) (fun _ ↦ "") "tb := sc.tbs 0, the arriving thread's fs_base (Stop.tbs 0)",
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
      atHost s_t "WholeParts.numeric" (fun h _ ↦ letI : Host := h
        placedB ProverX64V3Clmul.Ntt.StageFill.code && placedB ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code &&
        placedB ProverX64V3Clmul.Ntt.RunLayersClosure2.code && placedB ProverX64V3Clmul.Ntt.RunLayersClosure3.code &&
        placedB ProverX64V3Clmul.Ntt.RunLayersClosure4.code && placedB ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code)
        (fun _ _ ↦ "a numeric function is not placed") "ks kl k0 k1 k2 kt: placeOf of stage fill, run_layers, its closures 2 to 4, twiddle",
      .notChecked "WholeParts.tls" "a contract over all states",
      .notChecked "WholeParts.tlm" "a contract over all states",
      .notChecked "WholeParts.lib" "a contract over all states",
      .notChecked "WholeParts.drain" "a contract over all states",
      .notChecked "WholeParts.drainRepl" "a contract over all states",
      .notChecked "WholeParts.memcpy" "a contract over all states",
      retIsK s_t "retOf" (ProverX64V3Clmul.Prove.CpuProveExecution.code) 3568,
      atStop s_t "le" (fun s ↦ let a := tfArgs s; decide (a.rows = 2 ^ (a.N - keepB a) ∧ keepB a ≤ 1)) (fun s ↦ (tfArgs s).text) "b := N - log2 windowRows, w := firstRow / windowRows + 1: the window of keepArgs whose rows and first row the entry holds",
      atStop s_t "lt" (fun s ↦ decide (0 < keepW (tfArgs s))) (fun s ↦ (tfArgs s).text) "w := firstRow / windowRows + 1",
      atStop s_t "le#2" (fun s ↦ let a := tfArgs s; decide (keepW a ≤ 2 ^ keepB a ∧ a.firstRow = a.rows * (keepW a - 1))) (fun s ↦ (tfArgs s).text) "b, w as in le",
      .notChecked "DispatchRt.RtAt" "open: no check written: needs m0 and σ0, the state and the runtime at commit_keeping's start (the pins' start), a stop this row does not ask for",
      .notChecked "DispatchRt.forall" "open: no check written: needs m0 and σ0, the state and the runtime at commit_keeping's start (the pins' start), a stop this row does not ask for",
      .notChecked "DispatchRt.PoolReady" "open: no check written: needs m0 and σ0, the state and the runtime at commit_keeping's start (the pins' start), a stop this row does not ask for",
      .notChecked "DispatchRt.forall#2" "open: no check written: needs m0 and σ0, the state and the runtime at commit_keeping's start (the pins' start), a stop this row does not ask for",
      .notChecked "DispatchRt.forall#3" "open: no check written: needs m0 and σ0, the state and the runtime at commit_keeping's start (the pins' start), a stop this row does not ask for",
      .notChecked "DispatchRt.forall#4" "open: no check written: needs m0 and σ0, the state and the runtime at commit_keeping's start (the pins' start), a stop this row does not ask for",
      .notChecked "DispatchRt.forall#5" "open: no check written: needs m0 and σ0, the state and the runtime at commit_keeping's start (the pins' start), a stop this row does not ask for",
      .notChecked "DispatchRt.SameThreads" "open: no check written: needs m0 and σ0, the state and the runtime at commit_keeping's start (the pins' start), a stop this row does not ask for",
      .notChecked "exists" "open: no check written: needs m0 and σ0, the state and the runtime at commit_keeping's start (the pins' start), a stop this row does not ask for",
      .notChecked "TransformPreOnceTo.forall" "free: the job readJobP cx σ0 T sc lanes m0 msg pin a, its bytes readJ and heap readHeap: of the ghosts cx, pin, a, msg, which the row does not choose (and of m0)",
      .notChecked "TransformPreOnceTo.forall#2" "free: the job readJobP cx σ0 T sc lanes m0 msg pin a, its bytes readJ and heap readHeap: of the ghosts cx, pin, a, msg, which the row does not choose (and of m0)",
      .notChecked "TransformPreOnceTo.forall#3" "free: the job readJobP cx σ0 T sc lanes m0 msg pin a, its bytes readJ and heap readHeap: of the ghosts cx, pin, a, msg, which the row does not choose (and of m0)",
      .notChecked "TransformPreOnceTo.forall#4" "free: the job readJobP cx σ0 T sc lanes m0 msg pin a, its bytes readJ and heap readHeap: of the ghosts cx, pin, a, msg, which the row does not choose (and of m0)",
      .notChecked "TransformPreOnceTo.forall#5" "free: the job readJobP cx σ0 T sc lanes m0 msg pin a, its bytes readJ and heap readHeap: of the ghosts cx, pin, a, msg, which the row does not choose (and of m0)",
      partsPremise "TransformPreOnceTo.DispatchOff" s_t (fun h R s ↦ letI : Host := h; dispatchOffParts R s tfS) s!"Sr = {tfS}",
      .notChecked "TransformPreOnceTo.JobOff" "free: the job readJobP cx σ0 T sc lanes m0 msg pin a, its bytes readJ and heap readHeap: of the ghosts cx, pin, a, msg, which the row does not choose (and of m0)",
      .notChecked "TransformPreOnceTo.InTaskOff" "free: the job readJobP cx σ0 T sc lanes m0 msg pin a, its bytes readJ and heap readHeap: of the ghosts cx, pin, a, msg, which the row does not choose (and of m0)",
      .notChecked "TransformPreOnceTo.exists" "it has the sink's contract (SinkAdmissible) in it; its state clauses are the + line of TransformPre",
      .notChecked "TransformPreOnceTo.SinkAdmissibleOnceTo" "a contract over all states (the sink's code between the threads, its stops AllocAbort)",
      partsPremise "TransformPreOnceTo.CallerMem" s_t (fun h R s ↦ letI : Host := h; callerMemParts R s tfS) s!"Sr = {tfS}; the arguments as the entry holds them (TransformPre ties keepArgs to them)",
      .notChecked "SinkSpecTo" "a contract over all states (the sink's call alone, its stops AllocAbort)",
      .notChecked "Steps" "free: the job readJobP cx σ0 T sc lanes m0 msg pin a, its bytes readJ and heap readHeap: of the ghosts cx, pin, a, msg, which the row does not choose (and of m0)",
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
      .notChecked "forall" "free: the job readJobP cx σ0 T sc lanes m0 msg pin a, its bytes readJ and heap readHeap: of the ghosts cx, pin, a, msg, which the row does not choose (and of m0)",
] ++ tfStackPremises s_t "WholeParts." ++ [
      rtPrePremise "+ RtPre rt Sr σ m at transform's entry (TransformPre's)" s_t tfS,
      { partsPremise "+ keepArgs m0 at transform's entry, m0's RSP = RSP + 8" s_t (fun h _ s ↦ letI : Host := h; ("the source, R8 = RSP + 248", decide (s.reg .r8 = s.reg .rsp + 248#64)) :: keepParts s) "b, w as in le" with
        proved := false },
      Premise.onRecords <| partsPremise "+ TransformPre's state clauses of ∃ ev tb (left out: SinkAdmissible, the sink's entry in its vtable slot, and the clauses on J and H)" s_t (fun h R s ↦ letI : Host := h; tfPreParts R s tfS) s!"Sr = {tfS}",
      codeAt c_p s_p,
      codeAt c_t s_t] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
