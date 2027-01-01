module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Ntt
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
# C4.06: 

`Deployment.C4.Target.DeepAndHandOver`. `transform`'s deep pass and hand-over: the call `c` at `transform`'s entry (the stop `entry`, `c.m0`) and its state at directive 842 (`mid`).

The variables, and how each is read from the record:

- `c : Call`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `Ss : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `Sc : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `St : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sg : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sr : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `σ0 : RtState`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `sc0 : Scratches`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `mCommit : MachineData`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `msg : List K`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `b : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `w : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `buf : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `pin : JPins`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `mid : MachineState`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- claim Eventually (step1 exe) (fun sel => c.MidEnd k c.inTask sel ∧ Eventually (step1 exe) (fun st => AllocAbort st ∨ c.Returned st ∧ ExactPlanAt c.T c.a (reg c.m0 rdi) st.data.dmem) sel) mid

`AtM` is the state at `mid`: no check yet. The entry's keys are checked as in C4.04 (`W2Ntt.lean`), `TransformPreOnceTo.CallerMem` and `DispatchOff` by `callerMemParts` and `dispatchOffParts`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC406 : Row :=
  let c_t := symOf (ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code)
  let s_t := c_t
  let c_m := symOf (ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code)
  let s_m := s!"{c_m}@842"
  { id := "C4.06", thm := "Deployment.C4.Target.DeepAndHandOver", work := ["C4.06"]
    stops := [{ id := s_t, sym := some c_t }, { id := s_m, sym := some c_m, directive := some 842, after := some s_t, sameThread := true }]
    premises := [
      atStop s_t "exe" (fun _ ↦ true) (fun _ ↦ "") "chosen: c.exe := the host's executable",
      { partsPremise "a" s_t (fun h _ s ↦ letI : Host := h; keepParts s) "mCommit: a state with R8 - 240 as its RSP; b, w as in C4.07" with proved := false },
      atStop s_t "exists" (fun _ ↦ true) (fun _ ↦ "") "chosen: ∃ cx flags, c.j = readJobP cx σ0 c.T sc0 4 mCommit msg pin f",
      atStop s_t "J" (fun _ ↦ true) (fun _ ↦ "") "chosen: c.J = readJ mCommit 4 pin",
      atStop s_t "H" (fun _ ↦ true) (fun _ ↦ "") "chosen: c.H = readHeap 4 mCommit pin",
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
      atHost s_t "Parts.numeric" (fun h _ ↦ letI : Host := h
        placedB ProverX64V3Clmul.Ntt.StageFill.code && placedB ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code &&
        placedB ProverX64V3Clmul.Ntt.RunLayersClosure2.code && placedB ProverX64V3Clmul.Ntt.RunLayersClosure3.code &&
        placedB ProverX64V3Clmul.Ntt.RunLayersClosure4.code && placedB ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code)
        (fun _ _ ↦ "a numeric function is not placed") "ks kl k0 k1 k2 kt: placeOf of stage fill, run_layers, its closures 2 to 4, twiddle",
      .notChecked "Parts.tls" "a contract over all states",
      .notChecked "Parts.tlm" "a contract over all states",
      .notChecked "Parts.lib" "a contract over all states",
      .notChecked "Parts.drain" "a contract over all states",
      .notChecked "Parts.drainRepl" "a contract over all states",
      .notChecked "Parts.memcpy" "a contract over all states",
      .notChecked "Entry.pre.pre.Ready" "free: c.j, c.J, c.H are readJobP, readJ, readHeap of the ghosts mCommit, pin, cx, flags, which the row does not choose",
      .notChecked "Entry.pre.pre.forall" "free: c.j, c.J, c.H are readJobP, readJ, readHeap of the ghosts mCommit, pin, cx, flags, which the row does not choose",
      .notChecked "Entry.pre.pre.forall#2" "free: c.j, c.J, c.H are readJobP, readJ, readHeap of the ghosts mCommit, pin, cx, flags, which the row does not choose",
      .notChecked "Entry.pre.pre.forall#3" "free: c.j, a law over all memories (the job is free)",
      .notChecked "TransformPreOnceTo.forall" "free: c.j, a law over all memories (the job is free)",
      .notChecked "TransformPreOnceTo.forall#2" "free: c.j, c.J, c.H are readJobP, readJ, readHeap of the ghosts mCommit, pin, cx, flags, which the row does not choose",
      .notChecked "TransformPreOnceTo.forall#3" "free: c.j, c.J, c.H are readJobP, readJ, readHeap of the ghosts mCommit, pin, cx, flags, which the row does not choose",
      .notChecked "TransformPreOnceTo.forall#4" "free: c.j, a law over all memories (the job is free)",
      .notChecked "TransformPreOnceTo.forall#5" "free: c.j, a law over all memories (the job is free)",
      partsPremise "TransformPreOnceTo.DispatchOff" s_t (fun h R s ↦ letI : Host := h; dispatchOffParts R s tfS) s!"S = {tfS}",
      .notChecked "TransformPreOnceTo.JobOff" "free: c.j, c.J, c.H are readJobP, readJ, readHeap of the ghosts mCommit, pin, cx, flags, which the row does not choose",
      .notChecked "TransformPreOnceTo.InTaskOff" "free: c.j, c.J, c.H are readJobP, readJ, readHeap of the ghosts mCommit, pin, cx, flags, which the row does not choose",
      .notChecked "TransformPreOnceTo.exists" "it has the sink's contract (SinkAdmissible) in it; its state clauses are the + line of TransformPre",
      .notChecked "TransformPreOnceTo.SinkAdmissibleOnceTo" "a contract over all states (the sink's code between the threads, its stops AllocAbort)",
      partsPremise "TransformPreOnceTo.CallerMem" s_t (fun h R s ↦ letI : Host := h; callerMemParts R s tfS) s!"S = {tfS}",
      .notChecked "SinkSpecTo" "a contract over all states (the sink's call alone, its stops AllocAbort)",
      .notChecked "Steps" "free: c.j, a law over all memories (the job is free)",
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
      .notChecked "forall" "free: c.j, a law over all memories (the job is free)",
      .notChecked "AtM" "open: no check written: At2 at directive 842 (the frame's ghosts g, MidAt, the pool's LateM and RowsD on the state mid)",
] ++ tfStackPremises s_t "Parts." ++ transformEntry s_t ++ [codeAt c_t s_t] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
