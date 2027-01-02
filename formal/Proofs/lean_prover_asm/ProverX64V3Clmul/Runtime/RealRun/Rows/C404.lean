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
# C4.04: 

`Deployment.C4.Target.FirstData`. `transform`'s entry: the first data of the window and its transpose. The stop `entry` is the first arrival at `transform`.

The variables, and how each is read from the record:

- `c : Call`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `Ss`, `Sc`, `St`, `Sg`, `Sr : ℕ`: the model's stacks, chosen by the row (`tfStackText`: `rt.budget = Sr = Sc = St = libStackW2`, `Sg = rt.budget + 2384`, `Ss = Sg - 160`, `c.S = tfS`)
- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `Sc : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `St : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sg : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sr : ℕ`: a stack size of the model: chosen by the row, not read from the record

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- claim Eventually (_root_.step1 exe) (fun st => AtStop st ∨ (ReadsLanes c.T c.a.N c.a.numNtts c.a.start ∧ ∃ g, c.AtTls k g st) ∨ ¬ReadsLanes c.T c.a.N c.a.numNtts c.a.start ∧ c.a.windowRows = 2 ^ c.a.N ∧ c.TpEnd k c.inTask st ∧ ∀ r < 2 ^ (c.a.N - c.a.start), ∀ l < c.a.numNtts, BytesAt st.data.dmem (Stat …

`Call.Parts` and `Call.Entry` are predicates of the call `c`, read off the state at `transform`'s entry (`W2Ntt.lean`): the placements, the stacks the row chooses (`tfS`), `CallerMem` and `DispatchOff` for the keys of `Call.Entry` that follow from them, and the state clauses of `TransformPre`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC404 : Row :=
  let c_t := symOf (ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code)
  let s_t := c_t
  { id := "C4.04", thm := "Deployment.C4.Target.FirstData", work := ["C4.04"]
    stops := [{ id := s_t, sym := some c_t }]
    premises := [
      atStop s_t "exe" (fun _ ↦ true) (fun _ ↦ "") "chosen: c.exe := the host's executable",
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
      .notChecked "Entry.pre.pre.Ready" "free: c.j, c.J (the sink's job and its bytes), ghosts of the theorem that no run fixes",
      .notChecked "Entry.pre.pre.forall" "free: c.j, c.J (the sink's job and its bytes), ghosts of the theorem that no run fixes",
      .notChecked "Entry.pre.pre.forall#2" "free: c.j, c.J (the sink's job and its bytes), ghosts of the theorem that no run fixes",
      .notChecked "Entry.pre.pre.forall#3" "free: c.j, a law over all memories (the job is free)",
] ++ tfStackPremises s_t "Parts." ++ transformEntry s_t ++ [codeAt c_t s_t] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
