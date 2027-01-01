module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateIntoProof
public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts

/-!
# C3.08: 

`Deployment.C3.Target.intoProof_spec`. The entry of `ProverState::into_proof`.

The variables, and how each is read from the record:

- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `S : ℕ`: the stack of `RtPre`: `libStackW2` (the row has no other value)
- `q : Prop`: any condition under which the proof and the openings are short: free
- `σ : RtState`: the runtime's state at the stop, as `Stop.σ` chooses it (`rtPreB` prints it)
- `sponge : Sponge`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `proof : List UInt8`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `openings : List (List UInt8)`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `h : PsHeap`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):



-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript

@[expose] public section

def rowC3_08 : Row :=
  let c_f := symOf (ProverX64V3Clmul.Transcript.ProverStateIntoProof.code)
  let s_f := c_f
  { id := "C3.08", thm := "Deployment.C3.Target.intoProof_spec", work := ["C3.08"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Transcript.ProverStateIntoProof.code),
      .notChecked "ReserveStop" "a contract over all states",
      .notChecked "FreeSpec" "a contract over all states",
      .notChecked "forall" "free: q, any condition; proof",
      psCallPreK s_f "pre.IntoProofPre.PsCallPre" (intoProofStack libStackW2) (·.reg .rsi)
        (fun _ s ↦ [(s.reg .rdi, vecSize)]),
      atStop s_f "pre.IntoProofPre.Mapped" (fun s ↦ mappedAtB s ((s.reg .rdi)) (vecSize)) fun s ↦ s!"rsp {s.reg .rsp}",
      atHost s_f "pre.IntoProofPre.GotApart" (fun h s ↦ letI : Host := h; gotApartB ((s.reg .rdi)) (vecSize)) fun _ s ↦ s!"rsp {s.reg .rsp}",
{ codeAt (symOf (ProverX64V3Clmul.Transcript.ProverStateIntoProof.code)) s_f with name := "+ the code of placement 1 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
