module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddRoot
public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts

/-!
# C3.05: 

`Deployment.C3.Target.add_root_spec`. The entry of `ProverState::add_root`.

The variables, and how each is read from the record:

- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `S : ℕ`: the stack of `RtPre`: `libStackW2` (the row has no other value)
- `q : Prop`: any condition under which the proof is short: free
- `σ : RtState`: the runtime's state at the stop, as `Stop.σ` chooses it (`rtPreB` prints it)
- `sponge : Sponge`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `proof : List UInt8`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `openings : List (List UInt8)`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `h : PsHeap`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `root : Digest256`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):



-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript

@[expose] public section

def rowC3_05 : Row :=
  let c_f := symOf (ProverX64V3Clmul.Transcript.ProverStateAddRoot.code)
  let s_f := c_f
  { id := "C3.05", thm := "Deployment.C3.Target.add_root_spec", work := ["C3.05"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Transcript.ProverStateAddRoot.code),
      .notChecked "DuplexSpec" "a contract over all states",
      .notChecked "ReserveStop" "a contract over all states",
      .notChecked "forall" "free: q, any condition; proof",
      psCallPreK s_f "pre.AddRootPre.PsCallPre" (addRootStack libStackW2) (·.reg .rdi)
        (fun h s ↦ letI : Host := h; [(TranscriptTier.rcAddr, TranscriptTier.rcSize), (s.reg .rsi, digestSize)]),
      rcAtK s_f "pre.AddRootPre.RcAt",
      noGroundK s_f "pre.AddRootPre.ground" (·.reg .rdi),
      atStop s_f "pre.AddRootPre.BytesAt" (fun s ↦ let ra := s.reg .rsi; bytesB s ra (LeanVM.Protocol.KeccakHash.digestBytes #v[wordOf s ra 0, wordOf s ra 1, wordOf s ra 2, wordOf s ra 3])) argsText "root: its four words",
{ codeAt (symOf (ProverX64V3Clmul.Transcript.ProverStateAddRoot.code)) s_f with name := "+ the code of placement 1 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
