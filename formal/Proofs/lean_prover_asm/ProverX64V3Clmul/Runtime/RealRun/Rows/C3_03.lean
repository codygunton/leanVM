module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirStateObserve
public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts

/-!
# C3.03: 

`Deployment.C3.Target.observe_spec`. The entry of `FiatShamirState::observe`.

The variables, and how each is read from the record:

- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `sponge : Sponge`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `x : E`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):



-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript

@[expose] public section

def rowC3_03 : Row :=
  let c_f := symOf (ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code)
  let s_f := c_f
  { id := "C3.03", thm := "Deployment.C3.Target.observe_spec", work := ["C3.03"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code),
      .notChecked "DuplexSpec" "a contract over all states",
      dfK s_f "pre.ObservePre.df",
      atStop s_f "pre.ObservePre.StackOk" (fun s ↦ stackB s (observeStack)) fun s ↦ s!"rsp {s.reg .rsp}",
      rcAtK s_f "pre.ObservePre.RcAt",
      .notChecked "pre.ObservePre.FsAt" "open: FsAt m.dmem (reg m rdi) sponge",
      .notChecked "pre.ObservePre.ground" "open: sponge.ground = none",
      .notChecked "pre.ObservePre.BytesAt" "open: BytesAt m.dmem (reg m rsi) x.toBytes",
      .notChecked "pre.ObservePre.Disjoint" "open: Disjoint [stackRegion m observeStack, (rcAddr, rcSize), (reg m rdi, st",
{ codeAt (symOf (ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code)) s_f with name := "+ the code of placement 1 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
