module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirStateDuplex
public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts

/-!
# C3.01: 

`Deployment.C3.Target.duplex_spec`. The entry of `FiatShamirState::duplex`.

The variables, and how each is read from the record:

- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `sponge : Sponge`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):



-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript

@[expose] public section

def rowC3_01 : Row :=
  let c_f := symOf (ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code)
  let s_f := c_f
  { id := "C3.01", thm := "Deployment.C3.Target.duplex_spec", work := ["C3.01"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code),
      dfK s_f "pre.DuplexPre.df",
      atStop s_f "pre.DuplexPre.StackOk" (fun s ↦ stackB s (duplexStack)) fun s ↦ s!"rsp {s.reg .rsp}",
      rcAtK s_f "pre.DuplexPre.RcAt",
      .notChecked "pre.DuplexPre.FsAt" "open: FsAt m.dmem (reg m rsi) sponge",
      atStop s_f "pre.DuplexPre.Mapped" (fun s ↦ mappedAtB s ((s.reg .rdi)) (scalarSize)) fun s ↦ s!"rsp {s.reg .rsp}",
      .notChecked "pre.DuplexPre.Disjoint" "open: Disjoint [stackRegion m duplexStack, (rcAddr, rcSize), (reg m rsi, sta",
{ codeAt (symOf (ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code)) s_f with name := "+ the code of placement 1 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
