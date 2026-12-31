module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Twiddle
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# C4.02: 

`Deployment.C4.Target.C402`. The entry of `AdditiveNttF64::twiddle`.

The variables, and how each is read from the record:

- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `dim : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `layer : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `block : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):



-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

def rowC4_02 : Row :=
  let c_f := symOf (ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code)
  let s_f := c_f
  { id := "C4.02", thm := "Deployment.C4.Target.C402", work := ["C4.02"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code),
      atStop s_f "pre.TwiddlePre.StackOk" (fun s ↦ stackB s (twiddleStack)) fun s ↦ s!"rsp {s.reg .rsp}",
      atHost s_f "pre.TwiddlePre.TablesAt" (fun h s ↦ letI : Host := h; tablesAtB s (twiddleStack) twiddleTables) fun _ s ↦ s!"rsp {s.reg .rsp}",
      .notChecked "pre.TwiddlePre.exists" "open: ∃ ev tb, NttAt m.dmem (reg m rdi) ev tb dim ∧ ∀ r ∈ nttRegions (reg m ",
      .notChecked "pre.TwiddlePre.le" "open: dim ≤ 63",
      atStop s_f "pre.TwiddlePre.toNat" (fun _ ↦ true) (fun s ↦ s!"rsp {s.reg .rsp}") "chosen: layer := (reg m rsi).toNat",
      .notChecked "pre.TwiddlePre.lt" "open: layer < dim",
      atStop s_f "pre.TwiddlePre.toNat#2" (fun _ ↦ true) (fun s ↦ s!"rsp {s.reg .rsp}") "chosen: block := (reg m rdx).toNat",
      atStop s_f "pre.TwiddlePre.lt#2" (fun s ↦ decide ((s.reg .rdx).toNat < 2 ^ (s.reg .rsi).toNat)) fun s ↦ s!"rsp {s.reg .rsp}",
{ codeAt (symOf (ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code)) s_f with name := "+ the code of placement 1 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
