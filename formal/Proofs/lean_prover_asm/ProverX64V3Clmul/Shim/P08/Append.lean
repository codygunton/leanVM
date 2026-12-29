module

public import ProverX64V3Clmul.Shim.P08.AppendStatement
import ProverX64V3Clmul.Execute.SegRun.Top.FinDrops

/-!
# P.08: a nonempty `finish`, up to the end of the outputs' drops

`p08AppendCountFixup`: `P08AppendCountFixup`, by `AtFin.finish_to_drops`.
-/

namespace ProverX64V3Clmul.Wave0

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun.Top

public section

/-- **P.08, a nonempty `finish`**: `P08AppendCountFixup`. -/
theorem p08AppendCountFixup [Host] : P08AppendCountFixup := by
  intro c s t yp p n es' bl own σ tb st P l0 z kt kc ka kd ks kk ko kr kg Sf h h0 hS hz hp hpT hpC hpA hpD hpS hpK hpO hpR hpG hdk hd h208 hbud
    hres hcpy halloc hgrow hmal hres24 htls hplt hfree hfreeO hSf
  exact h.finish_to_drops h0 hS hz hp hpT hpC hpA hpD hpS hpK hpO hpR hpG hdk hd h208 hbud hres hcpy halloc hgrow hmal hres24 htls hplt hfree hfreeO hSf

end

#guard_axioms p08AppendCountFixup

end ProverX64V3Clmul.Wave0
