module

public import ProverX64V3Clmul.Shim.P08.AppendStatement
import ProverX64V3Clmul.DropGlue.RunVec2
import ProverX64V3Clmul.Pool.FinishCall.Finish
import ProverX64V3Clmul.Pool.FinishCall.FinishRows
import ProverX64V3Clmul.Trace.Append.Body.Whole
import ProverAsm.Heavy

/-!
# P.08: a nonempty `finish`, up to the end of the outputs' drops

`p08AppendCountFixup`: `P08AppendCountFixup`, from `finish_to_append_in`, `append_whole_in` and `FinG.outs_end` at the stops `AtStop`: the target's callees may
end in any stop, so `finish_to_drops`, which asks for callees that stop only at a failed allocation, does not apply.
-/

namespace ProverX64V3Clmul.Wave0

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Pool.FinishCall
open ProverX64V3Clmul.Trace.Append.Body (append_whole_in)

public section

/-- **P.08, a nonempty `finish`**: `P08AppendCountFixup`. -/
theorem p08AppendCountFixup [Host] : P08AppendCountFixup := by
  intro c s t yp p n es' bl own σ tb st P l0 z kt kc ka kd ks kk ko kr kg Sf h h0 hS hz hp hpT hpC hpA hpD hpS hpK hpO hpR hpG hdk hd h208 hbud
    hres hcpy halloc hgrow hmal hres24 htls hplt hfree hfreeO hSf
  obtain ⟨obl, fx, sb, hF, hx, hc, hpcs, e, o, f, -⟩ := h.finIn (entryHeld_of_pre h0) hS hz
  refine ⟨obl, fx, _, rfl, f, ?_⟩
  refine (finish_to_append_lines hp hpT hpC hdk hd h208 hbud hres hcpy halloc hF hx hc hpcs h.base.at'.1 h.base.at'.2 h.base.df
    rfl).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨hpc1, σ1, l1, m1, σ2, l2, m2, b, σ', pp, hO, hC, hret, -, hA⟩
  · exact .done _ (.inl h1)
  refine (append_whole_in (Stp := AtStop) hpA hpD hpS hpK hd hgrow.stop hmal hres24.stop htls hplt hfree (Nat.le_trans (by decide) h208)
    (hbud.trans (Nat.le_add_right _ _)) hA hpc1).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨σE, l, hr⟩
  · exact .done _ (.inl h2)
  exact (FinG.outs_end hp hfree (DropGlue.RunVec2.runVec2DropH_placed hpO hpR hpG hdk hfreeO hSf) hO hC.1 hret hA o e hx hc hr).mono
    fun st3 ⟨a, σ3, w, r, d1, dS, hh, H, b1, b2, _⟩ ↦ .inr ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, st1.data, σ3, l, hO, hC.1, a, w.toLeft,
      fun r0 hwf hold ↦ r r0 _ hwf hold (H.partsRows hpcs), d1, dS, hh, H, b1, b2⟩

end

#guard_axioms p08AppendCountFixup

end ProverX64V3Clmul.Wave0
