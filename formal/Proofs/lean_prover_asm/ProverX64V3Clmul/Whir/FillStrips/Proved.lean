module

public import ProverX64V3Clmul.Whir.FillStrips.Strips
public import ProverX64V3Clmul.Whir.FillStrips.Windows

/-!
# The sparse transform's first pass: the job's contract, proved

- `winRun`: an occupied window, from the test of `occupied` to the next window.
- `fillStripsRun`: **every claim of the job** fills its windows' strips, or a refused allocation of a vector stops it.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk

public section

/-- **An occupied window.** -/
theorem winRun [Host] (rt : Runtime) (Q : Nat) : WinRun rt Q :=
  fun k S n w b tb ids A D c m stop End b1 d st hp hq hS hSQ h hb hstop z1 hs hwg hwc ho hA cont ↦ by
  have hcl := h.cl (ids := ids) (tb := tb) b
  refine Cl.runs (Eventually.bindR (toC hp h hs hwc ho hA) fun st1 ⟨g1, h1⟩ ↦ Eventually.monoR (zeroF hp h hs z1 hwc h1) fun st2 ⟨g2, h2⟩ ↦ .inr ?_)
  refine toL (n := n + 3) hp h hs z1 hwc ho hS hstop h2 fun st3 b2 g3 d3 h0 z2 hs3 h3 ↦ ?_
  refine Cl.runs (Eventually.monoR (scat hp h hs3 z1 z2 hwc ho h0 h3) fun st4 ⟨g4, h4⟩ ↦ .inr ?_)
  refine toT (n := n + 2) hp h hs3 z1 z2 hwg hwc ho hS hstop h4 fun st5 b3 g5 d5 H h5 ↦ ?_
  refine Cl.runs (Eventually.monoR (run2 (allSteps hp H hb hS hq hSQ h5)) fun st6 ⟨g6, h6⟩ ↦ .inr ?_)
  refine toF3 (n := n) hp H hS h6 fun st7 g7 d7 hs7 h7 ↦ ?_
  exact Cl.runs (Eventually.monoR (strips hp h hb hS hs7 z1 hwg hwc ho h7) fun st8 h8 ↦ .inr (cont st8 d7 hs7 h8))

/-- **The job's contract.** -/
theorem fillStripsRun [Host] : FillStripsRun := fillStripsRun_of winRun

#guard_axioms fillStripsRun

end

end ProverX64V3Clmul.Whir.FillStrips
