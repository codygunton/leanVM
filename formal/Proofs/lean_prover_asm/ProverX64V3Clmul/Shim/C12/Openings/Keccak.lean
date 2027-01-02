import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsStretch
import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsQuot
import ProverAsm.Heavy

/-!
# C12.11, clause 16: the opening of the sums' dispatch in `Witness::prove`

`to_sums`: from the cut `c1018` of `Witness::prove` (directive 1018, which `to1018` reaches), with two threads and two tasks or
more, the run is at the store that opens the sums' dispatch, with `StepSums.SiteProve.AtOpen`. No other end.
-/

namespace Deployment.C12.Openings

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.KeccakGkr.Prove

/-- **The sums' opening is reached** from `c1018`. -/
theorem to_sums [Host] {k : Nat} {c : Call} (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g st (rtRel (RelC c))) (hT : 2 ≤ c.X.T)
    (hN : 2 ≤ nM c / 512) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) (hS : StepSums.stackRoom StepSums.L2 c.rt.budget Sd) :
    Eventually (step1 Host.exe) (fun o ↦ ∃ tns sps lines σc, StepSums.SiteProve.AtOpen k c.rt Sd c.X.T c.X.tbs c.X.off c.X.cell
      σc lines c.X.p c.X.wp (c.base + 16#64) (layM c g tns sps) o) st := by
  obtain ⟨tns, sps, H⟩ := sumsHead_of he hA
  obtain ⟨⟨lines, σc, hr⟩, -⟩ := id H.run
  have hk := (sumsHeadK hA hr).kit he (sumsVt_kit he)
  refine (ProverX64V3Clmul.DispKit.head_ends kitH2 hp hk).bind fun s1 h1 ↦ ?_
  rcases h1 with ⟨-, hlt⟩ | h
  · have h64 : c.X.T < 2 ^ 64 := by
      have h := (ProverX64V3Clmul.Runtime.PoolAt.array (hr.disp.pool hT).pool).2
      unfold NoWrap workerBytes at h
      omega
    rw [Nat.mod_eq_of_lt h64] at hlt
    omega
  · exact (ProverX64V3Clmul.DispKit.open_step (H := kitH2) hp hk open2 open2_ok kitD2.okN kitD2.okSl h).mono
      fun o ⟨hcore, hshut⟩ ↦ ⟨tns, sps, lines, σc, sums_atOpen he hA H hr hT hSd hS hcore hshut⟩

#guard_axioms to_sums

end Deployment.C12.Openings
