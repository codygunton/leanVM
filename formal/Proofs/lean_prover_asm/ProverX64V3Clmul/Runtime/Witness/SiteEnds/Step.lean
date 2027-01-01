module

public import ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen
public import ProverAsm.Runtime.LibcWitness.DrainStep
import ProverAsm.Heavy

/-! # An experiment: what KeccakGkr's dispatch in a cut walk (`step_sums::<1>` in `open`) needs beside an abstract `drain` -/

namespace ProverX64V3Clmul.Runtime.Witness.SiteEnds.Step

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.DrainStep

public section

open KeccakGkr.StepSums.SiteOpen

theorem checks : endChecks stopEntries KeccakGkr.OpenOpen.code 614 18 17 = true := by decide +kernel

theorem claims : ∀ F ∈ [KeccakGkr.OpenStepSumsClosure03.code, KeccakGkr.FoldGroup8.code, KeccakGkr.FoldGroup16.code, KeccakGkr.FoldGroup32.code, KeccakGkr.FoldGroup64.code],
    (apart F KeccakGkr.OpenOpen.code && noLabels stopEntries F) = true := by decide +kernel

variable [Host] {k : Nat} {p : BitVec 64} {m : MachineData}

theorem ends (hs : LabelsAlone stopEntries) (hp : Placed KeccakGkr.OpenOpen.code k) (hdi : reg m .rdi = p) :
    SiteEnds stopEntries (Host.addrOf (k + 631)) (Quiet.Inv (waitCtx p m) (k + 614) waitTable) AtStop m :=
  site_ends (C := waitCtx p m) hs hp checks hdi wait_check wait_last fun _ h ↦ h

theorem claim (hs : LabelsAlone stopEntries) (hp : Placed KeccakGkr.OpenOpen.code k) {q : Nat} {F : List Directive} (hF : Placed F q)
    (h : F ∈ [KeccakGkr.OpenStepSumsClosure03.code, KeccakGkr.FoldGroup8.code, KeccakGkr.FoldGroup16.code, KeccakGkr.FoldGroup32.code, KeccakGkr.FoldGroup64.code]) :
    @Placed (Host.haltAt ‹Host› stopEntries (Host.addrOf (k + (614 + 17)))) F q := claim_halt (c := 614) (n := 18) (o := 17) hs hF hp (claims F h) checks

#guard_axioms ends
#guard_axioms claim

end

end ProverX64V3Clmul.Runtime.Witness.SiteEnds.Step
