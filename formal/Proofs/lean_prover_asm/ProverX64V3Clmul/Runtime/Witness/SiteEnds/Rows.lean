module

public import ProverX64V3Clmul.Ntt.RowsDisp.BrSite
public import ProverX64V3Clmul.Ntt.RowsDisp.Sites
public import ProverAsm.Runtime.LibcWitness.DrainStep
import ProverAsm.Heavy

/-! # An experiment: all that the NTT's dispatch of `built_rows` (`br1Site`) needs more beside an abstract `drain` -/

namespace ProverX64V3Clmul.Runtime.Witness.SiteEnds.Rows

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.DrainStep

public section

open Ntt.RowsDisp

theorem checks : endChecks stopEntries Ntt.AdditiveNttF64Rows.code br1Site.ret (20 + 1) 20 = true := by decide +kernel

theorem claims : ∀ F ∈ [Ntt.BuiltRows.Arm.code .stage, Ntt.BuiltRows.Arm.code .built, Std.AllocGlobal2.code, Std.RawVecInnerFinishGrow.code, Runtime.Register.code],
    (apart F Ntt.AdditiveNttF64Rows.code && noLabels stopEntries F) = true := by decide +kernel

variable [Host] {k : Nat} {p : BitVec 64} {m : MachineData}

theorem ends (hs : LabelsAlone stopEntries) (hp : Placed Ntt.AdditiveNttF64Rows.code k) (hdi : reg m .rdi = p) :
    SiteEnds stopEntries (Host.addrOf (k + (br1Site.ret + 20))) (Quiet.Inv (br1Site.waitCtx p m) (k + br1Site.ret) br1Site.waitTable) AtStop m :=
  site_ends (C := br1Site.waitCtx p m) hs hp checks hdi br1Site_ok.wait br1Site_ok.last fun _ h ↦ h

#guard_axioms ends

end

end ProverX64V3Clmul.Runtime.Witness.SiteEnds.Rows
