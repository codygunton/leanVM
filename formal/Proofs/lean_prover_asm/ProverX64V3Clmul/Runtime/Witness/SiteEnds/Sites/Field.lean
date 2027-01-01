module

public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEvalPar
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqTable
public import ProverX64V3Clmul.Runtime.Witness.SiteEnds.Kit
import ProverAsm.Heavy

/-!
# An experiment: the checks of the dispatch sites in `Field`

`…_ends`: the check beside the checker of the site's wait, for each site. `…_wait`: that checker, for the sites that have no proof of their dispatch yet. The number is the directive after the call of `drain`.
-/

namespace ProverX64V3Clmul.Runtime.Witness.SiteEnds.SitesField

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.DrainStep

public section

theorem multilinearMleEvalPar_262_ends : endChecks stopEntries ProverX64V3Clmul.Field.MultilinearMleEvalPar.code 262 19 18 = true := by decide +kernel

theorem multilinearFillEqTable_202_ends : endChecks stopEntries ProverX64V3Clmul.Field.MultilinearFillEqTable.code 202 19 18 = true := by decide +kernel

end

end ProverX64V3Clmul.Runtime.Witness.SiteEnds.SitesField
