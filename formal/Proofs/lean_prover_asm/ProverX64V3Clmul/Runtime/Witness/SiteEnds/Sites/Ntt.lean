module

public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
public import Bridge.ProverX64V3Clmul.Code.Ntt.SourceReplicate
public import Bridge.ProverX64V3Clmul.Code.Ntt.DeepPassWithMessage
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
public import ProverX64V3Clmul.Runtime.Witness.SiteEnds.Kit
import ProverAsm.Heavy

/-!
# An experiment: the checks of the dispatch sites in `Ntt`

`…_ends`: the check beside the checker of the site's wait, for each site. `…_wait`: that checker, for the sites that have no proof of their dispatch yet. The number is the directive after the call of `drain`.
-/

namespace ProverX64V3Clmul.Runtime.Witness.SiteEnds.SitesNtt

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.DrainStep

public section

theorem additiveNttF64Transform_347_ends : endChecks stopEntries ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code 347 20 19 = true := by decide +kernel

theorem additiveNttF64Transform_660_ends : endChecks stopEntries ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code 660 19 18 = true := by decide +kernel

theorem additiveNttF64Transform_1078_ends : endChecks stopEntries ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code 1078 20 19 = true := by decide +kernel

theorem additiveNttF64Transform_1287_ends : endChecks stopEntries ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code 1287 20 19 = true := by decide +kernel

theorem sourceReplicate_109_ends : endChecks stopEntries ProverX64V3Clmul.Ntt.SourceReplicate.code 109 19 18 = true := by decide +kernel

theorem deepPassWithMessage_113_ends : endChecks stopEntries ProverX64V3Clmul.Ntt.DeepPassWithMessage.code 113 19 18 = true := by decide +kernel
theorem deepPassWithMessage_113_wait : waitChecks ProverX64V3Clmul.Ntt.DeepPassWithMessage.code 113 18 .r14 [] [(.r12, 2 ^ 63)] = true := by decide +kernel

theorem additiveNttF64Rows_646_ends : endChecks stopEntries ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code 646 20 19 = true := by decide +kernel

theorem additiveNttF64Rows_1445_ends : endChecks stopEntries ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code 1445 21 20 = true := by decide +kernel

theorem additiveNttF64Rows_2079_ends : endChecks stopEntries ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code 2079 21 20 = true := by decide +kernel

end

end ProverX64V3Clmul.Runtime.Witness.SiteEnds.SitesNtt
