module

public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import ProverX64V3Clmul.Runtime.Witness.SiteEnds.Kit
import ProverAsm.Heavy

/-!
# An experiment: the checks of the dispatch sites in `Prove`

`…_ends`: the check beside the checker of the site's wait, for each site. `…_wait`: that checker, for the sites that have no proof of their dispatch yet. The number is the directive after the call of `drain`.
-/

namespace ProverX64V3Clmul.Runtime.Witness.SiteEnds.SitesProve

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.DrainStep

public section

theorem cpuProveExecution_272_ends : endChecks stopEntries ProverX64V3Clmul.Prove.CpuProveExecution.code 272 21 20 = true := by decide +kernel

theorem cpuProveExecution_1108_ends : endChecks stopEntries ProverX64V3Clmul.Prove.CpuProveExecution.code 1108 19 18 = true := by decide +kernel

theorem cpuProveExecution_1934_ends : endChecks stopEntries ProverX64V3Clmul.Prove.CpuProveExecution.code 1934 18 17 = true := by decide +kernel

theorem cpuProveExecution_2232_ends : endChecks stopEntries ProverX64V3Clmul.Prove.CpuProveExecution.code 2232 18 17 = true := by decide +kernel

theorem cpuProveExecution_2508_ends : endChecks stopEntries ProverX64V3Clmul.Prove.CpuProveExecution.code 2508 19 18 = true := by decide +kernel

end

end ProverX64V3Clmul.Runtime.Witness.SiteEnds.SitesProve
