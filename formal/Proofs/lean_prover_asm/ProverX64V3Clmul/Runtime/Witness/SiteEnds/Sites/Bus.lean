module

public import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
public import ProverX64V3Clmul.Runtime.Witness.SiteEnds.Kit
import ProverAsm.Heavy

/-!
# An experiment: the checks of the dispatch sites in `Bus`

`…_ends`: the check beside the checker of the site's wait, for each site. `…_wait`: that checker, for the sites that have no proof of their dispatch yet. The number is the directive after the call of `drain`.
-/

namespace ProverX64V3Clmul.Runtime.Witness.SiteEnds.SitesBus

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.DrainStep

public section

theorem leafProveBalance_2514_ends : endChecks stopEntries ProverX64V3Clmul.Bus.LeafProveBalance.code 2514 19 18 = true := by decide +kernel
theorem leafProveBalance_2514_wait : waitChecks ProverX64V3Clmul.Bus.LeafProveBalance.code 2514 18 .r15 [] [] = true := by decide +kernel

theorem tableSumcheckProve_2275_ends : endChecks stopEntries ProverX64V3Clmul.Bus.TableSumcheckProve.code 2275 18 17 = true := by decide +kernel
theorem tableSumcheckProve_2275_wait : waitChecks ProverX64V3Clmul.Bus.TableSumcheckProve.code 2275 17 .rbx [] [] = true := by decide +kernel

theorem tableSumcheckProve_4270_ends : endChecks stopEntries ProverX64V3Clmul.Bus.TableSumcheckProve.code 4270 20 19 = true := by decide +kernel
theorem tableSumcheckProve_4270_wait : waitChecks ProverX64V3Clmul.Bus.TableSumcheckProve.code 4270 19 .rbx [] [] = true := by decide +kernel

theorem tableSumcheckProve_5190_ends : endChecks stopEntries ProverX64V3Clmul.Bus.TableSumcheckProve.code 5190 22 21 = true := by decide +kernel
theorem tableSumcheckProve_5190_wait : waitChecks ProverX64V3Clmul.Bus.TableSumcheckProve.code 5190 21 .r14 [632, 192] [] = true := by decide +kernel

theorem gkrProveProductsWith_787_ends : endChecks stopEntries ProverX64V3Clmul.Bus.GkrProveProductsWith.code 787 20 19 = true := by decide +kernel
theorem gkrProveProductsWith_787_wait : waitChecks ProverX64V3Clmul.Bus.GkrProveProductsWith.code 787 19 .r14 [] [] = true := by decide +kernel

theorem gkrProveProductsWith_3578_ends : endChecks stopEntries ProverX64V3Clmul.Bus.GkrProveProductsWith.code 3578 19 18 = true := by decide +kernel
theorem gkrProveProductsWith_3578_wait : waitChecks ProverX64V3Clmul.Bus.GkrProveProductsWith.code 3578 18 .r15 [40] [] = true := by decide +kernel

theorem gkrProveProductsWith_3893_ends : endChecks stopEntries ProverX64V3Clmul.Bus.GkrProveProductsWith.code 3893 18 17 = true := by decide +kernel
theorem gkrProveProductsWith_3893_wait : waitChecks ProverX64V3Clmul.Bus.GkrProveProductsWith.code 3893 17 .r15 [] [] = true := by decide +kernel

theorem gkrProveProductsWith_5772_ends : endChecks stopEntries ProverX64V3Clmul.Bus.GkrProveProductsWith.code 5772 19 18 = true := by decide +kernel
theorem gkrProveProductsWith_5772_wait : waitChecks ProverX64V3Clmul.Bus.GkrProveProductsWith.code 5772 18 .rbx [] [] = true := by decide +kernel

theorem gkrProveProductsWith_6830_ends : endChecks stopEntries ProverX64V3Clmul.Bus.GkrProveProductsWith.code 6830 19 18 = true := by decide +kernel
theorem gkrProveProductsWith_6830_wait : waitChecks ProverX64V3Clmul.Bus.GkrProveProductsWith.code 6830 18 .r15 [512] [] = true := by decide +kernel

theorem gkrProveProductsWith_8059_ends : endChecks stopEntries ProverX64V3Clmul.Bus.GkrProveProductsWith.code 8059 18 17 = true := by decide +kernel
theorem gkrProveProductsWith_8059_wait : waitChecks ProverX64V3Clmul.Bus.GkrProveProductsWith.code 8059 17 .r15 [] [] = true := by decide +kernel

end

end ProverX64V3Clmul.Runtime.Witness.SiteEnds.SitesBus
