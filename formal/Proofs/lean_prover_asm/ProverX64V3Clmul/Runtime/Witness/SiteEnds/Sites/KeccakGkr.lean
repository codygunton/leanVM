module

public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessFromCommitted
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
public import ProverX64V3Clmul.Runtime.Witness.SiteEnds.Kit
import ProverAsm.Heavy

/-!
# An experiment: the checks of the dispatch sites in `KeccakGkr`

`…_ends`: the check beside the checker of the site's wait, for each site. `…_wait`: that checker, for the sites that have no proof of their dispatch yet. The number is the directive after the call of `drain`.
-/

namespace ProverX64V3Clmul.Runtime.Witness.SiteEnds.SitesKeccakGkr

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.DrainStep

public section

theorem witnessFromCommitted_255_ends : endChecks stopEntries ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted.code 255 19 18 = true := by decide +kernel

theorem witnessProve_802_ends : endChecks stopEntries ProverX64V3Clmul.KeccakGkr.WitnessProve.code 802 20 19 = true := by decide +kernel
theorem witnessProve_802_wait : waitChecks ProverX64V3Clmul.KeccakGkr.WitnessProve.code 802 19 .r15 [] [] = true := by decide +kernel

theorem witnessProve_1072_ends : endChecks stopEntries ProverX64V3Clmul.KeccakGkr.WitnessProve.code 1072 20 19 = true := by decide +kernel

theorem witnessProve_1462_ends : endChecks stopEntries ProverX64V3Clmul.KeccakGkr.WitnessProve.code 1462 20 19 = true := by decide +kernel
theorem witnessProve_1462_wait : waitChecks ProverX64V3Clmul.KeccakGkr.WitnessProve.code 1462 19 .r15 [] [] = true := by decide +kernel

theorem openOpen_180_ends : endChecks stopEntries ProverX64V3Clmul.KeccakGkr.OpenOpen.code 180 19 18 = true := by decide +kernel
theorem openOpen_180_wait : waitChecks ProverX64V3Clmul.KeccakGkr.OpenOpen.code 180 18 .rbp [] [(.r15, 2 ^ 63)] = true := by decide +kernel

theorem openOpen_614_ends : endChecks stopEntries ProverX64V3Clmul.KeccakGkr.OpenOpen.code 614 18 17 = true := by decide +kernel

theorem openOpen_1022_ends : endChecks stopEntries ProverX64V3Clmul.KeccakGkr.OpenOpen.code 1022 20 19 = true := by decide +kernel

theorem openOpen_1465_ends : endChecks stopEntries ProverX64V3Clmul.KeccakGkr.OpenOpen.code 1465 20 19 = true := by decide +kernel

theorem openOpen_2157_ends : endChecks stopEntries ProverX64V3Clmul.KeccakGkr.OpenOpen.code 2157 18 17 = true := by decide +kernel
theorem openOpen_2157_wait : waitChecks ProverX64V3Clmul.KeccakGkr.OpenOpen.code 2157 17 .r12 [] [] = true := by decide +kernel

theorem proverProveLayer_661_ends : endChecks stopEntries ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code 661 20 19 = true := by decide +kernel
theorem proverProveLayer_661_wait : waitChecks ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code 661 19 .r12 [] [] = true := by decide +kernel

theorem proverProveLayer_2611_ends : endChecks stopEntries ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code 2611 20 19 = true := by decide +kernel
theorem proverProveLayer_2611_wait : waitChecks ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code 2611 19 .r13 [] [] = true := by decide +kernel

theorem proverProveLayer_5247_ends : endChecks stopEntries ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code 5247 20 19 = true := by decide +kernel
theorem proverProveLayer_5247_wait : waitChecks ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code 5247 19 .r15 [] [] = true := by decide +kernel

theorem proverProveLayer_7154_ends : endChecks stopEntries ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code 7154 20 19 = true := by decide +kernel
theorem proverProveLayer_7154_wait : waitChecks ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code 7154 19 .r15 [] [] = true := by decide +kernel

end

end ProverX64V3Clmul.Runtime.Witness.SiteEnds.SitesKeccakGkr
