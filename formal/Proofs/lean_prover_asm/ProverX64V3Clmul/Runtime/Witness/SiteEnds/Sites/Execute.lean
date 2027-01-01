module

public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Bridge.ProverX64V3Clmul.Code.Execute.RowSetAppend
public import ProverX64V3Clmul.Runtime.Witness.SiteEnds.Kit
import ProverAsm.Heavy

/-!
# An experiment: the checks of the dispatch sites in `Execute`

`…_ends`: the check beside the checker of the site's wait, for each site. `…_wait`: that checker, for the sites that have no proof of their dispatch yet. The number is the directive after the call of `drain`.
-/

namespace ProverX64V3Clmul.Runtime.Witness.SiteEnds.SitesExecute

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.DrainStep

public section

theorem executeExecuteOnce_300_ends : endChecks stopEntries ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code 300 21 20 = true := by decide +kernel

theorem segmentsRun_2066_ends : endChecks stopEntries ProverX64V3Clmul.Execute.SegmentsRun.code 2066 18 17 = true := by decide +kernel

theorem segmentsRun_3776_ends : endChecks stopEntries ProverX64V3Clmul.Execute.SegmentsRun.code 3776 18 17 = true := by decide +kernel

theorem segmentsRun_4007_ends : endChecks stopEntries ProverX64V3Clmul.Execute.SegmentsRun.code 4007 18 17 = true := by decide +kernel

theorem rowSetAppend_332_ends : endChecks stopEntries ProverX64V3Clmul.Execute.RowSetAppend.code 332 20 19 = true := by decide +kernel

theorem rowSetAppend_970_ends : endChecks stopEntries ProverX64V3Clmul.Execute.RowSetAppend.code 970 19 18 = true := by decide +kernel

theorem rowSetAppend_1617_ends : endChecks stopEntries ProverX64V3Clmul.Execute.RowSetAppend.code 1617 20 19 = true := by decide +kernel

theorem rowSetAppend_2261_ends : endChecks stopEntries ProverX64V3Clmul.Execute.RowSetAppend.code 2261 19 18 = true := by decide +kernel

theorem rowSetAppend_2906_ends : endChecks stopEntries ProverX64V3Clmul.Execute.RowSetAppend.code 2906 19 18 = true := by decide +kernel

theorem rowSetAppend_3551_ends : endChecks stopEntries ProverX64V3Clmul.Execute.RowSetAppend.code 3551 19 18 = true := by decide +kernel

end

end ProverX64V3Clmul.Runtime.Witness.SiteEnds.SitesExecute
