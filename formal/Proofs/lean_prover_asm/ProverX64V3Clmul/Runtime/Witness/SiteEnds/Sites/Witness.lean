module

public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill4
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill3
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill2
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5
public import ProverX64V3Clmul.Runtime.Witness.SiteEnds.Kit
import ProverAsm.Heavy

/-!
# An experiment: the checks of the dispatch sites in `Witness`

`…_ends`: the check beside the checker of the site's wait, for each site. `…_wait`: that checker, for the sites that have no proof of their dispatch yet. The number is the directive after the call of `drain`.
-/

namespace ProverX64V3Clmul.Runtime.Witness.SiteEnds.SitesWitness

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.DrainStep

public section

theorem tableFill4_159_ends : endChecks stopEntries ProverX64V3Clmul.Witness.TableFill4.code 159 19 18 = true := by decide +kernel

theorem tableFill3_410_ends : endChecks stopEntries ProverX64V3Clmul.Witness.TableFill3.code 410 19 18 = true := by decide +kernel

theorem tableFill2_426_ends : endChecks stopEntries ProverX64V3Clmul.Witness.TableFill2.code 426 19 18 = true := by decide +kernel

theorem tableFill_322_ends : endChecks stopEntries ProverX64V3Clmul.Witness.TableFill.code 322 19 18 = true := by decide +kernel

theorem tableFill5_429_ends : endChecks stopEntries ProverX64V3Clmul.Witness.TableFill5.code 429 19 18 = true := by decide +kernel

end

end ProverX64V3Clmul.Runtime.Witness.SiteEnds.SitesWitness
