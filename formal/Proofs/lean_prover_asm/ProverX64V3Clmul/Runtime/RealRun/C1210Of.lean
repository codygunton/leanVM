module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1210
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SkipSite

/-!
# The numbers of the rows C12.10 and C12.13 are the site's
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open ProverX64V3Clmul.KeccakGkr.ProveLayer (skipK skipD)

public section

theorem skipN_site : skipN.head = skipK.head ∧ skipN.back = skipK.back ∧ skipN.fsz = skipK.fsz ∧ skipN.data = skipK.data ∧ skipN.itO = skipK.itO ∧ skipN.vt = skipK.vt ∧ skipN.tramp = skipK.tramp :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem skipN_un [Kraken.Labels] : skipN.un = skipD.un := rfl

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
