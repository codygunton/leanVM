module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.FoldSite
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.TabSite
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.JobSite

/-!
# The two dispatches of the rounds as sites (x86-64)

`foldKit`, `tabKit`: the walks of the sites of `Round::fold`'s job and of the first table's, as `job_run` takes them.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open ProverX64V3Clmul.KeccakGkr.ProverProveLayer

@[expose] public section
variable [Kraken.Labels]

/-- The site of `Round::fold`'s job. -/
def foldKit : SiteKit foldK := ⟨foldD, foldI, foldC, foldC_ok, jumpTargets, foldCuts [7142], _, foldOpen, foldOpen_ok, rfl, rfl, rfl, rfl, rfl⟩

/-- The site of the first table's job. -/
def tabKit : SiteKit tabK := ⟨tabD, tabI, tabC, tabC_ok, jumpTargets, tabCuts [5235], _, tabOpen, tabOpen_ok, rfl, rfl, rfl, rfl, rfl⟩

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
