module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.FoldEdges
import all ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.FoldWalks

/-!
# The position rounds of `prove_layer`: the terms of the fold of a pair of table entries (x86-64)

`foldTabs`: the terms of each cut's words, and at the end those of the results; `s…`: each edge with its terms.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.KeccakGkr.RowsSums

set_option Elab.async false

public section

theorem foldTabs : tabs D outOk foldSteps [] = true := by decide +kernel

theorem s9108 : stageT D nm9108 gs9108 c9096P c9108 w9096.S0 limF e9096 e9108 = true := stageT_of k9108 (tabs_at foldTabs 0 (by decide))

theorem s9122 : stageT D nm9122 gs9122 c9108 c9122 w9108.S0 limF e9108 e9122 = true := stageT_of k9122 (tabs_at foldTabs 1 (by decide))

theorem s9155 : stageT D nm9155 gs9155 c9122 c9155 w9122.S0 limF e9122 e9155 = true := stageT_of k9155 (tabs_at foldTabs 2 (by decide))

theorem s9169 : stageT D nm9169 gs9169 c9155 c9169 w9155.S0 limF e9155 e9169 = true := stageT_of k9169 (tabs_at foldTabs 3 (by decide))

theorem s9195 : stageT D nm9195 gs9195 c9169 c9195 w9169.S0 limF e9169 e9195 = true := stageT_of k9195 (tabs_at foldTabs 4 (by decide))

theorem s9219 : stageT D nm9219 gs9219 c9195 c9219 w9195.S0 limF e9195 e9219 = true := stageT_of k9219 (tabs_at foldTabs 5 (by decide))

theorem s9243 : stageT D nm9243 gs9243 c9219 c9243 w9219.S0 limF e9219 e9243 = true := stageT_of k9243 (tabs_at foldTabs 6 (by decide))

theorem s9263 : stageT D nm9263 gs9263 c9243 c9263 w9243.S0 limF e9243 e9263 = true := stageT_of k9263 (tabs_at foldTabs 7 (by decide))

theorem s9299 : stageT D nm9299 gs9299 c9263 c9299 w9263.S0 limF e9263 e9299 = true := stageT_of k9299 (tabs_at foldTabs 8 (by decide))

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Fold
