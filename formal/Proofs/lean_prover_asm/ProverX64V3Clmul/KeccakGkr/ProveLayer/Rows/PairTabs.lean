module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.PairEdges
import all ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.PairWalks

/-!
# The position rounds of `prove_layer`: the terms of a pair of table entries (x86-64)

`pairTabs`: the terms of each cut's words, and at the end those of the results; `s…`: each edge with its terms.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Pair

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.KeccakGkr.RowsSums

set_option Elab.async false

public section

theorem pairTabs : tabs D (fun e ↦ sumsOk σN e && sumsOk σE e) pairSteps [] = true := by decide +kernel

theorem s8459 : stageT D nm8459 gs8459 c8408P c8459 w8408.S0 limF e8408 e8459 = true := stageT_of k8459 (tabs_at pairTabs 0 (by decide))

theorem s8486 : stageT D nm8486 gs8486 c8459 c8486 w8459.S0 limF e8459 e8486 = true := stageT_of k8486 (tabs_at pairTabs 1 (by decide))

theorem s8512 : stageT D nm8512 gs8512 c8486 c8512 w8486.S0 limF e8486 e8512 = true := stageT_of k8512 (tabs_at pairTabs 2 (by decide))

theorem s8536 : stageT D nm8536 gs8536 c8512 c8536 w8512.S0 limF e8512 e8536 = true := stageT_of k8536 (tabs_at pairTabs 3 (by decide))

theorem s8559 : stageT D nm8559 gs8559 c8536 c8559 w8536.S0 limF e8536 e8559 = true := stageT_of k8559 (tabs_at pairTabs 4 (by decide))

theorem s8582 : stageT D nm8582 gs8582 c8559 c8582 w8559.S0 limF e8559 e8582 = true := stageT_of k8582 (tabs_at pairTabs 5 (by decide))

theorem s8598 : stageT D nm8598 gs8598 c8582 c8598 w8582.S0 limF e8582 e8598 = true := stageT_of k8598 (tabs_at pairTabs 6 (by decide))

theorem s8621 : stageT D nm8621 gs8621 c8598 c8621 w8598.S0 limF e8598 e8621 = true := stageT_of k8621 (tabs_at pairTabs 7 (by decide))

theorem s8659 : stageT D nm8659 gs8659 c8621 c8659 w8621.S0 limF e8621 e8659 = true := stageT_of k8659 (tabs_at pairTabs 8 (by decide))

theorem s8699 : stageT D nm8699 gs8699 c8659 c8699 w8659.S0 limF e8659 e8699 = true := stageT_of k8699 (tabs_at pairTabs 9 (by decide))

theorem s8746 : stageT D nm8746 gs8746 c8699 c8746 w8699.S0 limF e8699 e8746 = true := stageT_of k8746 (tabs_at pairTabs 10 (by decide))

theorem s8773 : stageT D nm8773 gs8773 c8746 c8773 w8746.S0 limF e8746 e8773 = true := stageT_of k8773 (tabs_at pairTabs 11 (by decide))

theorem s8804 : stageT D nm8804 gs8804 c8773 c8804 w8773.S0 limF e8773 e8804 = true := stageT_of k8804 (tabs_at pairTabs 12 (by decide))

theorem s8845 : stageT D nm8845 gs8845 c8804 c8845 w8804.S0 limF e8804 e8845 = true := stageT_of k8845 (tabs_at pairTabs 13 (by decide))

theorem s8867 : stageT D nm8867 gs8867 c8845 c8867 w8845.S0 limF e8845 e8867 = true := stageT_of k8867 (tabs_at pairTabs 14 (by decide))

theorem s8901 : stageT D nm8901 gs8901 c8867 c8901 w8867.S0 limF e8867 e8901 = true := stageT_of k8901 (tabs_at pairTabs 15 (by decide))

theorem s8956 : stageT D nm8956 gs8956 c8901 c8956 w8901.S0 limF e8901 e8956 = true := stageT_of k8956 (tabs_at pairTabs 16 (by decide))

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Pair
