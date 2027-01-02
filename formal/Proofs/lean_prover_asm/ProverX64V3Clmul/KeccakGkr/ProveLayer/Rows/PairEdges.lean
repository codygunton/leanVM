module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.PairWalks
import all ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.PairWalks

/-!
# The position rounds of `prove_layer`: the edges of a pair of table entries (x86-64)
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Pair

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.KeccakGkr.RowsSums

set_option Elab.async false

public section

theorem k8459 : stepE c8408P c8459 w8408.S0 limF = true := by decide +kernel

theorem k8486 : stepE c8459 c8486 w8459.S0 limF = true := by decide +kernel

theorem k8512 : stepE c8486 c8512 w8486.S0 limF = true := by decide +kernel

theorem k8536 : stepE c8512 c8536 w8512.S0 limF = true := by decide +kernel

theorem k8559 : stepE c8536 c8559 w8536.S0 limF = true := by decide +kernel

theorem k8582 : stepE c8559 c8582 w8559.S0 limF = true := by decide +kernel

theorem k8598 : stepE c8582 c8598 w8582.S0 limF = true := by decide +kernel

theorem k8621 : stepE c8598 c8621 w8598.S0 limF = true := by decide +kernel

theorem k8659 : stepE c8621 c8659 w8621.S0 limF = true := by decide +kernel

theorem k8699 : stepE c8659 c8699 w8659.S0 limF = true := by decide +kernel

theorem k8746 : stepE c8699 c8746 w8699.S0 limF = true := by decide +kernel

theorem k8773 : stepE c8746 c8773 w8746.S0 limF = true := by decide +kernel

theorem k8804 : stepE c8773 c8804 w8773.S0 limF = true := by decide +kernel

theorem k8845 : stepE c8804 c8845 w8804.S0 limF = true := by decide +kernel

theorem k8867 : stepE c8845 c8867 w8845.S0 limF = true := by decide +kernel

theorem k8901 : stepE c8867 c8901 w8867.S0 limF = true := by decide +kernel

theorem k8956 : stepE c8901 c8956 w8901.S0 limF = true := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Pair
