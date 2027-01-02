module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.FoldWalks
import all ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.FoldWalks

/-!
# The position rounds of `prove_layer`: the edges of the fold of a pair of table entries (x86-64)
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.KeccakGkr.RowsSums

set_option Elab.async false

public section

theorem k9108 : stepE c9096P c9108 w9096.S0 limF = true := by decide +kernel

theorem k9122 : stepE c9108 c9122 w9108.S0 limF = true := by decide +kernel

theorem k9155 : stepE c9122 c9155 w9122.S0 limF = true := by decide +kernel

theorem k9169 : stepE c9155 c9169 w9155.S0 limF = true := by decide +kernel

theorem k9195 : stepE c9169 c9195 w9169.S0 limF = true := by decide +kernel

theorem k9219 : stepE c9195 c9219 w9195.S0 limF = true := by decide +kernel

theorem k9243 : stepE c9219 c9243 w9219.S0 limF = true := by decide +kernel

theorem k9263 : stepE c9243 c9263 w9243.S0 limF = true := by decide +kernel

theorem k9299 : stepE c9263 c9299 w9263.S0 limF = true := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Fold
