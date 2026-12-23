module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the scan's heads before the first stacked placement (`cA k`)

The family's members 27 to 53; its check from its members (`all_lt_succ`) is `S2BWalksA`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fA` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wA_27_ok : walkOkBG (cA 27) (tgtA 27) (fA 27) = true := by
  decide +kernel
theorem wA_28_ok : walkOkBG (cA 28) (tgtA 28) (fA 28) = true := by
  decide +kernel
theorem wA_29_ok : walkOkBG (cA 29) (tgtA 29) (fA 29) = true := by
  decide +kernel
theorem wA_30_ok : walkOkBG (cA 30) (tgtA 30) (fA 30) = true := by
  decide +kernel
theorem wA_31_ok : walkOkBG (cA 31) (tgtA 31) (fA 31) = true := by
  decide +kernel
theorem wA_32_ok : walkOkBG (cA 32) (tgtA 32) (fA 32) = true := by
  decide +kernel
theorem wA_33_ok : walkOkBG (cA 33) (tgtA 33) (fA 33) = true := by
  decide +kernel
theorem wA_34_ok : walkOkBG (cA 34) (tgtA 34) (fA 34) = true := by
  decide +kernel
theorem wA_35_ok : walkOkBG (cA 35) (tgtA 35) (fA 35) = true := by
  decide +kernel
theorem wA_36_ok : walkOkBG (cA 36) (tgtA 36) (fA 36) = true := by
  decide +kernel
theorem wA_37_ok : walkOkBG (cA 37) (tgtA 37) (fA 37) = true := by
  decide +kernel
theorem wA_38_ok : walkOkBG (cA 38) (tgtA 38) (fA 38) = true := by
  decide +kernel
theorem wA_39_ok : walkOkBG (cA 39) (tgtA 39) (fA 39) = true := by
  decide +kernel
theorem wA_40_ok : walkOkBG (cA 40) (tgtA 40) (fA 40) = true := by
  decide +kernel
theorem wA_41_ok : walkOkBG (cA 41) (tgtA 41) (fA 41) = true := by
  decide +kernel
theorem wA_42_ok : walkOkBG (cA 42) (tgtA 42) (fA 42) = true := by
  decide +kernel
theorem wA_43_ok : walkOkBG (cA 43) (tgtA 43) (fA 43) = true := by
  decide +kernel
theorem wA_44_ok : walkOkBG (cA 44) (tgtA 44) (fA 44) = true := by
  decide +kernel
theorem wA_45_ok : walkOkBG (cA 45) (tgtA 45) (fA 45) = true := by
  decide +kernel
theorem wA_46_ok : walkOkBG (cA 46) (tgtA 46) (fA 46) = true := by
  decide +kernel
theorem wA_47_ok : walkOkBG (cA 47) (tgtA 47) (fA 47) = true := by
  decide +kernel
theorem wA_48_ok : walkOkBG (cA 48) (tgtA 48) (fA 48) = true := by
  decide +kernel
theorem wA_49_ok : walkOkBG (cA 49) (tgtA 49) (fA 49) = true := by
  decide +kernel
theorem wA_50_ok : walkOkBG (cA 50) (tgtA 50) (fA 50) = true := by
  decide +kernel
theorem wA_51_ok : walkOkBG (cA 51) (tgtA 51) (fA 51) = true := by
  decide +kernel
theorem wA_52_ok : walkOkBG (cA 52) (tgtA 52) (fA 52) = true := by
  decide +kernel
theorem wA_53_ok : walkOkBG (cA 53) (tgtA 53) (fA 53) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
