module

public import ProverX64V3Clmul.Whir.FillStrips.Tables

/-!
# The sparse transform's first pass: the kernel's runs, the strips
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.FnWalk

public section

theorem kF1 : ∀ b : Bool, Chk (cF1 (pd b)) (dF) (eF1 (pd b)) := by decide +kernel
theorem kF2 : ∀ b : Bool, Chk (cF2 (pd b)) (dF) (eF2 (pd b)) := by decide +kernel
theorem kF3 : ∀ b : Bool, Chk (cF3 (pd b)) ([]) (eF3 (pd b)) := by decide +kernel
theorem kV2 : ∀ b z : Bool, Chk (cV2 z (pd b)) ([]) (eV2 z (pd b)) := by decide +kernel
theorem kV4 : ∀ b : Bool, Chk (cV4 (pd b)) (dV4) (eV4 (pd b)) := by decide +kernel
theorem kG0 : ∀ b : Bool, Chk (cG0 (pd b)) ([]) (eG0 (pd b)) := by decide +kernel
theorem kG1 : ∀ b : Bool, Chk (cG1 (pd b)) ([]) (eG1 (pd b)) := by decide +kernel
theorem divRows : ∀ b z : Bool, code[(cV1 z (pd b)).i]? = some (divDir (if z then .W32 else .W64) .rcx) ∧ edge (L (pd b)) [] (cV1 z (pd b)) (cV2 z (pd b)) (afterDiv 60 61 (cV1 z (pd b)).S) = true ∧
    stFree (some 60) (cV1 z (pd b)).S = true ∧ stFree (some 61) (cV1 z (pd b)).S = true := by decide +kernel
theorem divStrip : ∀ b : Bool, code[(cV3 (pd b)).i]? = some (divDir .W32 .r13) ∧ edge (L (pd b)) [] (cV3 (pd b)) (cV4 (pd b)) (afterDiv 60 61 (cV3 (pd b)).S) = true ∧
    stFree (some 60) (cV3 (pd b)).S = true ∧ stFree (some 61) (cV3 (pd b)).S = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.FillStrips
