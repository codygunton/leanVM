module

public import ProverX64V3Clmul.Execute.ErrNew.Spec
public import ProverX64V3Clmul.Execute.SegWalk.ErrCallees
public import ProverX64V3Clmul.Execute.LibSpecsPart
public import ProverAsm.Runtime.X64.Fmt.Placed
import ProverAsm.Runtime.X64.Fmt.Spec
import ProverX64V3Clmul.Execute.FormatOf
import ProverAsm.Heavy

/-!
# `ExecError::new`'s contract from the placed code (x86-64)

`execErrorNew_of_code`: `ExecErrorNewAllocSpec`, from the placed code of `ExecError::new`, the placed functions of
`format_inner` and the contracts of the C library (`LibSpecs`).
-/

namespace ProverX64V3Clmul.Execute.ErrNew

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Execute.SegWalk

public section

/-- **`ExecError::new` meets its contract**, with 576 bytes of stack more than the C library's functions take. -/
theorem execErrorNew_of_code [Host] {rt : Runtime} {S0 S k : Nat}
    (he : Placed ProverX64V3Clmul.Execute.ExecErrorNew.code k) (hf : ProverAsm.Runtime.X64.Fmt.FmtPlaced)
    (hc : LibSpecs rt S0) (hS : S0 + 576 ≤ S) : ExecErrorNewAllocSpec rt S := by
  obtain ⟨S', rfl⟩ : ∃ S', S = S' + 144 := ⟨S - 144, by omega⟩
  have hc := hc.up (Nat.le_add_right S0 32)
  have hfmt : SiteFormatSpec rt S' := siteFormatSpec_of_inner
    (ProverAsm.Runtime.X64.Fmt.formatInner_spec (S := S0 + 32 + 400) hf hc.malloc hc.realloc hc.memcpy
      (Nat.le_refl _) (by omega)) (by omega)
  exact fun σ ↦ execErrorNew_spec (rt := rt.withBudget (S0 + 32)) he hc.seqOk (show S0 + 32 ≤ S' by omega) hfmt σ

end

#guard_axioms execErrorNew_of_code

end ProverX64V3Clmul.Execute.ErrNew
