module

public import ProverX64V3Clmul.Mle.C1.SquareSitesStatement
public import ProverX64V3Clmul.Mle.MleEval.Exec

/-!
# C1.08: the square, Frobenius and packed-scaling sites

`c108SquareFrobSites`: each program is found once in its body (offsets `1330`, `6127`, `6130`, `2024`, `3224` in `ExecuteMem`, `ExecuteMem`, `ProverProveLayer`, `SegmentsSegment`, `ProverProveLayer`) by the kernel, and placed with the body. `c108PackedScalingSite`: a slice.
-/

namespace Deployment.C1

open NativeRustcX64

public section

/-- `IsInfixAt` is a prefix of a drop, which the kernel decides. -/
theorem isInfixAt_of_prefix {p c : List Directive} {i : Nat} (h : p.IsPrefix (c.drop i)) :
    p.IsInfixAt c i := h

/-- A program found in a placed body is found in the host program. -/
theorem site_of_prefix [Host] {p c : List Directive} {i k : Nat} (h : p.IsPrefix (c.drop i))
    (hp : Placed c k) (hne : p ≠ []) : p.IsInfixAt Host.prog (k + i) :=
  (isInfixAt_of_prefix h).trans hp.1 hne

theorem c108SquareFrobSites [Host] : C108SquareFrobSites := by
  refine ⟨1330, 6127, 6130, 2024, 3224, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact isInfixAt_of_prefix (by decide +kernel)
  · exact isInfixAt_of_prefix (by decide +kernel)
  · exact isInfixAt_of_prefix (by decide +kernel)
  · exact isInfixAt_of_prefix (by decide +kernel)
  · exact isInfixAt_of_prefix (by decide +kernel)
  · exact isInfixAt_of_prefix (by decide +kernel)
  · intro ke kq kg he hq hg
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact site_of_prefix (by decide +kernel) he (List.ne_nil_of_length_pos (by decide))
    · exact site_of_prefix (by decide +kernel) he (List.ne_nil_of_length_pos (by decide))
    · exact site_of_prefix (by decide +kernel) hq (List.ne_nil_of_length_pos (by decide))
    · exact site_of_prefix (by decide +kernel) hg (List.ne_nil_of_length_pos (by decide))
    · exact hq.1.slice' 3224 64 (by decide +kernel)

theorem c108PackedScalingSite [Host] (k : Nat) : C108PackedScalingSite k := by
  intro hp
  exact hp.1.slice' 92 37 (by have := ProverX64V3Clmul.Mle.MleEval.code_len; omega)

end

end Deployment.C1
