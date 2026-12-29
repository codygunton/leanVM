import ProverX64V3Clmul.Execute.Wave0.Frozen
import ProverX64V3Clmul.Execute.Wave0.Execution

/-!
# The frozen P.06 `completedEvents` and P.07 `finishFrame` give the proposed ones (x86-64)

`Wave0.Frozen` is the frozen text (sha256 `bf20649f8ba4…`) with another namespace. So the proposal asks no new fact of the code: it only has more premises. This says nothing on whether the new premises can be met: `Wave0/RealSeed.lean` and `Wave0/OnePass.lean` have what the real call gives.
-/

namespace Wave0.Execution

open NativeRustcX64 ProverAsm.Runtime

variable [Host] {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {libcStack workerStack off : Nat} {tls cell : BitVec 64}

omit [Host] in
/-- The proposed room is larger. -/
theorem claimRoom_frozen {Sw Sd S : Nat} (h : ClaimRoom libcStack Sw Sd S) : Frozen.ClaimRoom libcStack Sw Sd S := by
  unfold ClaimRoom at h
  unfold Frozen.ClaimRoom
  omega

/-- **P.06: frozen gives proposed.** -/
theorem completedEvents_of_frozen (h : Frozen.completedEvents fns rt libcStack workerStack tls cell off) :
    completedEvents fns rt libcStack workerStack tls cell off := fun hRC hal hal8 _ hpin hdk ↦ by
  obtain ⟨h1, h2, h3⟩ := h hRC hal hal8 hpin hdk
  refine ⟨fun K S k hK hS hk σ plan prog x es stop bl tb b m r ks hw _ ↦ h1 K S k hK hS hk σ plan prog x es stop bl tb b m r ks hw,
    fun c s t v p n entry a1 a2 a3 a4 a5 a6 a7 a8 _ harm ↦ h2 c s t v p n entry a1 a2 a3 a4 a5 a6 a7 a8 (harm.imp_right
      fun ⟨es, bl, own, σ, tb, q1, q2, q3, q4, q5, q6, _⟩ ↦ ⟨es, bl, own, σ, tb, q1, q2, q3, q4, q5, q6⟩),
    fun c kw s t yp p n es bl own σ tb st ob s' gs a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 ↦ ?_⟩
  obtain ⟨w, k⟩ := h3 c kw s t yp p n es bl own σ tb st ob s' gs a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  exact ⟨fun P l A e1 e2 e3 hF _ hR hroom ↦ (w P l A e1 e2 e3 hF hR (claimRoom_frozen hroom)),
    fun I line Sd C held hR hit hW _ hroom ↦ k I line Sd C held hR hit hW (claimRoom_frozen hroom)⟩

/-- **P.07: frozen gives proposed.** -/
theorem finishFrame_of_frozen (h : Frozen.finishFrame fns libcStack workerStack tls cell off) : finishFrame fns libcStack workerStack tls cell off :=
  fun c s t yp p n es bl own σ tb st ob s' gs w z h1 h2 h3 h4 h5 h6 h7 h8 _ h9 h10 h11 ↦
    h c s t yp p n es bl own σ tb st ob s' gs w z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11

end Wave0.Execution

#guard_axioms Wave0.Execution.completedEvents_of_frozen
#guard_axioms Wave0.Execution.finishFrame_of_frozen
