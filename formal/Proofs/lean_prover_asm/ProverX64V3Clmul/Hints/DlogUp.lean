module

public import ProverX64V3Clmul.Hints.Contract
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# `bounded_dlog`'s contract with more stack

`Once::call`'s contract holds at the depth that it names only: its budget is the stack of the closure that it runs. `DlogSpec.up`: `bounded_dlog`, whose
closure is the table's own, meets its contract with any larger stack. So one instance of `OnceCallSpec` is sufficient for all its callers.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

public section

/-- Bytes apart from a call's stack are apart from a smaller stack. -/
theorem apart_stack {m : MachineData} {S S' : Nat} (hs : StackOk m S') (hle : S ≤ S') {a : BitVec 64} {n : Nat}
    (h : Apart a n (rspOf m - BitVec.ofNat 64 S') (S' + 8)) : Apart a n (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
  have h1 := hs.1
  have e : ∀ T ≤ S', (rspOf m - BitVec.ofNat 64 T).toNat = (rspOf m).toNat - T := fun T hT ↦ by
    have := (rspOf m).isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  unfold Apart at h ⊢
  rw [e _ (Nat.le_refl _)] at h
  rw [e _ hle]
  omega

/-- **`bounded_dlog`'s contract with more stack.** -/
theorem DlogSpec.up [Host] {rt : Runtime} {S S' : Nat} (h : DlogSpec rt S) (hS : S ≤ S') : DlogSpec rt S' := by
  rintro σ tb m ⟨hrt, hdf, h16, ⟨hl, ⟨hf, ⟨he1, he2⟩, he3⟩, hF⟩, ⟨hb, hmp, ⟨hnw, hpw⟩, hno, hg⟩, hoff, htab, hto, hvt, hvo, hct, htb⟩
  have hle : S + dlogFrame ≤ S' + dlogFrame := Nat.add_le_add_right hS _
  have hs := hrt.1
  have A : ∀ {a : BitVec 64} {n : Nat}, ConstArea σ m (S' + dlogFrame) a n → ConstArea σ m (S + dlogFrame) a n :=
    fun h ↦ ⟨h.1, apart_stack hs hle h.2.1, h.2.2⟩
  have hs' := StackOk.down hs hle
  refine (h σ tb m ⟨RtPre.down hle hrt, hdf, h16, ⟨fun l hx ↦ ⟨(hl l hx).1, (hl l hx).2.1, A (hl l hx).2.2⟩, ⟨hf, ⟨he1, A he2⟩, he3⟩, A hF⟩,
    ⟨hb, hmp, ⟨fun r hr ↦ ?_, ?_⟩, hno, hg⟩, hoff, htab, apart_stack hs hle hto, hvt, A hvo, hct, fun t ht b hx ↦ apart_stack hs hle (htb t ht b hx)⟩).mono
    fun st h ↦ h.imp_left ?_
  · rcases List.mem_cons.1 hr with rfl | hr
    · have h1 := hs'.1
      have h2 := hs'.2.1
      have := (rspOf m).isLt
      show (rspOf m - BitVec.ofNat 64 (S + dlogFrame)).toNat + (S + dlogFrame + 8) ≤ 2 ^ 64
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    · exact hnw r (List.mem_cons_of_mem _ hr)
  · have hp := List.pairwise_pair.1 hpw
    have h1 : Apart (reg m .rdi) 32 (rspOf m - BitVec.ofNat 64 (S' + dlogFrame)) (S' + dlogFrame + 8) := Or.symm hp
    have h2 := apart_stack hs hle h1
    exact List.pairwise_pair.2 (Or.symm h2)
  · rintro ⟨h1, h2, h3, σ', t, p1, p2, p3, p4, p5, p6⟩
    exact ⟨h1, h2, h3, σ', t, RtPost.up hs hle p1, p2, p3, p4, fun b hx ↦ Handed.up hrt (fun _ h ↦ h.elim) (p5 b hx), p6⟩

end

#guard_axioms DlogSpec.up

end ProverX64V3Clmul.Hints
