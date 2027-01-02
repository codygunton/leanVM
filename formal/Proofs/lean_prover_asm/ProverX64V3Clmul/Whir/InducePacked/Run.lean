module

public import ProverX64V3Clmul.Whir.InducePacked.Packs

/-!
# `induce_basis`' packed weights: the trampoline meets its contract
-/

namespace ProverX64V3Clmul.Whir.InducePacked

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.Closure0Closure0Closure02
open ProverAsm.Model.Whir.Induce (scaledWeight)
open ProverAsm.Field.Lanes (tab0 tab1 tabV rp)

public section

/-- **`induce_basis`' packed weights: the trampoline meets the family's contract.** -/
theorem inducePacked_run [Host] : InducePackedRun := by
  intro k hp rt S T vt cell A weights high m lo Stp hS
  have he : Kraken.label! inducePackedLabel = Host.addrOf k := hp.label (j := 0) rfl
  rw [he]
  refine chunksRun_of (L := L) (A := cH) (X := cX) (G := Gj A weights high m lo) (Q := fun t g ↦ g 50 = BitVec.ofNat 64 t) (QX := fun _ ↦ True)
    (inducePacked_ok A weights high m lo) hS (fun d hd q hq ↦ inducePacked_mapped d hd q hq) fun c m0 h tr hl _ ↦ ?_
  have hN := nums h.inv
  have hC := conOk (c := c) (m0 := m0) (S := S) h.inv
  have hG0 := (hN.chunk (t := 0) (Nat.two_pow_pos _)).2.1
  have hfits := hN.fits
  have hcnt : (Gr weights * 2 ^ (m - lo) + Gr weights - 1) / Gr weights = 2 ^ (m - lo) := by
    rw [ceil_eq hG0, Nat.mul_div_cancel_left _ hG0, Nat.mul_mod_right]; rfl
  have hstop : c.stop ≤ 2 ^ (m - lo) := by rw [← hcnt]; exact h.le
  have hsl : c.stop < 2 ^ 64 := by
    have : 2 ^ (m - lo) ≤ Gr weights * 2 ^ (m - lo) := Nat.le_mul_of_pos_left _ hG0
    omega
  refine ⟨enterAt hp hl h hC _ (ChunkJob.lo_le _), fun t g st hst ht hA ↦ ?_, fun g dT a b st hA ↦ ?_⟩
  · have ht' : t < 2 ^ (m - lo) := Nat.lt_of_lt_of_le (show t < c.stop from ht) hstop
    obtain ⟨-, l1, l2, -⟩ := lo_facts (J := inducePackedJob A weights high m lo) (t := t) hG0 (show t < (Gr weights * 2 ^ (m - lo) + Gr weights - 1) / Gr weights by rw [hcnt]; exact ht')
    have hch := (hN.chunk ht').1
    have l2 : (inducePackedJob A weights high m lo).lo (t + 1) = Gr weights * t + Gr weights := by
      rw [l2]; show Gr weights * t + min (Gr weights * 2 ^ (m - lo) - Gr weights * t) (Gr weights) = _; omega
    have l1 : (inducePackedJob A weights high m lo).lo t = Gr weights * t := l1
    have hA' := hA
    rw [l1] at hA' ⊢
    rw [l2]
    exact turn hp hl h hN hC ht' hst ht hsl hA'
  · refine walkAt hp hl h hC sX hA (by simp) (by simp) wX (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
    · unfold okX at hk; split at hk
      · rename_i a hs; exact .inr ⟨a, hs⟩
      · cases hk
    unfold okX at hk
    split at hk
    · rename_i a hs
      rw [hs] at hpc
      exact .done _ (leave hA hm hpc hk)
    · cases hk

#guard_axioms inducePacked_run

end

end ProverX64V3Clmul.Whir.InducePacked
