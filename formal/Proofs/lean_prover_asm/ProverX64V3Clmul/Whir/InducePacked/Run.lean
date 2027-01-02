module

public import ProverX64V3Clmul.Whir.InducePacked.Packs
public import ProverX64V3Clmul.Whir.FnDisp.Alone

/-!
# `induce_basis`' packed weights: the trampoline meets its contract
-/

namespace ProverX64V3Clmul.Whir.InducePacked

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.Closure0Closure0Closure02
open ProverAsm.Model.Whir.Induce (scaledWeight)
open ProverAsm.Field.Lanes (tab0 tab1 tabV rp)

public section

/-- **The claim's loop.** -/
theorem loop [Host] {k : Nat} (hp : Placed code k) {A : InducePackedAt} {weights : List E} {high : Array K} {m lo : Nat} {c : Claim} {m0 : MachineData} {S : Nat} (h : Ok L.F (Cx A weights high m lo c m0 S))
    {tr : MachineState → (MachineState → Prop) → Prop} (hl : ∀ s P, step1Acc (Cx A weights high m lo c m0 S).Rd (Cx A weights high m lo c m0 S).Wr Host.exe s P → tr s P) :
    Loop (Cx A weights high m lo c m0 S) L k tr (Gj A weights high m lo) cH cX (fun t g ↦ g 50 = BitVec.ofNat 64 t) fun _ ↦ True := by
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

/-- **`induce_basis`' packed weights: the trampoline meets the family's contract.** -/
theorem inducePacked_run [Host] : InducePackedRun := by
  intro k hp rt S T vt cell A weights high m lo Stp hS
  have he : Kraken.label! inducePackedLabel = Host.addrOf k := hp.label (j := 0) rfl
  rw [he]
  exact chunksRun_of (L := L) (inducePacked_ok A weights high m lo) hS (fun d hd q hq ↦ inducePacked_mapped d hd q hq) fun c m0 h tr hl _ ↦ loop hp h hl

/-- **The trampoline called alone** makes all packed weights. -/
theorem inducePacked_alone [Host] {k : Nat} (hp : Placed code k) {A : InducePackedAt} {weights : List E} {high : Array K} {m lo : Nat} {S : Nat} (hS : L.F ≤ S) (hn : 0 < (inducePackedJob A weights high m lo).n) (hw : 0 < (inducePackedJob A weights high m lo).w) :
    (inducePackedJob A weights high m lo).Alone S (Kraken.label! inducePackedLabel) := by
  have he : Kraken.label! inducePackedLabel = Host.addrOf k := hp.label (j := 0) rfl
  rw [he]
  exact FnDisp.alone_of (L := L) (inducePacked_ok A weights high m lo) hS (fun d hd q hq ↦ inducePacked_mapped d hd q hq) hn hw fun c m0 h tr hl ↦ loop hp h hl

#guard_axioms inducePacked_alone
#guard_axioms inducePacked_run

end

end ProverX64V3Clmul.Whir.InducePacked
