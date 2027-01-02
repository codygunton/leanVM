module

public import ProverAsm.Bus.X64.Balance.Decompose.OForms
public import ProverAsm.Bus.X64.Balance.Decompose.OFacts
import ProverAsm.Bus.X64.Balance.LayoutsPre
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.StepA

/-!
# `decompose_prove`'s owned blocks: the facts across a change of the owner's form

`form_open`: in an owned block the owner's form is in the forms' block with its two buffers (`FormIn`), and a step that changes only these blocks (`Moves`) and leaves there the form `F f` takes the side's facts
with the forms `fs` to those with `fs.modify t F`. The block's constant (a leaf) and a coordinate (`accumulate_form`) are such steps.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverAsm.Bus.X64.Balance.CutState (vb)

@[expose] public section

/-- The blocks of the form `t` of the side whose forms are at `p`: the forms' block, the coefficients' and the products' buffers. -/
def formX (p : BitVec 64) (c pr : BitVec 64 × Nat) : List (BitVec 64 × Nat) := (p, 432) :: (vb 24 c ++ vb 40 pr)

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {o : Origin} {m0 : MachineData}

/-- **The owner's form, and a step that changes it.** -/
theorem form_open (h : BalanceInputs rt S σ0 a m0) {s b t : Nat} (hs : s < 3) (ht : t < 6) {acc : List E × E × List E → List ColumnClaim → Array BusForm × List (Nat × Nat)}
    {Q : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {d1 : MachineData} {σ : RtState}
    (hP : PSideGIn rt S σ0 m0 a o s (fun r => sidesRun a r s) claimsW (oW a s b) noObs Q σ g d1) (hin : InputsKept a m0 d1.dmem) (hag : ArgsG g m0) (hQ : ∀ r cs L, Q r cs L g d1 → BlkFacts m0 a s b acc r cs L g d1) :
    ∃ r cs L c pr f, Q r cs L g d1 ∧ DecStatic a (widen a σ0) m0 r.1 r.2.1 r.2.2 σ g d1 ∧ RtAt rt (widen a σ0) m0 σ d1 ∧ Blocks (widen a σ0) m0 σ d1 (oW a s b g ++ claimsW g ++ L) ∧ WFree a r.1 r.2.2 g (oW a s b g ++ claimsW g ++ L) ∧ (∀ x ∈ formX (g (78 + s)) c pr, x ∈ L) ∧
      (formX (g (78 + s)) c pr).Pairwise (fun x y => Apart x.1 x.2 y.1 y.2) ∧
      (acc r cs).1[t]? = some f ∧ HdrAt d1.dmem (off (g (78 + s)) (72 * t)) c ∧ HdrAt d1.dmem (off (g (78 + s)) (72 * t + 24)) pr ∧ FormIn d1.dmem (vb 24 c ++ vb 40 pr) (off (g (78 + s)) (72 * t)) f ∧
      ∀ (σ' : RtState) (d2 : MachineData) (pr' : BitVec 64 × Nat) (F : BusForm → BusForm) (g' : Nat → BitVec 64) (acc' : List E × E × List E → List ColumnClaim → Array BusForm × List (Nat × Nat))
        (Q' : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop),
        Moves rt S m0 σ σ' (InBlk (formX (g (78 + s)) c pr)) d1 d2 → HoleKept d1 d2 → d2.df = false → (∀ x ∈ σ.live, x ∉ formX (g (78 + s)) c pr → x ∈ σ'.live) → (∀ x ∈ (g (78 + s), 432) :: vb 24 c, x ∈ σ'.live) →
        (∀ x ∈ σ'.live, x ∈ σ.live ∨ ∀ i < x.2, σ.own (x.1 + BitVec.ofNat 64 i) ∨ (d1.dmem.get? (x.1 + BitVec.ofNat 64 i)).isNone ∨ InBlk (formX (g (78 + s)) c pr) (x.1 + BitVec.ofNat 64 i)) →
        (∀ x ∈ vb 40 pr', (0 < x.2 ∧ x ∈ σ'.live ∧ ∀ i < x.2, σ.own (x.1 + BitVec.ofNat 64 i) ∨ (d1.dmem.get? (x.1 + BitVec.ofNat 64 i)).isNone ∨ InBlk (formX (g (78 + s)) c pr) (x.1 + BitVec.ofNat 64 i)) ∧
          ∀ y ∈ σ.live, y ∉ vb 40 pr → y ≠ x) →
        (∀ i < 432, ¬(72 * t ≤ i ∧ i < 72 * t + 72) → d2.dmem.get? (g (78 + s) + BitVec.ofNat 64 i) = d1.dmem.get? (g (78 + s) + BitVec.ofNat 64 i)) →
        HdrAt d2.dmem (off (g (78 + s)) (72 * t)) c → HdrAt d2.dmem (off (g (78 + s)) (72 * t + 24)) pr' → FormIn d2.dmem (vb 24 c ++ vb 40 pr') (off (g (78 + s)) (72 * t)) (F f) →
        (∀ j < 91, g' j = g j) → g' 100 = g 100 → acc' r cs = ((acc r cs).1.modify t F, (acc r cs).2) → (∀ L', BlkFacts m0 a s b acc' r cs L' g' d2 → Q' r cs L' g' d2) →
        PSideG rt S σ0 m0 a o s (fun r => sidesRun a r s) claimsW (oW a s b) noObs Q' g' d2 := by
  obtain ⟨hrt, hk0, w, beta, zeta, sp, bytes, hM, hS, hL, fs, cs, sp', bytes', L, hrun, hT, hWf, hB, hClm, hF, ⟨hO, hX'⟩, hq⟩ := hP
  have hbf := hQ _ _ _ hq
  have hBL := hB.right
  have hCL : ∀ x ∈ claimsW g ++ L, x ∈ oW a s b g ++ claimsW g ++ L := fun x hx => by rw [List.append_assoc]; exact List.mem_append_right _ hx
  obtain ⟨c, pr, R, hLp, hc, hpr, hgo⟩ := form_change (t := t) (fun x hx => hB.nw x (hCL x hx)) (fun x hx => (hBL.2 x hx).1) hs ht hX' hClm
  have hFm : FormsIn d1.dmem L (g (78 + s)) (acc (w, beta, zeta) cs).1 := hbf.2.2.2.2.2.2.2.1
  have hsz : t < (acc (w, beta, zeta) cs).1.size := by rw [hFm.2.1]; exact ht
  have hXL : ∀ x ∈ formX (g (78 + s)) c pr, x ∈ L := fun x hx => hLp.mem_iff.mpr (by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · rw [← List.append_assoc]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx))
  refine ⟨(w, beta, zeta), cs, L, c, pr, (acc (w, beta, zeta) cs).1[t], hq, hS, hrt, hB, hWf, hXL, ?_, Array.getElem?_eq_getElem hsz, hc, hpr, (hFm.2.2 t hsz).fix hc (by rw [off_off']; exact hpr), ?_⟩
  · have hp := (hLp.pairwise_iff fun h => Or.symm h).mp hBL.1
    rw [← List.append_assoc (vb 24 c), ← List.cons_append] at hp
    exact (List.pairwise_append.mp hp).1
  intro σ' d2 pr' F g' acc' Q' hmv hh hdf hkl hlc hln hnew hbuf hc' hpr' hform hg h100 hacc hQ'
  -- the blocks, the form's first
  have hBX : Blocks (widen a σ0) m0 σ d1 (formX (g (78 + s)) c pr ++ (oW a s b g ++ claimsW g ++ R)) := hB.perm (by
    refine (List.Perm.append_left _ hLp).trans ?_
    rw [← List.append_assoc (vb 24 c), ← List.cons_append]
    refine (List.Perm.of_eq (List.append_assoc _ _ _).symm).trans ?_
    exact (List.perm_append_comm.append_right R).trans (List.Perm.of_eq (List.append_assoc _ _ _)))
  have hsame : ∀ q, InBlk (oW a s b g ++ claimsW g ++ R) q → d2.dmem.get? q = d1.dmem.get? q := fun q hq => hmv.blk h hBX q hq.right (hBX.not_left hq)
  have hoW : oW a s b g' = oW a s b g := oW_ghosts (hg 82 (by decide)) (hg 84 (by decide)) h100
  have hcW : claimsW g' = claimsW g := claimsW_ghosts (hg 34 (by decide)) (hg 35 (by decide))
  obtain ⟨hE', hC', hF', hO', hS'⟩ := hgo d2.dmem g' pr' _ (fun q hq => hsame q (InBlk.mono (fun x hx => by rw [List.append_assoc]; exact List.mem_append_right _ hx) hq)) hbuf hc' hpr' (fun j hj _ => hg j (by omega)) (List.Perm.refl _)
  have hnd1 : (formX (g (78 + s)) c pr ++ (oW a s b g ++ claimsW g ++ R)).Nodup := nodup_of_apart hBX.1 fun x hx => (hBX.2 x hx).1
  have hnX : ∀ x ∈ oW a s b g ++ claimsW g ++ R, x ∉ formX (g (78 + s)) c pr := fun x hx hx' => (List.nodup_append.mp hnd1).2.2 x hx' x hx rfl
  refine PSideG.move h (L := L) (X := formX (g (78 + s)) c pr) hrt hk0 hM hS hL hrun hT hWf hB hin hag hdf hmv hh (fun x hx => List.mem_append_right _ (hXL x hx)) hkl hln ?_ ?_ (fun j hj _ _ _ => hg j (by omega)) hC'
    (fun l hl => hF' l (by omega) (by omega) _ (hF l hl)) (fun l hl hl3 => hO' l hl3 (by omega) (hO l hl hl3)) hE' (hQ' _ ?_)
  · -- no block twice
    rw [hoW, hcW]
    have hp : (vb 40 pr' ++ ((g (78 + s), 432) :: (vb 24 c ++ (oW a s b g ++ claimsW g ++ R)))).Perm (oW a s b g ++ claimsW g ++ ((g (78 + s), 432) :: (vb 24 c ++ (vb 40 pr' ++ R)))) :=
      List.perm_iff_count.mpr fun _ => by simp only [List.count_append, List.count_cons]; omega
    have hp2 : (formX (g (78 + s)) c pr ++ (oW a s b g ++ claimsW g ++ R)).Perm (vb 40 pr ++ ((g (78 + s), 432) :: (vb 24 c ++ (oW a s b g ++ claimsW g ++ R)))) :=
      List.perm_iff_count.mpr fun _ => by simp only [formX, List.count_append, List.count_cons]; omega
    obtain ⟨-, hn2, hdj⟩ := List.nodup_append.mp (hp2.nodup_iff.mp hnd1)
    refine hp.nodup_iff.mp (List.nodup_append.mpr ⟨by unfold vb; split <;> simp, hn2, fun x hx y hy he => ?_⟩)
    exact (hnew x hx).2 y (hBX.2 y (hp2.mem_iff.mpr (List.mem_append_right _ hy))).2.2 (fun hy' => hdj y hy' y hy rfl) he.symm
  · -- each block an old one, or live after the step
    intro x hx
    rw [hoW, hcW] at hx
    have hold : x ∈ oW a s b g ++ claimsW g ++ R → (x ∈ oW a s b g ++ claimsW g ++ L ∧ x ∉ formX (g (78 + s)) c pr) := fun hx => ⟨by
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (hLp.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hx)))), hnX x hx⟩
    have hcx : x ∈ (g (78 + s), 432) :: vb 24 c → (0 < x.2 ∧ x ∈ σ'.live ∧ ∀ i < x.2, σ.own (x.1 + BitVec.ofNat 64 i) ∨ (d1.dmem.get? (x.1 + BitVec.ofNat 64 i)).isNone ∨ InBlk (formX (g (78 + s)) c pr) (x.1 + BitVec.ofNat 64 i)) := fun hx => by
      have hxX : x ∈ formX (g (78 + s)) c pr := (List.mem_cons.mp hx).elim (fun h => h ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
      have hb := hBX.2 x (List.mem_append_left _ hxX)
      exact ⟨hb.1, hlc x hx, fun i hi => .inr (.inr (inBlk_of hxX hb.2.1.2.1 hi))⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl (hold (List.mem_append_left _ hx))
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr (hcx List.mem_cons_self)
    rcases List.mem_append.mp hx with hx | hx
    · exact .inr (hcx (List.mem_cons_of_mem _ hx))
    rcases List.mem_append.mp hx with hx | hx
    · exact .inr (hnew x hx).1
    · exact .inl (hold (List.mem_append_right _ hx))
  · -- the block's facts
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, hFs, hJ, q10⟩ := hbf
    have hJ' := hJ.keep (L := oW a s b g ++ claimsW g ++ R) (fun x hx => hBX.nw x (List.mem_append_right _ hx)) hsame fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
    have hS'' := hS' _ F hFs fun _ => hform
    refine ⟨q1, by rw [hg 81 (by decide)]; exact q2, by rw [hg 85 (by decide), hg (57 + 7 * s) (by omega)]; exact q3, q4, by rw [hg 89 (by decide)]; exact q5, q6, by rw [hg 88 (by decide)]; exact q7, by rw [hacc]; exact hS'', ?_,
      by rw [hg 88 (by decide)]; exact q10⟩
    rw [hacc]
    simp only [JobsAt, hg 82 (by decide), hg 83 (by decide), hg 84 (by decide)]
    exact hJ'

end

end

end ProverAsm.Bus.X64.Balance.Decompose
