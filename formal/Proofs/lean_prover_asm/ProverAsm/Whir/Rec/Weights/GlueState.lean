module

public import ProverAsm.Whir.Rec.Weights.States
public import ProverAsm.Whir.Rec.Weights.FoldState
public import ProverAsm.Whir.Rec.Weights.GlueOpen
public import ProverAsm.Whir.Rec.Weights.GlueChunks
public import ProverAsm.Whir.Rec.Weights.GlueJob
public import ProverAsm.Whir.Rec.Weights.GlueModel
import ProverAsm.Whir.Open.Free
import ProverAsm.Heavy

/-!
# The glue: the state at its end

- `glued_of`: the clauses of `AtGlued` from those of `AtInduced` and what the stretch kept and wrote.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Rounds
open ProverAsm.Model.Whir.Recursive
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the code writes from 6264 to 6511. -/
def wroteG : List (Nat × Nat) := wroteO ++ wroteC ++ wroteJ

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' σ2 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs}
  {m0 m m' : MachineData} {l2 : Nat → BitVec 64 × Nat} {own mid : List (BitVec 64 × Nat)} {i c0 : Nat} {level next : Whir.Level} {before s : LevelState} {z : List E} {qs : List Nat} {lam : E} {pw ptr : BitVec 64}

/-- **The state when the weights are glued**, for any glued weight `W`. `ptr`: the weight's buffer; `mid`: the blocks that the stretch did not write; `pw`: the buffer of the powers that it made. -/
theorem glued_of (h : AtInduced rt S σ T pool wp tb cell sc a m0 σ' own i level next before s z qs lam m) (hN : 0 < s.mu - next.fold + next.logInvRate)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ2 l2 ((pw, 72) :: own) m') (hpw : (pw, 72) ∉ own) (hptr : WordAt m.dmem (fr m0 464) 8 ptr.toNat)
    (hmid : ∀ b, b ∈ mid ↔ b ∈ own ∧ b.1 ≠ ptr) (hf : FrSame m0 recFrame frN wroteG m.dmem m'.dmem) (hs : OwnSame mid m.dmem m'.dmem) (hps : OwnSame [(a.ps, proverStateBytes)] m.dmem m'.dmem)
    (G : GlueLay m0 (BitVec.ofNat 64 (wordOf m.dmem (fr m0 2112) 8)) (reg m .r12) pw (wordOf m.dmem (fr m0 2104) 8) (2 ^ s.mu) lam m')
    {W : Array E} (hsz : W.size = s.w.size) (hW : EsAt m'.dmem ptr W.toList) (hh : Held own ptr (24 * s.w.size)) :
    AtGlued rt S σ T pool wp tb cell sc a m0 σ2 ((pw, 72) :: own) i next { s with w := W } m' := by
  have hsub : ∀ b ∈ mid, b ∈ (pw, 72) :: own := fun b hb ↦ List.mem_cons_of_mem _ ((hmid b).mp hb).1
  obtain ⟨lines1, hk1⟩ := h.base.kept
  have hrsp : rspOf m' = rspOf m := hk.rsp.trans hk1.rsp.symm
  obtain ⟨sp, pb, h1, h2, h3, h4, h5⟩ := h.base.transcript
  have h2p := Nat.two_pow_pos s.mu
  obtain ⟨c, hc0, hc⟩ := h.base.capW
  have e184 : frBuf m0 184 464 m = [ptr] := by
    unfold frBuf bufAt
    rw [hc.2, ite_eq_right hc0, hptr.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have tag : i ≠ 0 → wordOf m.dmem (fr m0 1680) 8 < 2 := fun hi ↦ (h.later hi).elim fun _ h ↦ h.1.1
  -- The buffers, before and after.
  have e0 : levelBufs m0 m' = levelBufs m0 m := levelBufs_same hf (by decide) (by decide)
  have e1 : laterBufs m0 2688 m' = laterBufs m0 2688 m := laterBufs_same hf (by decide) (by decide)
  have fb : ∀ c p : Nat, (clear wroteG c && clear wroteG p) = true → c + 8 ≤ frN → p + 8 ≤ frN → frBuf m0 c p m' = frBuf m0 c p m := fun c p h1 h2 h3 ↦ by
    rw [Bool.and_eq_true] at h1
    exact frBuf_same hf h1.1 h1.2 h2 h3
  have b1 : frBuf m0 136 144 m' = [pw] := by
    obtain ⟨c1, hc1, hw1⟩ := G.w136
    unfold frBuf bufAt
    rw [hw1.2, ite_eq_right hc1, G.w144.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have b2 : frBuf m0 3136 3144 m' = frBuf m0 2104 2112 m := by
    unfold frBuf bufAt
    rw [G.w3136.2, G.w3144.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have b3 : frBuf m0 3184 3192 m' = [reg m .r12] := by
    unfold frBuf bufAt
    rw [G.w3184.2, ite_eq_right (by omega), G.w3192.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hp : (levelBufs m0 m' ++ (usedBufs m0 i m' ++ laterBufs m0 2688 m')).Perm (pw :: (levelBufs m0 m ++ (weightBufs m0 i m ++ [reg m .r12]))) := by
    unfold usedBufs weightBufs freshBufs queryBufs foldedBufs
    rw [e0, e1, b1, b2, b3, fb 1752 1760 (by decide) (by decide) (by decide), fb 1776 1784 (by decide) (by decide) (by decide), fb 1728 1736 (by decide) (by decide) (by decide), fb 1800 1808 (by decide) (by decide) (by decide),
      fb 80 176 (by decide) (by decide) (by decide), fb 192 224 (by decide) (by decide) (by decide), fb 2152 2160 (by decide) (by decide) (by decide), fb 1856 1864 (by decide) (by decide) (by decide)]
    generalize laterBufs m0 2688 m = X
    have e : (if i = 0 then [] else laterBufs m0 1680 m) = if i = 0 then [] else frBuf m0 1728 1736 m ++ frBuf m0 1752 1760 m ++ frBuf m0 1776 1784 m ++ frBuf m0 1800 1808 m := by
      by_cases hi : i = 0
      · rw [ite_eq_left hi, ite_eq_left hi]
      · rw [ite_eq_right hi, ite_eq_right hi]
        unfold laterBufs
        rw [ite_eq_left (tag hi)]
    rw [e]
    refine List.perm_iff_count.mpr fun q ↦ ?_
    by_cases hi : i = 0
    · simp only [ite_eq_left hi, List.count_append, List.count_cons, List.count_nil]
      omega
    · simp only [ite_eq_right hi, List.count_append, List.count_cons, List.count_nil]
      omega
  have hv0 : ∀ q n', (q, n') ∈ own → q ≠ pw := fun q n' hq he ↦ hpw (own_inj hk.own hk.la (List.mem_cons_of_mem _ hq) List.mem_cons_self he ▸ hq)
  -- The weight's buffer is none of the others.
  have hnw : ∀ q ∈ frBuf m0 496 504 m ++ frBuf m0 688 696 m ++ (weightBufs m0 i m ++ [reg m .r12]) ++ pb.blocks.map (·.1), q ≠ ptr := by
    have h4' := h4
    unfold levelBufs at h4'
    rw [e184, List.append_assoc, List.append_assoc, List.append_assoc, List.singleton_append] at h4'
    intro q hq he
    refine (List.nodup_cons.mp h4').1 ?_
    rw [← he]
    simpa only [List.append_assoc] using hq
  have stay : ∀ {l : List (BitVec 64)}, (∀ q ∈ l, q ∈ frBuf m0 496 504 m ++ frBuf m0 688 696 m ++ (weightBufs m0 i m ++ [reg m .r12]) ++ pb.blocks.map (·.1)) → Stays own mid l := fun hl b hb hbl ↦ (hmid b).mpr ⟨hb, hnw _ (hl _ hbl)⟩
  obtain ⟨t1, t2, t3⟩ := h.base.tables
  obtain ⟨bf, hfr⟩ := h.queried.2.2.2.2
  refine ⟨⟨⟨_, hk⟩, fixed_keep hf h.base.fixed hrsp (by decide) (by decide), hf.frWord h.base.inTask (by decide) (by decide), ⟨sp, pb, h1, ?_, fun b hb ↦ List.mem_cons_of_mem _ (h3 b hb), ?_, fun q hq ↦ ?_⟩,
      ⟨vec_keep hf hs hsub t1 (by decide) (by decide) (stay fun q hq ↦ by simp [hq]), vec_keep hf hs hsub t2 (by decide) (by decide) (stay fun q hq ↦ by simp [hq]), ptr, hf.frWord hptr (by decide) (by decide), hW, ?_⟩,
      ⟨c, hc0, hf.frWord hc (by decide) (by decide)⟩, fun h0 ↦ hf.frWord (h.base.none h0) (by decide) (by decide)⟩,
    fun hi ↦ by rw [(hf.fr (o := 1680) (n := 8) (by decide) (by decide)).word]; exact tag hi, ⟨bf, commitment_keep hf hs hsub hfr hN (by decide) (by decide) (stay fun q hq ↦ by simp [weightBufs, freshBufs, hq])⟩,
    ⟨hf.frWord h.freshRows.1 (by decide) (by decide), hf.frWord h.freshRows.2 (by decide) (by decide)⟩,
    ⟨hf.frWord h.noMsg.1 (by decide) (by decide), hf.frWord h.noMsg.2.1 (by decide) (by decide), hf.frWord h.noMsg.2.2 (by decide) (by decide)⟩, ⟨hf.frWord h.left.1 (by decide) (by decide), hf.frWord h.left.2.2 (by decide) (by decide)⟩⟩
  · exact Eqs.proverState (Eqs.ofOwn hps (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)) hs (fun b hb ↦ (hmid b).mpr ⟨h3 b hb, hnw _ (List.mem_append_right _ (List.mem_map_of_mem hb))⟩) h2
  · refine (hp.append_right _).nodup_iff.mpr ?_
    rw [List.cons_append]
    refine List.nodup_cons.mpr ⟨fun hx ↦ ?_, h4⟩
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨n', hn'⟩ := h5 _ hx
      exact hv0 _ n' hn' rfl
    · obtain ⟨b, hb, he⟩ := List.mem_map.mp hx
      exact hv0 b.1 b.2 (h3 b hb) he
  · rcases List.mem_cons.mp (hp.mem_iff.mp hq) with rfl | hq
    · exact ⟨72, List.mem_cons_self⟩
    · obtain ⟨n', hn'⟩ := h5 _ hq
      exact ⟨n', List.mem_cons_of_mem _ hn'⟩
  · show Held _ ptr (24 * W.size)
    rw [hsz]
    exact hh.mono fun b hb _ _ ↦ List.mem_cons_of_mem _ hb

end

#guard_axioms glued_of

end

end ProverAsm.Whir.Rec.Weights
