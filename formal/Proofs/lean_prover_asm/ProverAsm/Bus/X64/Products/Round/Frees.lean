module

public import ProverAsm.Bus.X64.Products.Round.Step
import ProverAsm.Bus.X64.Products.Round.FreesWalks
import all ProverAsm.Bus.X64.Products.Round.FreesWalks
public import ProverAsm.Bus.X64.Products.Kit.Heap
import ProverAsm.Bus.X64.Products.Kit.Walk
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Heavy

/-!
# The end of a round of `prove_products_with`: the weights are freed

`frees`: from the directive 8474 with `Folded` to the head of the next round (5159) with `RoundHead`. The stretch allocates nothing and has no other end.
-/

namespace ProverAsm.Bus.X64.Products.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {rw' : List (BitVec 64 × Nat)}
  {lines : Nat → BitVec 64 × Nat} {k : Nat} {s0 st : MachineState} {Q : MachineState → Prop} {j r n : Nat} {x y : RoundState} {c : E} {sp : Sponge} {bytes : List UInt8} {B : Bufs} {P R : Buf}
  {L : Fin 3 → TreeBufs} {ls : Fin 3 → Layer}

omit [Host] in
theorem free_sym : "free" ∈ runtimeSyms := by decide +kernel

omit [Host] in
/-- Whether two words are equal, as the code tests it. -/
theorem cmp_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) {t : Bool} (h : CmpOp.eq.apply .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = t) : t = decide (a = b) := by
  rw [← h]
  show (BitVec.setWidth 64 _ == BitVec.setWidth 64 _) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- **The free of one buffer of the weights**, if its capacity is not zero. -/
theorem free_weight (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hr : ∀ b ∈ (reg m0 .rdx, TranscriptTier.psSize) :: psRest g, b ∈ rw')
    (hl : ∀ b ∈ psRest g, b ∈ σ.live) (hp : Placed productsCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) {i o ret z N : Nat} {X : Buf} {l2 : List (BitVec 64 × Nat)}
    (h : InRound rt S σ T pool wp tb cell sc g m0 j r n x y c sp bytes (X.block z ++ l2) σ' lines B P R L ls st.data) (hX : X.At st.data.dmem (gf m0 o) N) {S0 S1 : SState}
    (hw : run productsCode jt cuts (freeCut i o ret).i (freeCut i o ret).S =
      some [⟨[(.cmp .eq .W64 (.var 20) (.lit 0), true)], S0, .at ret⟩, ⟨[(.cmp .eq .W64 (.var 20) (.lit 0), false)], S1, .call "free" ret⟩])
    (h0 : S0.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ S0.reg .rbp = some (.var 19) ∧ writesWithin S0 [] = true)
    (h1 : S1.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ S1.reg .rbp = some (.var 19) ∧ S1.reg .rdi = some (.var 21) ∧ writesWithin S1 [(0, 0, 8)] = true) (hpc : st.pc = Host.addrOf (k + i)) (hs : Reaches s0 st)
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + ret) → InRound rt S σ T pool wp tb cell sc g m0 j r n x y c sp bytes l2 σ'' lines B P R L ls st'.data → FrSame m0 [(0, 0)] st.data.dmem st'.data.dmem →
      Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hk := (kept_body H).mp h.walking.kept
  have hcap : X.cap < 2 ^ 64 := by have := hX.small; omega
  have w1 := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hX.cap
  have w2 : WordAt st.data.dmem (gf m0 (o + 8)) 8 X.ptr.toNat := by rw [gf_add]; exact ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hX.ptr
  have hrs : (freeCut i o ret).regions (ghosts m0 [gotAddr "free", reg st.data .rbp, BitVec.ofNat 64 X.cap, X.ptr]) = frameReg m0 :: [(gotAddr "free", 8)] := rfl
  have hseen : ∀ r ∈ [(gotAddr "free", 8)], Seen S m0 st.data.dmem r := fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H hk free_sym
  have hpw : [(gotAddr "free", 8)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := List.pairwise_singleton _ _
  -- The blocks that stay.
  have core : ∀ b ∈ roundBlocks g B P R L, b ∈ B.blocks g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L t).blocks) ++ (X.block z ++ l2)) := fun b hb ↦
    (List.mem_append.mp hb).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)
  refine tmpl_walk H hk hp hw hrs hseen hpw hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_) (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') ⟨trivial, rfl, trivial⟩ hs
    ⟨fun st1 hl1 hs1 ↦ ?_, fun st1 hl1 hs1 ↦ ?_, trivial⟩
  · simp only [freeCut, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact h.walking.kept.rsp.trans (frame_ptr H hrs 0).symm
    · rfl
  · simp only [freeCut, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · rw [base_at (i := 0) hrs rfl, BitVec.add_zero]
      exact got_label hk free_sym
    · exact frame_in H hrs (ByteWord.ofNat w1)
    · exact frame_in H hrs (ByteWord.of w2 rfl)
  · rw [List.mem_singleton.mp hp']
    exact base_at (i := 0) hrs rfl
  · have e := cmp_eq hcap (by decide) (show CmpOp.eq.apply .W64 (BitVec.ofNat 64 X.cap) (BitVec.ofNat 64 0) = true from hl1.2.1.1)
    have hb : X.block z = [] := by rw [Buf.block, ite_eq_left (of_decide_eq_true e.symm)]
    obtain ⟨hk1, hf1, hq1⟩ := tmpl_leaf H hk hrs hseen hpw hl1 h0.1 (f' := depth m0) (by omega) h0.2.2 (fun _ hp' ↦ by cases hp')
    have hq : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hq1 q hq fun _ hp' ↦ by cases hp'
    rw [hb, List.nil_append] at hk1
    exact cont st1 σ' hl1.2.2 (h.step H hr hl ((kept_body H).mpr hk1) (tmpl_reg hl1 h0.2.1) hf1 (by decide +kernel) (fun b hb' q hq' ↦ hq q (hk.own_stk H (core b hb') hq'))
      fun q hq' ↦ hq q fun hx ↦ H.stk_blocks hx (inl_reg hq')) (hf1.mono rfl) hs1
  · have e := cmp_eq hcap (by decide) (show CmpOp.eq.apply .W64 (BitVec.ofNat 64 X.cap) (BitVec.ofNat 64 0) = false from hl1.2.1.1)
    have hb : X.block z = [(X.ptr, z * X.cap)] := by rw [Buf.block, ite_eq_right (of_decide_eq_false e.symm)]
    obtain ⟨hk1, hf1, hq1⟩ := tmpl_leaf H hk hrs hseen hpw hl1 h1.1 (f' := depth m0 + 8) (by omega) h1.2.2.2 (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact .inl ⟨rfl, by decide⟩)
    have hq : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hq1 q hq fun p hp' hne ↦ absurd (by rw [List.mem_singleton.mp hp']) hne
    have hperm : (B.blocks g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L t).blocks) ++ (X.block z ++ l2))).Perm
        ((X.ptr, z * X.cap) :: (B.blocks g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L t).blocks) ++ l2))) := by
      have := List.perm_middle (l₁ := B.blocks g ++ (P.block 24 ++ R.block 24 ++ (List.finRange 3).flatMap fun t ↦ (L t).blocks)) (a := (X.ptr, z * X.cap)) (l₂ := l2)
      rw [hb, List.singleton_append]
      simpa only [List.append_assoc] using this
    have hnd := List.nodup_cons.mp (hperm.nodup_iff.mp (own_nodup hk))
    refine free_step H hfree hSr hk1 (b := (X.ptr, z * X.cap)) (hperm.mem_iff.mpr List.mem_cons_self) hl1.2.2.1 (tmpl_reg hl1 h1.2.2.1) hs1 fun st2 σ'' hk2 ha ↦ ?_
    have hsub : ∀ b ∈ B.blocks g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L t).blocks) ++ l2), b ∈ List.filter (· ∉ [(X.ptr, z * X.cap)])
        (B.blocks g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L t).blocks) ++ (X.block z ++ l2))) := fun b hb' ↦
      List.mem_filter.mpr ⟨hperm.mem_iff.mpr (List.mem_cons_of_mem _ hb'), decide_eq_true fun hx ↦ hnd.1 (List.mem_singleton.mp hx ▸ hb')⟩
    have core' : ∀ b ∈ roundBlocks g B P R L, b ∈ B.blocks g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L t).blocks) ++ l2) := fun b hb ↦
      (List.mem_append.mp hb).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)
    have hff : FrSame m0 [(0, 0)] st.data.dmem st2.data.dmem := (hf1.trans ha.frame).mono rfl
    exact cont st2 σ'' (ha.pc.trans hl1.2.2.2) (h.step H hr hl ((kept_body H).mpr (hk2.sub hsub hnd.2)) ((ha.regs .rbp rfl).trans (tmpl_reg hl1 h1.2.1)) hff (by decide +kernel)
      (fun b hb' q hq' ↦ (ha.blocks b (hsub b (core' b hb')) q hq').trans (hq q (hk.own_stk H (core b hb') hq')))
      fun q hq' ↦ (ha.written q hq' id).trans (hq q fun hx ↦ H.stk_blocks hx (inl_reg hq'))) hff ha.reach

/-- **The round's last directives**, with the weights freed: the head of the next round. -/
theorem round_end (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hr : ∀ b ∈ (reg m0 .rdx, TranscriptTier.psSize) :: psRest g, b ∈ rw')
    (hl : ∀ b ∈ psRest g, b ∈ σ.live) (hp : Placed productsCode k) (h : InRound rt S σ T pool wp tb cell sc g m0 j r 3 x y c sp bytes [] σ' lines B P R L ls st.data) (hm : r + 1 < g.D - leftAt g.D j)
    (hM : MessagesAt m0 y.fold st.data) (hpc : st.pc = Host.addrOf (k + 8492)) (hs : Reaches s0 st) :
    Eventually (step1 Host.exe) (At k 5159 (Frame.Round rt S σ T pool wp tb cell sc g m0 j (r + 1))) st := by
  have hk := (kept_body H).mp h.walking.kept
  have w1 := h.round
  have w2 := h.rounds.2
  have b1 : r + 1 < 2 ^ 64 := w1.2 ▸ wordOf_lt_pow _ _ 8
  have b2 : g.D - leftAt g.D j < 2 ^ 64 := w2.2 ▸ wordOf_lt_pow _ _ 8
  have hrs : endCut.regions (ghosts m0 [0, reg st.data .rbp, BitVec.ofNat 64 (r + 1), BitVec.ofNat 64 (g.D - leftAt g.D j)]) = frameReg m0 :: [] := rfl
  refine tmpl_walk H hk hp wEnd hrs (fun _ hr ↦ by cases hr) .nil hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp')
    ⟨trivial, trivial, trivial⟩ hs ⟨fun st1 hl1 _ ↦ ?_, fun st1 hl1 _ ↦ ?_, trivial⟩
  · simp only [endCut, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact h.walking.kept.rsp.trans (frame_ptr H hrs 0).symm
    · rfl
  · simp only [endCut, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact frame_in H hrs (ByteWord.ofNat w1)
    · exact frame_in H hrs (ByteWord.ofNat w2)
  · obtain ⟨hk1, hf1, hq1⟩ := tmpl_leaf H hk hrs (fun _ hr ↦ by cases hr) .nil hl1 (show wEnd.S0.reg .rsp = some (.ptr 0 (8 : Nat)) by decide +kernel) (f' := depth m0) (by omega) (lim := []) (by decide +kernel)
      (fun _ hp' ↦ by cases hp')
    have hq : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hq1 q hq fun _ hp' ↦ by cases hp'
    have core : ∀ b ∈ roundBlocks g B P R L, b ∈ B.blocks g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L t).blocks) ++ []) := fun b hb ↦ by rwa [List.append_nil]
    have h' := h.step H hr hl ((kept_body H).mpr hk1) (tmpl_reg hl1 (show wEnd.S0.reg .rbp = some (.var 19) by decide +kernel)) hf1 (by decide +kernel) (fun b hb' q hq' ↦ hq q (hk.own_stk H (core b hb') hq'))
      fun q hq' ↦ hq q fun hx ↦ H.stk_blocks hx (inl_reg hq')
    have hW := h'.walking
    rw [List.append_nil] at hW
    have hn := h'.next
    have es : y.s = x.s := by rw [hn]
    have ec : y.c = x.c := by rw [hn]
    have er : y.rs = x.rs ++ [c] := by rw [hn]
    refine .done _ ⟨hl1.2.2, y, sp, bytes, σ', lines, B, P, R, L, ls, ⟨h'.state, h'.two, ⟨hW, tmpl_reg hl1 (show wEnd.S0.reg .r13 = some (.lit 576460752303423488) by decide +kernel)⟩, h'.left, by rw [es]; exact h'.values,
      by rw [es]; exact h'.point, ?_, fun t ↦ ?_⟩, hm, tmpl_reg hl1 (show wEnd.S0.reg .rbx = some (.var 20) by decide +kernel), h'.rounds, by rw [ec]; exact h'.combiner, hM.keep hf1 (by decide +kernel)⟩
    · rw [er, List.length_append, List.length_singleton, h'.rs.1]
      exact ⟨rfl, h'.rs.2⟩
    · have := h'.trees t
      rw [ite_eq_left t.isLt, ite_eq_left t.isLt, Nat.sub_sub] at this
      exact this
  · have e : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (r + 1)) (BitVec.ofNat 64 (g.D - leftAt g.D j))) = false := hl1.2.1.1
    have e' : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (r + 1)) (BitVec.ofNat 64 (g.D - leftAt g.D j)) = true := by simpa using e
    have := of_decide_eq_true (cmp_eq b1 b2 e').symm
    omega

/-- **The weights are freed and the next round starts** (`RoundParts.frees`). -/
public theorem frees (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hr : ∀ b ∈ (reg m0 .rdx, TranscriptTier.psSize) :: psRest g, b ∈ rw')
    (hl : ∀ b ∈ psRest g, b ∈ σ.live) (hp : Placed productsCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) :
    Part k 8474 (FoldedAt rt S σ T pool wp tb cell sc g m0 j r) (At k 5159 (Frame.Round rt S σ T pool wp tb cell sc g m0 j (r + 1))) := by
  rintro m ⟨x, y, c, sp, bytes, σ1, lines, B, P, R, L, W, ls, h⟩
  have hM := h.messages
  have hW := h.weights
  have h1 := h.round
  rw [show W.blocks = W.lo.block 24 ++ (W.hi.block 24 ++ (W.lo8.block 192 ++ [])) by rw [EqBufs.blocks, List.append_nil, List.append_assoc]] at h1
  have e1 : off (gf m0 1728) 24 = gf m0 1752 := (gf_add m0 1728 24).symm
  have e2 : off (gf m0 1728) 48 = gf m0 1776 := (gf_add m0 1728 48).symm
  have hhi := hW.hi.1
  have hlo8 := hW.lo8.1
  rw [e1] at hhi
  rw [e2] at hlo8
  refine free_weight H hr hl hp hfree hSr h1 hW.lo.1 wLo ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ rfl (.refl _)
    fun st2 σ2 p2 h2 f2 s2 ↦ ?_
  refine free_weight H hr hl hp hfree hSr h2 (hhi.keep (f2.ag (by decide) (by decide))) wHi ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ p2 s2 fun st3 σ3 p3 h3 f3 s3 ↦ ?_
  have f3' := f2.trans f3
  refine free_weight H hr hl hp hfree hSr h3 (hlo8.keep (f3'.ag (by decide) (by decide))) wLo8 ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ p3 s3 fun st4 σ4 p4 h4 f4 s4 ↦ ?_
  exact (round_end H hr hl hp h4 h.more (hM.keep (f3'.trans f4) (by decide +kernel)) p4 s4).mono fun _ ↦ .inl

end

end ProverAsm.Bus.X64.Products.Round

#guard_axioms ProverAsm.Bus.X64.Products.Round.frees
