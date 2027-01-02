module

public import ProverAsm.Whir.Rec.Weights.Tail
import all ProverAsm.Whir.Rec.Weights.TailWalks
import ProverAsm.Whir.Rec.Rounds.State
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# A level ends and the next one starts (x86-64)

`level_next`: from the glued weights (directive 6511, `AtGlued`) each run frees the level's buffers, moves the new commitment to the place of the opened one, and comes to block `_339` (directive 2246, `AtLevel`).
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit
open ProverAsm.Model.Whir.Recursive (LevelState)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {k i : Nat} {next : Whir.Level} {s : LevelState} {st s0 : MachineState}

/-- **From the glued weights to the next level.** Conditions not shown together: no state is given here that meets all the premises. -/
theorem level_next (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hi : i < 2 ^ 32) (hmu : s.mu < 64) (hrate : 0 < s.mu - next.fold + next.logInvRate) (h : AtGlued rt S σ T pool wp tb cell sc a m0 σ' own i next s st.data)
    (hpc : st.pc = Host.addrOf (k + 6511)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2246) ∧ (∃ σ2 own2, AtLevel rt S σ T pool wp tb cell sc a m0 σ2 own2 (i + 1) next s st'.data) ∧ Reaches s0 st') st := by
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨lines', hk⟩ := h.base.kept
  obtain ⟨sp, pb, h1, h2, h3, h4, h5⟩ := h.base.transcript
  -- The blocks.
  have bl : ∀ l : List (BitVec 64), (∀ q ∈ l, q ∈ levelBufs m0 st.data ++ (usedBufs m0 i st.data ++ laterBufs m0 2688 st.data)) → ∃ B : List (BitVec 64 × Nat), B.map (·.1) = l ∧ ∀ b ∈ B, b ∈ own := fun l hl ↦ exists_blocks fun q hq ↦ h5 q (hl q hq)
  obtain ⟨Bl, el, ol⟩ := bl (levelBufs m0 st.data) fun q hq ↦ List.mem_append_left _ hq
  obtain ⟨Bn, en, on⟩ := bl (laterBufs m0 2688 st.data) fun q hq ↦ by simp [hq]
  obtain ⟨B1, e1, o1⟩ := bl (frBuf m0 136 144 st.data) fun q hq ↦ by simp [usedBufs, hq]
  obtain ⟨B2, e2, o2⟩ := bl (frBuf m0 3136 3144 st.data) fun q hq ↦ by simp [usedBufs, hq]
  obtain ⟨B3, e3, o3⟩ := bl (frBuf m0 3184 3192 st.data) fun q hq ↦ by simp [usedBufs, hq]
  obtain ⟨Bo, eo, oo⟩ := bl (if i = 0 then [] else frBuf m0 1752 1760 st.data ++ (frBuf m0 1776 1784 st.data ++ (frBuf m0 1728 1736 st.data ++ frBuf m0 1800 1808 st.data))) fun q hq ↦ by
    unfold usedBufs; simp only [List.mem_append]; exact .inr (.inl (.inr (.inr (.inr (.inl hq)))))
  obtain ⟨B8, e8, o8⟩ := bl (frBuf m0 80 176 st.data) fun q hq ↦ by simp [usedBufs, hq]
  obtain ⟨B9, e9, o9⟩ := bl (frBuf m0 192 224 st.data) fun q hq ↦ by simp [usedBufs, hq]
  obtain ⟨Ba, ea, oa⟩ := bl (frBuf m0 2152 2160 st.data) fun q hq ↦ by simp [usedBufs, hq]
  obtain ⟨Bb, eb, ob⟩ := bl (frBuf m0 1856 1864 st.data) fun q hq ↦ by simp [usedBufs, hq]
  set K := Bl ++ (Bn ++ pb.blocks) with hK
  have hKn : (K.map (·.1)).Nodup ∧ (B1 ++ (B2 ++ (B3 ++ (Bo ++ (B8 ++ (B9 ++ (Ba ++ (Bb ++ K)))))))).Nodup := by
    have hu : usedBufs m0 i st.data = (B1 ++ (B2 ++ (B3 ++ (Bo ++ (B8 ++ (B9 ++ (Ba ++ Bb))))))).map (·.1) := by
      simp only [List.map_append, e1, e2, e3, eo, e8, e9, ea, eb]
      rfl
    rw [hu, ← el, ← en, ← List.map_append, ← List.map_append, ← List.map_append] at h4
    have h6 := List.Nodup.of_map _ h4
    refine ⟨h4.sublist (List.Sublist.map _ ?_), ?_⟩
    · rw [hK, ← List.append_assoc]
      exact ((List.sublist_append_right _ _).append_left _).append_right _
    · refine (List.Perm.nodup_iff ?_).mp h6
      generalize hU : B1 ++ (B2 ++ (B3 ++ (Bo ++ (B8 ++ (B9 ++ (Ba ++ Bb)))))) = U
      have e : B1 ++ (B2 ++ (B3 ++ (Bo ++ (B8 ++ (B9 ++ (Ba ++ (Bb ++ K))))))) = U ++ K := by rw [← hU]; simp only [List.append_assoc]
      rw [e, hK, List.append_assoc, ← List.append_assoc Bl, List.append_assoc Bl, ← List.append_assoc U]
      simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := Bl) (l₂ := U)).append_right (Bn ++ pb.blocks)
  have hKo : ∀ b ∈ K, b ∈ own := fun b hb ↦ by
    simp only [hK, List.mem_append] at hb
    exact hb.elim (ol b) fun hb ↦ hb.elim (on b) (h3 b)
  have hk0 := ProverAsm.Whir.Rec.Rounds.kept_sub hk (own' := B1 ++ (B2 ++ (B3 ++ (Bo ++ (B8 ++ (B9 ++ (Ba ++ (Bb ++ K)))))))) (fun b hb ↦ by
    simp only [List.mem_append] at hb
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb
    exacts [o1 b hb, o2 b hb, o3 b hb, oo b hb, o8 b hb, o9 b hb, oa b hb, ob b hb, hKo b hb]) hKn.2
  have hE0 : ∀ m : MachineData, Extra S m0 m [] := fun m ↦ ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
  have W0 : Way rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem K recFrame σ' lines' (B1 ++ (B2 ++ (B3 ++ (Bo ++ (B8 ++ (B9 ++ (Ba ++ (Bb ++ K)))))))) [] st.data :=
    (Way.start hk0).less fun b hb ↦ by simp [hb]
  -- A free of one of the buffers, `L` what the frame's bytes have changed since 6511.
  have step : ∀ {x : Nat × Nat × Nat × Nat}, x ∈ frees → ∀ {L : List (Nat × Nat)}, (clear L x.2.1 && clear L x.2.2.1) = true → ∀ {sb : MachineData} {σ1 : RtState} {s1 : MachineState} {B D : List (BitVec 64 × Nat)},
      Way rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 sb.dmem K recFrame σ1 lines' (B ++ D) L s1.data → (∀ b ∈ K, b ∈ D) → B.map (·.1) = frBuf m0 x.2.1 x.2.2.1 sb →
      s1.pc = Host.addrOf (k + x.1) → Reaches s0 s1 → ∀ {R : MachineState → Prop}, (∀ st' σ'', Way rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 sb.dmem K recFrame σ'' lines' D L st'.data →
        st'.pc = Host.addrOf (k + x.2.2.2) → reg st'.data .rbx = reg s1.data .rbx → Reaches s0 st' → Eventually (step1 Host.exe) R st') → Eventually (step1 Host.exe) R s1 := by
    intro x hx L hL sb σ1 s1 B D hM hsub hB hpc hr R cont
    have hco : x.2.1 + 8 ≤ frN ∧ x.2.2.1 + 8 ≤ frN := (show ∀ x ∈ frees, x.2.1 + 8 ≤ frN ∧ x.2.2.1 + 8 ≤ frN by decide) x hx
    rw [Bool.and_eq_true] at hL
    exact free_opt hp hfree H hAr hSr hx hM hsub (hB.trans (frBuf_same hM.frame hL.1 hL.2 hco.1 hco.2).symm) hpc hr cont
  -- From the move of the commitment on.
  have tail : ∀ {σ1 : RtState} {s1 : MachineState}, Way rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem K recFrame σ1 lines' (B8 ++ (B9 ++ (Ba ++ (Bb ++ K)))) [] s1.data →
      s1.pc = Host.addrOf (k + 6553) → Reaches s0 s1 → Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2246) ∧ (∃ σ2 own2, AtLevel rt S σ T pool wp tb cell sc a m0 σ2 own2 (i + 1) next s st'.data) ∧ Reaches s0 st') s1 := by
    intro σ1 s1 W1 p1 r1
    have hself : ∀ {o : Nat}, o + 8 ≤ recFrame → FrWord m0 o (BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 o) 8)).toNat st.data := fun {o} ho ↦ word_self fun j hj ↦ by
      have hsl := slot_cases H hAr (F := recFrame) (by omega) (o := o + j) (by omega)
      have := hk.stk_map H (hsl.2.2 (by omega))
      rwa [slot, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    let gM := gv s1.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) ([0, 0] ++ (List.range 22).map fun j ↦ BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 (2688 + 8 * j)) 8))
    have hgM : ∀ j < 22, gM (20 + j) = BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 (2688 + 8 * j)) 8) := fun j hj ↦ by
      show (if 20 + j = 17 then _ else if 20 + j < 100 then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_left (by omega), show 20 + j - 18 = j + 2 by omega]
      simp [hj]
    have hAM : WideAt m0 recFrame [] atMove gM := rfl
    refine seg_walk H hS hp W1.kept wMove hAM (hE0 _) p1 (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial⟩ r1 ⟨fun s2 hl r2 ↦ ?_, trivial⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw'
      have hj := List.mem_range.mp hj
      have e : (Sym.var (20 + j)).eval (atMove.envAt k gM s1.data) = _ := hgM j hj
      refine ⟨rfl, .inl ⟨rfl, Nat.le_add_left _ _, ?_⟩⟩
      show FrWord m0 (2688 + 8 * j) ((Sym.var (20 + j)).eval (atMove.envAt k gM s1.data)).toNat s1.data
      rw [e]
      exact W1.word (hself (show 2688 + 8 * j + 8 ≤ 7816 by omega)) rfl (show 2688 + 8 * j + 8 ≤ 7832 by omega)
    obtain ⟨M2, fw, -, -⟩ := seg_leaf H hAr hS W1.kept hAM (hE0 _) W1.sub hl (f' := recFrame) (o := 8) rfl (by omega) (lim := [(0, 1688, 1864)]) (by decide +kernel) fun p hp' ↦ by
      obtain rfl := List.mem_singleton.mp hp'
      exact .inl ⟨rfl, by decide⟩
    have mv2 : ∀ j < 22, FrWord m0 (1680 + 8 * j) (wordOf st.data.dmem (fr m0 (2688 + 8 * j)) 8) s2.data := fun j hj ↦ by
      have hw : ((List.range 22).all fun j ↦ hasWord atMove wMove.S0 0 (1680 + 8 * j + 8) (.var (20 + j))) = true := by decide +kernel
      have := fw (List.all_eq_true.mp hw j (List.mem_range.mpr hj))
      have e : (Sym.var (20 + j)).eval (atMove.envAt k gM s1.data) = _ := hgM j hj
      rwa [e, nat64 (wordOf_lt _ _)] at this
    have W2 := W1.trans_keep M2
    have W2 := W2.norm (L' := [(1680, 1856)]) (by decide)
    have V2 : Way rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 s2.data.dmem K recFrame σ1 lines' (B8 ++ (B9 ++ (Ba ++ (Bb ++ K)))) [] s2.data := (Way.start W2.kept).less fun b hb ↦ by simp [hb]
    have b2 : ∀ {c p : Nat}, (clear [(1680, 1856)] c && clear [(1680, 1856)] p) = true → c + 8 ≤ frN → p + 8 ≤ frN → frBuf m0 c p s2.data = frBuf m0 c p st.data := fun hc h1 h2 ↦ by
      rw [Bool.and_eq_true] at hc
      exact frBuf_same W2.frame hc.1 hc.2 h1 h2
    refine step (x := (6566, 80, 176, 6571)) (by decide) rfl V2 (fun b hb ↦ by simp [hb]) (e8.trans (b2 (by decide) (by decide) (by decide)).symm) hl.2.2 r2 fun t3 σ3 W3 p3 _ r3 ↦ ?_
    refine step (x := (6571, 192, 224, 6577)) (by decide) rfl W3 (fun b hb ↦ by simp [hb]) (e9.trans (b2 (by decide) (by decide) (by decide)).symm) p3 r3 fun t4 σ4 W4 p4 _ r4 ↦ ?_
    refine step (x := (6577, 2152, 2160, 6583)) (by decide) rfl W4 (fun b hb ↦ by simp [hb]) (ea.trans (b2 (by decide) (by decide) (by decide)).symm) p4 r4 fun t5 σ5 W5 p5 _ r5 ↦ ?_
    refine step (x := (6583, 1856, 1864, 6589)) (by decide) rfl W5 (fun b hb ↦ hb) (eb.trans (b2 (by decide) (by decide) (by decide)).symm) p5 r5 fun t6 σ6 V6 p6 _ r6 ↦ ?_
    have W6 := W2.trans_keep V6
    rw [List.append_nil] at W6
    let gX := gv t6.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 (2 ^ s.mu)]
    have hAX : WideAt m0 recFrame [] atNext gX := rfl
    have hp64 : 2 ^ s.mu < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hmu
    refine seg_walk H hS hp W6.kept wNext hAX (hE0 _) p6 (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial⟩ r6 ⟨fun t7 hl7 r7 ↦ ?_, fun t7 hl7 _ ↦ ?_, trivial⟩
    · simp only [atNext, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (W6.word (o := 2576) h.left.2 (by decide) (by decide))⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (W6.word (o := 88) h.left.1 (by decide) (by decide))⟩⟩
    swap
    · exfalso
      have h1 : (_ : BitVec 64) = BitVec.ofNat 64 0 := (not_eq hl7.2.1.1).mpr rfl
      have := ofNat_inj64 (by omega) (by decide) ((and_same _).symm.trans h1 : BitVec.ofNat 64 (i + 1) = _)
      omega
    obtain ⟨M7, fw7, rg7, rp7⟩ := seg_leaf H hAr hS W6.kept hAX (hE0 _) W6.sub hl7 (f' := recFrame) (o := 8) rfl (by omega) (lim := [(0, 56, 64), (0, 80, 88)]) (by decide +kernel) fun p hp' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl <;> exact .inl ⟨rfl, by decide⟩
    have w48 := fw7 (o := 48) (v := .var 19) (by decide +kernel)
    have w72 := fw7 (o := 72) (v := .lit 18446744073709551615) (by decide +kernel)
    rw [show ((Sym.var 19).eval (atNext.envAt k gX t6.data)).toNat = i + 1 from nat64 (by omega)] at w48
    have W7 := (W6.trans_keep M7).norm (L' := [(1680, 1856), (48, 56), (72, 80)]) (by decide)
    have hf := W7.frame
    have hs := W7.same
    -- The state.
    have mv7 : ∀ j < 22, FrWord m0 (1680 + 8 * j) (wordOf st.data.dmem (fr m0 (2688 + 8 * j)) 8) t7.data := fun j hj ↦ by
      have hc : ((List.range 22).all fun j ↦ clear (frOf [(0, 56, 64), (0, 80, 88)]) (1680 + 8 * j)) = true := by decide
      exact M7.word (V6.frame.frWord (mv2 j hj) rfl (show 1680 + 8 * j + 8 ≤ 7832 by omega)) (List.all_eq_true.mp hc j (List.mem_range.mpr hj)) (show 1680 + 8 * j + 8 ≤ 7832 by omega)
    have old7 : ∀ j < 22, FrWord m0 (2688 + 8 * j) (wordOf st.data.dmem (fr m0 (2688 + 8 * j)) 8) t7.data := fun j hj ↦ by
      have hc : ((List.range 22).all fun j ↦ clear [(1680, 1856), (48, 56), (72, 80)] (2688 + 8 * j)) = true := by decide
      have := hself (show 2688 + 8 * j + 8 ≤ 7816 by omega)
      rw [nat64 (wordOf_lt _ _)] at this
      exact hf.frWord this (List.all_eq_true.mp hc j (List.mem_range.mpr hj)) (show 2688 + 8 * j + 8 ≤ 7832 by omega)
    have hmv : Moves t7.data.dmem t7.data.dmem (fr m0 2688) (fr m0 1680) 176 := fun j hj ↦ by
      have h1 := moves_word (old7 (j / 8) (by omega)) (mv7 (j / 8) (by omega)) (j % 8) (by omega)
      rw [fr_off, fr_off] at h1
      unfold off at h1
      rwa [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at h1
    have mw : ∀ o, o + 8 ≤ 176 → wordOf t7.data.dmem (fr m0 (1680 + o)) 8 = wordOf t7.data.dmem (fr m0 (2688 + o)) 8 := fun o ho ↦ by
      rw [fr_off, fr_off]
      exact (hmv.sub ho).word
    have eb : laterBufs m0 1680 t7.data = laterBufs m0 2688 st.data := by
      rw [← laterBufs_same hf (o := 2688) (by decide) (by decide)]
      unfold laterBufs frBuf bufAt
      have m0' := mw 0 (by decide)
      rw [Nat.add_zero, Nat.add_zero] at m0'
      rw [m0', mw 48 (by decide), mw 56 (by decide), mw 72 (by decide), mw 80 (by decide), mw 96 (by decide), mw 104 (by decide), mw 120 (by decide), mw 128 (by decide)]
    have el' : levelBufs m0 t7.data = levelBufs m0 st.data := levelBufs_same hf (by decide) (by decide)
    have hst : ∀ {l : List (BitVec 64)} {B : List (BitVec 64 × Nat)}, B.map (·.1) = l → (∀ b ∈ B, b ∈ own ∧ b ∈ K) → Stays own K l := fun hB hb b hbo hbl ↦ by
      rw [← hB] at hbl
      obtain ⟨b', h1, h2⟩ := List.mem_map.mp hbl
      exact own_inj hk.own hk.la (hb b' h1).1 hbo h2 ▸ (hb b' h1).2
    have hKl : ∀ b ∈ Bl, b ∈ own ∧ b ∈ K := fun b hb ↦ ⟨ol b hb, by simp [hK, hb]⟩
    have hKm : ∀ b ∈ Bn, b ∈ own ∧ b ∈ K := fun b hb ↦ ⟨on b hb, by simp [hK, hb]⟩
    obtain ⟨bn, hfr⟩ := h.fresh
    have hcom := (hmv.mono (k := 160) (by decide)).commitment (own := K) (fun _ _ _ _ ↦ rfl) (commitment_keep hf hs (fun _ h ↦ h) hfr hrate (by decide) (by decide) (hst en hKm))
    have row : ∀ {j v : Nat}, j < 22 → FrWord m0 (2688 + 8 * j) v st.data → FrWord m0 (1680 + 8 * j) v t7.data := fun hj hw ↦ by have := mv7 _ hj; rwa [hw.2] at this
    refine .done _ ⟨hl7.2.2, ⟨σ6, K, ?_⟩, r7⟩
    have hi1 : ¬ i + 1 = 0 := Nat.succ_ne_zero i
    have hrsp : rspOf t7.data = rspOf st.data := W7.kept.rsp.trans hk.rsp.symm
    refine ⟨⟨⟨_, W7.kept⟩, fixed_keep hf h.base.fixed hrsp (by decide) (by decide), hf.frWord h.base.inTask (by decide) (by decide), ⟨sp, pb, h1, Eqs.proverState (Eqs.ofOwn W7.state (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)) hs
        (fun b hb ↦ by simp [hK, hb]) h2, fun b hb ↦ by simp [hK, hb], ?_, fun q hq ↦ ?_⟩, tables_keep hf hs (fun _ h ↦ h) h.base.tables h.base.capW (by decide) (by decide) (hst el hKl),
        h.base.capW.imp fun c hc ↦ ⟨hc.1, hf.frWord hc.2 (by decide) (by decide)⟩, fun h ↦ absurd h hi1⟩,
      ⟨by unfold OpenedHeld; rw [ite_eq_right hi1]; exact ⟨bn, hcom⟩, by rw [ite_eq_right hi1]; exact w72, by
        rw [ite_eq_right fun h ↦ hi1 h.1]
        exact ⟨hf.frWord h.noMsg.1 (by decide) (by decide), hf.frWord h.noMsg.2.1 (by decide) (by decide), hf.frWord h.noMsg.2.2 (by decide) (by decide)⟩,
        fun _ ↦ ⟨row (j := 20) (by decide) h.freshRows.1, row (j := 21) (by decide) h.freshRows.2⟩⟩, Nat.succ_pos i, ?_, ?_, rp7 .r13 (o := 3136) rfl, w48⟩
    · unfold openedBufs
      rw [ite_eq_right hi1, eb, el', List.append_assoc]
      have := hKn.1
      rwa [hK, List.map_append, List.map_append, el, en] at this
    · unfold openedBufs at hq
      rw [ite_eq_right hi1, eb, el', ← el, ← en, ← List.map_append] at hq
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
      exact ⟨b.2, (List.mem_append.mp hb).elim (fun hb ↦ (hKl b hb).2) fun hb ↦ (hKm b hb).2⟩
    · rw [rg7 .r15 rfl]; exact nat64 hp64
    · rw [rg7 .r9 rfl]; exact nat64 (by omega)
  refine step (x := (6511, 136, 144, 6515)) (by decide) rfl W0 (fun b hb ↦ by simp [hb]) e1 hpc hr fun t1 σ1 W1 p1 _ r1 ↦ ?_
  refine step (x := (6515, 3136, 3144, 6520)) (by decide) rfl W1 (fun b hb ↦ by simp [hb]) e2 p1 r1 fun t2 σ2 W2 p2 _ r2 ↦ ?_
  refine step (x := (6520, 3184, 3192, 6525)) (by decide) rfl W2 (fun b hb ↦ by simp [hb]) e3 p2 r2 fun t3 σ3 W3 p3 _ r3 ↦ ?_
  -- The opened commitment.
  obtain ⟨t, ht, ht1⟩ : ∃ t : Nat, FrWord m0 1680 t st.data ∧ t < 2 ^ 64 ∧ (i = 0 → t = 2 ^ 64 - 1) ∧ (i ≠ 0 → t < 2) := by
    by_cases h0 : i = 0
    · exact ⟨_, h.base.none h0, by decide, fun _ ↦ rfl, fun h ↦ absurd h0 h⟩
    · refine ⟨wordOf st.data.dmem (fr m0 1680) 8, ⟨fun j hj ↦ ?_, rfl⟩, wordOf_lt _ _, fun h ↦ absurd h h0, fun _ ↦ h.tag h0⟩
      have hsl := slot_cases H hAr (F := recFrame) (by omega) (o := 1680 + j) (by show 1680 + j < 7816 + 8 + 8; omega)
      have := hk.stk_map H (hsl.2.2 (by show 1680 + j < 7816 + 8; omega))
      rwa [slot, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  let gT := gv t3.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, BitVec.ofNat 64 t]
  have hAT : WideAt m0 recFrame [] atTag gT := rfl
  refine seg_walk H hS hp W3.kept wTag hAT (hE0 _) p3 (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial⟩ r3 ⟨fun t4 hl hr4 ↦ ?_, fun t4 hl hr4 ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hw'
    exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (W3.word (o := 1680) ht rfl (by decide))⟩⟩
  all_goals
    obtain ⟨M4, -, rg, -⟩ := seg_leaf H hAr hS W3.kept hAT (hE0 _) W3.sub hl (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
    have W4 := W3.trans_keep M4
    rw [show frOf [] = [] from rfl, List.append_nil] at W4
  · have e := ofNat_inj64 ht1.1 (by decide) ((is_eq hl.2.1.1).mpr rfl)
    have h0 : i = 0 := Classical.byContradiction fun h0 ↦ by have := ht1.2.2 h0; omega
    rw [ite_eq_left h0] at eo
    obtain rfl := List.map_eq_nil_iff.mp eo
    exact tail W4 hl.2.2 hr4
  have h0 : i ≠ 0 := fun h0 ↦ by
    have h2 : BitVec.ofNat 64 t = BitVec.ofNat 64 (2 ^ 64 - 1) → false = true := (is_eq hl.2.1.1).mp
    exact absurd (h2 (by rw [ht1.2.1 h0])) (by decide)
  have h2 := ht1.2.2 h0
  have hrb : reg t4.data .rbx = BitVec.ofNat 64 t := rg .rbx rfl
  rw [ite_eq_right h0] at eo
  obtain ⟨B5, Bo, rfl, e5, eo⟩ := List.map_eq_append_iff.mp eo
  obtain ⟨B6, Bo, rfl, e6, eo⟩ := List.map_eq_append_iff.mp eo
  obtain ⟨B4, B7, rfl, e4, e7⟩ := List.map_eq_append_iff.mp eo
  simp only [List.append_assoc] at W4
  refine step (x := (6529, 1752, 1760, 6533)) (by decide) rfl W4 (fun b hb ↦ by simp [hb]) e5 hl.2.2 hr4 fun t5 σ5 W5 p5 q5 r5 ↦ ?_
  refine step (x := (6533, 1776, 1784, 6538)) (by decide) rfl W5 (fun b hb ↦ by simp [hb]) e6 p5 r5 fun t6 σ6 W6 p6 q6 r6 ↦ ?_
  let gK := gv t6.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, BitVec.ofNat 64 t]
  have hAK : WideAt m0 recFrame [] atKind gK := rfl
  refine seg_walk H hS hp W6.kept wKind hAK (hE0 _) p6 (fun p hp' ↦ ?_) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ r6 ⟨fun t7 hl7 hr7 ↦ ?_, fun t7 hl7 hr7 ↦ ?_, fun t7 hl7 hr7 ↦ ?_, trivial⟩
  · simp only [atKind, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr ((q6.trans q5).trans hrb))
  swap
  · exfalso
    have c1 : ((!CmpOp.apply .eq .W32 (BitVec.ofNat 64 t) (BitVec.ofNat 64 1)) = true) := hl7.2.1.1
    have c2 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 t)) (BitVec.ofNat 64 0) = false := hl7.2.1.2.1
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · exact absurd c2 (by decide)
    · exact absurd c1 (by decide)
  all_goals
    obtain ⟨M7, -, -, -⟩ := seg_leaf H hAr hS W6.kept hAK (hE0 _) W6.sub hl7 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
    have W7 := W6.trans_keep M7
    rw [show frOf [] = [] from rfl, List.append_nil] at W7
    refine step (x := (6543, 1728, 1736, 6548)) (by decide) rfl W7 (fun b hb ↦ by simp [hb]) e4 hl7.2.2 hr7 fun t8 σ8 W8 p8 _ r8 ↦ ?_
    exact step (x := (6548, 1800, 1808, 6553)) (by decide) rfl W8 (fun b hb ↦ by simp [hb]) e7 p8 r8 fun t9 σ9 W9 p9 _ r9 ↦ tail W9 p9 r9

#guard_axioms level_next

end

end ProverAsm.Whir.Rec.Weights
