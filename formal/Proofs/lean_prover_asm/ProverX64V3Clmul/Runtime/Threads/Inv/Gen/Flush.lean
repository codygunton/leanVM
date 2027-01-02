import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.PreMove

/-!
# Flushes keep the invariant

`flush_data`: a flush of thread `i` lands at most one entry (the bytes `N` it names): memory changes there only;
thread `i`'s view keeps every tracked byte, the others' change only on `N`; the buffers shrink. So after the
publication a flush keeps `Pub` (`pub_flush`: the entry is on a claim's output, its claimer's); before it, a
worker's flush leaves every tracked byte, and thread 0's keeps its buffer fenced, or lands the entry word's store:
the publication (`pre_flush`).
-/

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {V : M}
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop} {Lc Lw : G → Prop}

/-- **A flush's data**: the bytes `N` the landed entry names (none if an empty group went). -/
theorem flush_data (hL : Laws A R) {S S' : Sys L M B G} {i : Nat} (h : Flush A i S S')
    (htd : ∀ g ∈ S.buf i, TD R P.Trk g) :
    ∃ N : BitVec 64 → Prop, (∀ x, N x → ∃ e ∈ (S.buf i).flatten, R.Names e x) ∧
      (∀ x, ¬ N x → R.byte S'.mem x = R.byte S.mem x) ∧
      (∀ k x, P.Trk x → (k = i ∨ ¬ N x) → R.byte (S'.view A k) x = R.byte (S.view A k) x) ∧
      (∀ k, ∀ e ∈ (S'.buf k).flatten, e ∈ (S.buf k).flatten) ∧ (∀ k, ∀ g' ∈ S'.buf k, ∃ g ∈ S.buf k, g'.Sublist g) ∧
      S'.thr = S.thr := by
  obtain ⟨hthr, -, hbj, -⟩ := flush_shape h
  obtain ⟨hsub, hc | ⟨P', e, Q, hb, hb', hm, hd⟩⟩ := flush_flat hL h htd
  · obtain ⟨hf, hm, -⟩ := hc
    refine ⟨fun _ ↦ False, fun _ h ↦ h.elim, fun x _ ↦ by rw [hm], fun k x _ _ ↦ ?_, fun k e he ↦ ?_,
      fun k g' hg' ↦ ?_, hthr⟩
    · rw [byte_sview hL, byte_sview hL, hm]
      by_cases hk : k = i
      · subst hk; rw [hf]
      · rw [hbj k hk]
    · by_cases hk : k = i
      · subst hk; rwa [hf] at he
      · rwa [hbj k hk] at he
    · by_cases hk : k = i
      · subst hk; exact hsub g' hg'
      · rw [hbj k hk] at hg'; exact ⟨g', hg', List.Sublist.refl _⟩
  · refine ⟨R.Names e, fun x hx ↦ ⟨e, by rw [hb]; simp, hx⟩, fun x hx ↦ by rw [hm, hL.apply, lastV_nn hx],
      fun k x hx hk ↦ ?_, fun k e' he' ↦ ?_, fun k g' hg' ↦ ?_, hthr⟩
    · rw [byte_sview hL, byte_sview hL]
      by_cases hki : k = i
      · subst hki; rw [hb, hb', hm, hL.apply]; exact lv_flush hd hx _
      · rw [hbj k hki, hm, hL.apply, lastV_nn (hk.resolve_left hki)]
    · by_cases hki : k = i
      · subst hki; rw [hb'] at he'; rw [hb]
        rcases List.mem_append.mp he' with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      · rwa [hbj k hki] at he'
    · by_cases hki : k = i
      · subst hki; exact hsub g' hg'
      · rw [hbj k hki] at hg'; exact ⟨g', hg', List.Sublist.refl _⟩

theorem td_sub {X : BitVec 64 → Prop} {g g' : List B} (h : TD R X g) (hs : g'.Sublist g) : TD R X g' := h.sublist hs

/-- **After the publication, a flush keeps `Pub`.** -/
theorem pub_flush (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hok : P.Ok) {S S' : Sys L M B G}
    {ps : Nat → Ph} {ls : Nat → L} {jc : Nat → Nat} (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) {i : Nat}
    (hi : i < P.T) (h : Flush A i S S')
    (hpv : ∀ k < P.T, tbOf S' k = tbOf S k ∧ Agree R (C.pv (tbOf S k)) (S'.view A k) (S.view A k))
    (hvh : ∀ k < P.T, Agree R (Hb k) (S'.view A k) (S.view A k))
    (hsh : ∀ k < P.T, ShR R P (S.view A k) (S'.view A k))
    (hro : ∀ k < P.T, Agree R C.ro (S'.view A k) (S.view A k)) :
    Pub A R C P V Prog Post Hb fl S' ps ls jc := by
  obtain ⟨N, hN, hm, hv, hE, hg, hthr⟩ := flush_data hL h (hP.td i hi)
  -- the landed entry names tracked bytes of claims' outputs only, and of claims whose buffer is `i`'s
  have hNt : ∀ x, N x → P.Trk x → (∃ c, P.Cl c ∧ P.wr c x) := fun x hx ht ↦ by
    obtain ⟨e, he, hn⟩ := hN x hx; exact (hP.bufT i hi e he x hn ht).1
  have hNw : ∀ x, P.Wd x → ¬ N x := fun x hw hx ↦ by
    obtain ⟨c, hc, h⟩ := hNt x hx (.inr hw); exact hok.wX x hw (.inr ⟨c, hc, h⟩)
  have hNr : ∀ x, P.rd x → ¬ N x := fun x hr hx ↦ by
    obtain ⟨c, hc, h⟩ := hNt x hx (Site.trk_rd hr); exact hok.rw c x hc h hr
  have hW : ∀ a, (∀ x, In8 a x → P.Wd x) → W R S' a = W R S a :=
    fun a ha ↦ W_congr fun x hx ↦ hm x (hNw x (ha x hx))
  -- a claim not landed on, or its owner `i`
  have hNoW : ∀ c j, NoW R P S j c → NoW R P S' j c := fun c j hn e he ↦ hn e (hE j e he)
  have hown : ∀ c k, P.Cl c → (k = i ∨ NoW R P S i c) → Agree R (P.Xc c) (S'.view A k) (S.view A k) :=
    fun c k hc hk x hx ↦ hv k x (Site.trk_xc hc hx) (hk.imp_right fun hn hx' ↦ by
      rcases hx with hr | hw
      · exact hNr x hr hx'
      · obtain ⟨e, he, hne⟩ := hN x hx'; exact hn e he x hne hw)
  have hmw : ∀ c, P.Cl c → NoW R P S i c → Agree R (P.wr c) S'.mem S.mem := fun c _ hn x hx ↦
    hm x fun hx' ↦ by obtain ⟨e, he, hne⟩ := hN x hx'; exact hn e he x hne hx
  exact {
    hP with
    gen := by rw [hW _ fun x ↦ Site.wd_gen]; exact hP.gen
    rem := fun j h1 hj hs ↦ by rw [hW _ fun x ↦ Site.wd_gen]; exact hP.rem j h1 hj hs
    ent := by rw [hW _ fun x ↦ Site.wd_ent]; exact hP.ent
    bal := by rw [hW _ fun x ↦ Site.wd_exi]; exact hP.bal
    ctr := by rw [hW _ fun x ↦ Site.wd_ctr, hW _ fun x ↦ Site.wd_exi]; exact hP.ctr
    tick := fun j c hj hh ↦ by rw [hW _ fun x ↦ Site.wd_ctr]; exact hP.tick j c hj hh
    rd := fun x hx ↦ (hm x (hNr x hx)).trans (hP.rd x hx)
    bufT := fun j hj e he ↦ hP.bufT j hj e (hE j e he)
    td := fun j hj g' hg' ↦ by obtain ⟨g, hg, hs⟩ := hg j g' hg'; exact td_sub (hP.td j hj g hg) hs
    drawn := fun h ↦ by rw [hW _ fun x ↦ Site.wd_ctr]; exact hP.drawn h
    claims := fun c hc ↦ by
      have hct : W R S' P.ctr = W R S P.ctr := hW _ fun x ↦ Site.wd_ctr
      rcases hP.claims c hc with ⟨h1, h2, h3⟩ | ⟨k, hk, h1, h2, h3⟩ | ⟨k, hk, h1, h2, h3⟩ | ⟨h0, h1, k, hk, h2, h3⟩
      · exact .inl ⟨by rw [hct]; exact h1, fun x hx ↦ (hmw c hc (h3 i hi) x hx).trans (h2 x hx),
          fun j hj ↦ hNoW c j (h3 j hj)⟩
      · exact .inr (.inl ⟨k, hk, h1, fun x hx ↦ (hmw c hc (h3 i hi) x hx).trans (h2 x hx),
          fun j hj ↦ hNoW c j (h3 j hj)⟩)
      · have ho := hown c k hc (Classical.byCases (p := k = i) .inl fun h ↦ .inr (h3 i hi (Ne.symm h)))
        obtain ⟨t, ht, h2⟩ := h2
        exact .inr (.inr (.inl ⟨k, hk, h1, ⟨t, by rw [hthr]; exact ht, by
          rw [(hpv k hk).1]
          exact hC.frame c _ _ _ _ _ _ _ h2 (fun x hx ↦ (ho x hx).symm) (fun x hx ↦ ((hpv k hk).2 x hx).symm)
            (fun x hx ↦ (hro k hk x hx).symm)
            (fun x hx ↦ (hvh k hk x hx).symm) (hsh k hk)⟩,
          fun j hj hjk ↦ hNoW c j (h3 j hj hjk)⟩))
      · have ho := hown c k hc (Classical.byCases (p := k = i) .inl fun h ↦ .inr (h3 i hi (Ne.symm h)))
        exact .inr (.inr (.inr ⟨by rw [hct]; exact h0, h1, k, hk, hC.postFrame c _ _ h2 fun x hx ↦ (ho x hx).symm,
          fun j hj hjk ↦ hNoW c j (h3 j hj hjk)⟩)) }

end ProverAsm.Threads.Inv.Gen

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {V : M}
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop} {Lc Lw : G → Prop}

theorem flat_sub_group {g1 g2 : List B} {e : B} (b a : List (List B)) :
    ∀ x ∈ (b ++ (g1 ++ g2) :: a).flatten, x ∈ (b ++ (g1 ++ e :: g2) :: a).flatten := by
  intro x hx
  obtain ⟨g, hg, hxg⟩ := List.mem_flatten.mp hx
  simp only [List.mem_append, List.mem_cons] at hg
  rcases hg with hg | rfl | hg
  · exact List.mem_flatten.mpr ⟨g, by simp [hg], hxg⟩
  · refine List.mem_flatten.mpr ⟨g1 ++ e :: g2, by simp, ?_⟩
    rcases List.mem_append.mp hxg with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  · exact List.mem_flatten.mpr ⟨g, by simp [hg], hxg⟩

theorem split_last {α : Type} {b c bb : List (List α)} {g z : List α} (h : b ++ g :: c = bb ++ [z]) :
    (c = [] ∧ b = bb ∧ g = z) ∨ ∃ c', c = c' ++ [z] ∧ bb = b ++ g :: c' := by
  rcases List.eq_nil_or_concat c with rfl | ⟨c', w, rfl⟩
  · have := List.append_inj' h rfl
    exact .inl ⟨rfl, this.1, by simpa using this.2⟩
  · have h' : (b ++ g :: c') ++ [w] = bb ++ [z] := by simpa using h
    have := List.append_inj' h' rfl
    simp only [List.cons.injEq, and_true] at this
    exact .inr ⟨c', by rw [this.2]; simp, this.1.symm⟩

/-- `Pre` after a move that keeps every tracked byte of memory and of thread 0's view, thread 0's buffer, and
shrinks or keeps the workers' tracked entries. -/
theorem pre_trk {S S' : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L} (hpre : Pre A R C P V S ps ls)
    (hm : Agree R P.Trk S'.mem S.mem) (hv : Agree R P.Trk (S'.view A 0) (S.view A 0)) (hb0 : S'.buf 0 = S.buf 0)
    (hE : ∀ j, ∀ e ∈ (S'.buf j).flatten, ∀ x, R.Names e x → P.Trk x → e ∈ (S.buf j).flatten)
    (hg : ∀ j, ∀ g' ∈ S'.buf j, ∃ g ∈ S.buf j, g'.Sublist g) : Pre A R C P V S' ps ls :=
  have hw : ∀ a, (∀ x, In8 a x → P.Trk x) → W R S' a = W R S a := fun a ha ↦ W_congr fun x hx ↦ hm x (ha x hx)
  have hv0 : ∀ a, (∀ x, In8 a x → P.Trk x) → wd (R.byte (S'.view A 0)) a = wd (R.byte (S.view A 0)) a :=
    fun a ha ↦ wd_congr fun x hx ↦ hv x (ha x hx)
  { hpre with
    gen := by rw [hw _ fun x ↦ Site.trk_gen]; exact hpre.gen
    closed := by rw [hw _ fun x ↦ Site.trk_ent]; exact hpre.closed
    bw := fun j h1 hj e he x hn hx ↦ hpre.bw j h1 hj e (hE j e he x hn hx) x hn hx
    view := fun x hx ↦ (hv x (.inl hx)).trans (hpre.view x hx)
    vctr := fun h ↦ by rw [hv0 _ fun x ↦ Site.trk_ctr]; exact hpre.vctr h
    vexi := fun h ↦ by rw [hv0 _ fun x ↦ Site.trk_exi]; exact hpre.vexi h
    ng := by rw [hb0]; exact hpre.ng
    b0 := fun h ↦ by rw [hb0]; exact hpre.b0 h
    b1 := fun h ↦ by rw [hb0]; exact hpre.b1 h
    td := fun j hj g' hg' ↦ by obtain ⟨g, hg, hs⟩ := hg j g' hg'; exact td_sub (hpre.td j hj g hg) hs }

/-- **Before the publication, a flush keeps `Pre`, or lands the entry word's store: the publication.** -/
theorem pre_flush (hL : Laws A R) (hok : P.Ok) {S S' : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L}
    (hpre : Pre A R C P V S ps ls) {i : Nat} (hi : i < P.T) (h : Flush A i S S') :
    Pre A R C P V S' ps ls ∨ Pub A R C P V Prog Post Hb fl S' ps ls (fun _ ↦ 0) := by
  obtain ⟨N, hN, hm, hv, hE, hg, -⟩ := flush_data hL h (hpre.td i hi)
  obtain ⟨-, -, hbj, hsh⟩ := flush_shape h
  have hE' : ∀ j, ∀ e ∈ (S'.buf j).flatten, ∀ x, R.Names e x → P.Trk x → e ∈ (S.buf j).flatten :=
    fun j e he _ _ _ ↦ hE j e he
  by_cases h0 : i = 0
  · subst h0
    have hv0 : Agree R P.Trk (S'.view A 0) (S.view A 0) := fun x hx ↦ hv 0 x hx (.inl rfl)
    have hNg : ∀ x, In8 P.gen x → ¬ N x := fun x hx hN' ↦ by
      obtain ⟨e, he, hn⟩ := hN x hN'; exact hpre.ng e he x hn hx
    -- off the entry word, a flush keeps `Pre`, thread 0's buffer fenced
    have keep : (∀ x, In8 P.ent x → R.byte S'.mem x = R.byte S.mem x) → (ps 0 ≠ .bump → Fenced R (S'.buf 0)) →
        (ps 0 = .bump → ∃ bb e, S'.buf 0 = bb ++ [[e]] ∧ ZeroSt R P.ent e ∧ Fenced R bb ∧
          Off R (In8 P.ent) bb.flatten) → Pre A R C P V S' ps ls := fun hne hF hF1 ↦
      { hpre with
        gen := by rw [W_congr fun x hx ↦ hm x (hNg x hx)]; exact hpre.gen
        closed := by rw [W_congr hne]; exact hpre.closed
        bw := fun j h1 hj ↦ by rw [hbj j (by omega)]; exact hpre.bw j h1 hj
        view := fun x hx ↦ (hv0 x (.inl hx)).trans (hpre.view x hx)
        vctr := fun h ↦ by rw [wd_congr fun x hx ↦ hv0 x (Site.trk_ctr hx)]; exact hpre.vctr h
        vexi := fun h ↦ by rw [wd_congr fun x hx ↦ hv0 x (Site.trk_exi hx)]; exact hpre.vexi h
        ng := fun e he ↦ hpre.ng e (hE 0 e he)
        b0 := fun h ↦ ⟨hF h, fun e he ↦ (hpre.b0 h).2 e (hE 0 e he)⟩
        b1 := hF1
        td := fun j hj g' hg' ↦ by obtain ⟨g, hg, hs⟩ := hg j g' hg'; exact td_sub (hpre.td j hj g hg) hs }
    by_cases hb : ps 0 = .bump
    · obtain ⟨bb, E, hbb, hz, hF, ho⟩ := hpre.b1 hb
      have hoff : ∀ b' : List (List B), (∀ e ∈ b'.flatten, e ∈ bb.flatten) → Off R (In8 P.ent) b'.flatten :=
        fun b' hs e he ↦ ho e (hs e he)
      rcases hsh with ⟨c, hc, hc', hm0⟩ | ⟨b, g1, e, g2, c, hc, hc', hmE, hp⟩
      · -- an empty group of `bb` goes
        rw [hbb] at hc
        obtain ⟨bb', rfl⟩ : ∃ bb', bb = [] :: bb' := by
          rcases bb with _ | ⟨x, bb'⟩
          · simp at hc
          · simp at hc; exact ⟨bb', by rw [hc.1]⟩
        simp only [List.cons_append, List.cons.injEq, true_and] at hc
        exact .inl (keep (fun x _ ↦ by rw [hm0]) (fun h ↦ absurd hb h)
          fun _ ↦ ⟨bb', E, by rw [hc', hc], hz, fenced_tail hF, hoff _ fun e he ↦ by simp at he ⊢; exact he⟩)
      · rw [hbb] at hc
        rcases split_last hc.symm with ⟨rfl, rfl, hg1⟩ | ⟨c', rfl, rfl⟩
        · -- the entry word's store lands: the publication
          obtain ⟨rfl, rfl, rfl⟩ : g1 = [] ∧ e = E ∧ g2 = [] := by
            rcases g1 with _ | ⟨x, g1⟩
            · simp at hg1; exact ⟨rfl, hg1.1, hg1.2⟩
            · simp at hg1
          have hb0 : b.flatten = [] := fenced_pass hL hz.1.1 b hF hp
          have hf' : (S'.buf 0).flatten = [] := by rcases hc' with h | ⟨-, -, -, h⟩ <;> rw [h] <;> simp [hb0]
          have hvm : Agree R P.Trk (S'.view A 0) S'.mem := view_off hL (by rw [hf']; intro e he; cases he)
          have hwv : ∀ a, (∀ x, In8 a x → P.Trk x) → W R S' a = wd (R.byte (S.view A 0)) a := fun a ha ↦
            wd_congr fun x hx ↦ ((hvm x (ha x hx)).symm.trans (hv0 x (ha x hx)))
          exact .inr (pub_start hok hb hpre.pw (by rw [W_congr fun x hx ↦ hm x (hNg x hx)]; exact hpre.gen)
            hpre.rem (fun j hj ↦ by
              by_cases hj0 : j = 0
              · subst hj0; rw [hf']; intro e he; cases he
              · rw [hbj j hj0]; exact hpre.bw j (by omega) hj)
            (fun j hj g' hg' ↦ by obtain ⟨g, hg, hs⟩ := hg j g' hg'; exact td_sub (hpre.td j hj g hg) hs)
            (fun x hx ↦ (hvm x (.inl hx)).symm.trans ((hv0 x (.inl hx)).trans (hpre.view x hx)))
            (by rw [hwv _ fun x ↦ Site.trk_ctr]; exact hpre.vctr (by rw [hb]; simp))
            (by rw [hwv _ fun x ↦ Site.trk_exi]; exact hpre.vexi (.inr hb))
            (wd_zero fun x hx ↦ by rw [hmE, hL.apply]; exact hz.2.2 x _ hx))
        · -- an entry of `bb` lands
          have hne : ∀ x, In8 P.ent x → R.byte S'.mem x = R.byte S.mem x := fun x hx ↦ by
            rw [hmE, hL.apply, lastV_nn (fun hn ↦ ho e (by simp) x hn hx)]
          refine .inl (keep hne (fun h ↦ absurd hb h) fun _ ↦ ?_)
          rcases hc' with hc' | ⟨rfl, rfl, rfl, hc'⟩
          · exact ⟨b ++ (g1 ++ g2) :: c', E, by rw [hc']; simp, hz, fenced_flush hL b hF hp,
              hoff _ (flat_sub_group b c')⟩
          · exact ⟨c', E, by rw [hc'], hz, fenced_tail hF, hoff _ fun e' he' ↦ by
              simp only [List.nil_append, List.flatten_cons, List.mem_append] at he' ⊢; exact .inr he'⟩
    · obtain ⟨hF, ho⟩ := hpre.b0 hb
      refine .inl (keep (fun x hx ↦ hm x fun hN' ↦ by obtain ⟨e, he, hn⟩ := hN x hN'; exact ho e he x hn hx)
        (fun _ ↦ ?_) fun h ↦ absurd h hb)
      rcases hsh with ⟨c, hc, hc', -⟩ | ⟨b, g1, e, g2, c, hc, hc' | ⟨rfl, rfl, rfl, hc'⟩, -, hp⟩
      · rw [hc'] ; rw [hc] at hF; exact fenced_tail hF
      · rw [hc']; rw [hc] at hF; exact fenced_flush hL b hF hp
      · rw [hc']; rw [hc] at hF; exact fenced_tail hF
  · -- a worker's flush: its entries name no tracked byte
    have hNt : ∀ x, N x → ¬ P.Trk x := fun x hN' hx ↦ by
      obtain ⟨e, he, hn⟩ := hN x hN'; exact hpre.bw i (by omega) hi e he x hn hx
    exact .inl (pre_trk hpre (fun x hx ↦ hm x fun h ↦ hNt x h hx)
      (fun x hx ↦ hv 0 x hx (.inr fun h ↦ hNt x h hx)) (hbj 0 (Ne.symm h0)) hE' hg)

end ProverAsm.Threads.Inv.Gen
