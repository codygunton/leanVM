module

public import ProverAsm.Whir.Rec.Commit.EqParts
public import ProverAsm.Whir.Rec.Commit.Vals
public import ProverAsm.Whir.Rec.Kit.Slot

/-!
# A call of `eq_table` of the recursive prover

`eqTable_words`, `eqTable_call`: `eq_table(&mut out, &point)` with `out` in the frame and the point in a held block. The table is a new held block; the pool is ready again.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt DispParts mleDisp mleDisp_it Area)
open ProverX64V3Clmul.Mle.EqTab (EqTabPre EqTabPost EqTableSpec)
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)

set_option linter.unusedSectionVars false

@[expose] public section

/-- `eq_table`. -/
abbrev eqTableL : Label := ProverX64V3Clmul.Field.MultilinearEqTable.entryLabel

end

public section

theorem eqTable_callee : eqTableL ∈ recCallees := callee_mem 2837 (by decide +kernel) (by decide +kernel)

/-- **The `ProverState` across a call that dispatches.** -/
theorem ps_same_disp [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 m m' : MachineData}
    {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {V : BitVec 64 → Prop} (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) blocks ps m0 σ' lines' own m)
    (hSr : Sr + (recFrame + 8) ≤ S) (hs : SameOutside m.dmem m'.dmem fun q ↦ DispatchMem Sr σ' pool wp T { sc with lines := lines' } m q ∨ V q) (hV : ∀ q, InRange ps 288 q → ¬ V q) : OwnSame [(ps, 288)] m.dmem m'.dmem := fun b hb q hq ↦ by
  obtain rfl := List.mem_singleton.mp hb
  refine hs q fun hx ↦ hx.elim (fun hx ↦ ?_) (hV q hq)
  obtain ⟨h1, h2, -⟩ := h.mine H (Nat.le_trans (by decide : 48 ≤ recFrame + 8) (by omega)) (.inr (.inl hq))
  rcases h.disp_back hx with hx | hx | hx
  · have hr := H.rsp
    exact ps_stk H hq (H.stkR.mpr (by have := (h.callee_stk H hSr).mp hx; omega))
  · exact h2 hx
  · exact h1 (h.disp_pool hx)

section
variable [Host] {rt : Runtime} {S Sr Sc : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState}

/-- **The call**, with the three words of the table's `Vec`. -/
theorem eqTable_words (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hspec : ∀ X S σ lines D r, SpecOrAbort (Kraken.label! eqTableL) (EqTabPre rt S Sc σ X lines D r) (EqTabPost rt S σ X lines D r)) (hSr : Sr + (recFrame + 8) ≤ S) (hSc : 160 ≤ Sc)
    (hk : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! eqTableL) (hr : Reaches s0 st)
    {o : Nat} (ho : o + 24 + 48 ≤ recFrame) {z : List E} {p : BitVec 64} {c : Nat} (hb : (p, c) ∈ own) (hc : 24 * z.length ≤ c) (h0 : 0 < z.length) (h59 : z.length < 59)
    (hstk : ProverX64V3Clmul.Mle.EqTab.frameSize + ProverX64V3Clmul.Mle.FillTab.stackFor z.length Sc ≤ Sr) (hz : ProverX64V3Clmul.Mle.EqEval.EsAt st.data.dmem p z)
    (hdi : reg st.data .rdi = fr m0 o) (hsi : reg st.data .rsi = p) (hdx : reg st.data .rdx = BitVec.ofNat 64 z.length) {R : MachineState → Prop} (stop : ∀ st', AllocAbort st' → Reaches st st' → R st')
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (lines'' : Nat → BitVec 64 × Nat) (buf : BitVec 64),
      CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ'' lines'' ((buf, 24 * 2 ^ z.length) :: own) st'.data →
      FrSame m0 recFrame frN [(o, o + 24)] st.data.dmem st'.data.dmem → OwnSame ((a.ps, 288) :: own) st.data.dmem st'.data.dmem → st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      VecHeld [(buf, 24 * 2 ^ z.length)] st'.data.dmem (fr m0 o) (eqTable z).toList → FrWord m0 o (2 ^ z.length) st'.data ∧ FrWord m0 (o + 8) buf.toNat st'.data ∧ FrWord m0 (o + 16) (2 ^ z.length) st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  have h48 : 48 ≤ S := Nat.le_trans (by decide) hS
  obtain ⟨f1, f2, f3, f4⟩ := slot_region H hAr hk (by decide) hSr (o := o) (k := 24) ho
  have hbl := hk.la.2.2 _ (hk.own.live _ hb)
  have hbw : p.toNat + c ≤ 2 ^ 64 := hbl.2.1
  have hsub : ∀ q, InRange p (24 * z.length) q → InRange p c q := fun q hq ↦ by unfold InRange at hq ⊢; omega
  have hL : Lent S Sr a.ps own m0 st.data [(fr m0 o, 24), (p, 24 * z.length)] := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨f1, fun q hq ↦ ⟨(f4 q hq).2.2.2.2.1, (f4 q hq).1⟩⟩
    · exact ⟨show p.toNat + 24 * z.length ≤ 2 ^ 64 by omega, fun q hq ↦ ⟨.inr (.inr ⟨_, hb, hsub q hq⟩), fun hx ↦ hk.own_stk H hb (hsub q hq) (stk_ret H (hk.callee_ret H (by omega) hSr hx))⟩⟩
  have hap : Apart (fr m0 o) 24 p (24 * z.length) :=
    Fragment.apart_of_disjoint (by decide) (by omega) f1 (show p.toNat + 24 * z.length ≤ 2 ^ 64 by omega) fun q h1 h2 ↦ (f4 q h1).2.2.2.1 ⟨_, hb, hsub q h2⟩
  have hpos : ∀ r ∈ [(fr m0 o, 24), (p, 24 * z.length)], 0 < r.2 := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · show 0 < 24; decide
    · show 0 < 24 * z.length; omega
  obtain ⟨hP, htabs⟩ := eqDisp_parts hE hI htb hk hSr hL hpos (List.pairwise_pair.mpr hap)
  obtain ⟨X, hX⟩ : ∃ X, X = mleDisp T pool wp cell { sc with lines := lines' } σ'.thr := ⟨_, rfl⟩
  have hcs := eqTabs_consts hP (fun t ht ↦ List.mem_append_left _ (List.mem_append_left _ ht)) htabs
  have hP' : DispParts rt Sr σ' T pool wp cell { sc with lines := lines' } ([(fr m0 o, 24), (p, 24 * z.length)] ++ [(Scratches.tbs { sc with lines := lines' } 0 + addrOf inTaskDtpoffLabel, 1)]) eqRo
      (eqRo ++ [(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8)]) st.data := by
    rw [show Scratches.tbs { sc with lines := lines' } 0 = tb from htb]
    exact hP
  have aOut := ProverX64V3Clmul.Mle.PackedEq.area_of_arg hP' (r := (fr m0 o, 24)) (by simp) (by show 0 < 24; decide) le_rfl f2
  have aIn := ProverX64V3Clmul.Mle.PackedEq.area_of_arg hP' (r := (p, 24 * z.length)) (by simp) (by show 0 < 24 * z.length; omega) le_rfl fun i hi ↦ hbl.1 i (by omega)
  have hdisp := hP'.dispAt
  rw [← hX] at hcs aOut aIn hdisp
  have hXT0 : X.T = T := by rw [hX]; rfl
  have hpre : EqTabPre rt Sr Sc σ' X lines' (fun q ↦ X.W lines' st.data.dmem q) z st.data := {
    rt := hk.rtPre H (by omega) hSr
    df := hk.df
    rsp16 := (hk.rule H (by decide) (by omega)).1
    hS := hstk
    hSc := hSc
    len := h59
    rdx := hdx
    rAt := by rw [hsi]; exact hz
    rA := by rw [hsi]; exact aIn
    out := by rw [hdi]; exact aOut
    apOut := by rw [hdi, hsi]; exact .inl hap
    one := hcs.1
    oneA := hcs.2.1
    s32 := hcs.2.2.1
    s32Al := hcs.2.2.2.1
    s32A := hcs.2.2.2.2.1
    s16 := hcs.2.2.2.2.2.1
    s16Al := hcs.2.2.2.2.2.2.1
    s16A := hcs.2.2.2.2.2.2.2
    disp := hdisp
    dW := fun _ h ↦ h
    stack := hX ▸ hP'.stack
    there := fun hT ↦ hX ▸ hP'.there (by rw [← hXT0]; exact hT) }
  refine call_step (hspec X Sr σ' lines' (fun q ↦ X.W lines' st.data.dmem q) z) hpc hpre hr (fun st2 hpc2 hsp2 hq hr2 ↦ ?_) fun st2 hr2 ha ↦ stop st2 ha hr2
  obtain ⟨hsv, hdf, -, σ'', buf, hfr, w0, w8, w16, hval, hbuf0, hbuf8, hlive, hsrc, hkeep, lines'', hD, hln, hlb, hsi, hnl⟩ := hq
  rw [hdi] at hfr w0 w8 w16
  have hXT := hXT0
  have hXit : X.it = tb + addrOf inTaskDtpoffLabel := by rw [hX, mleDisp_it]; exact congrArg (· + addrOf inTaskDtpoffLabel) htb
  have hN0 : 0 < 24 * 2 ^ z.length := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have hlines : ∀ i < T, ∀ q, InRange (lineBlock (lines'' i)).1 (lineBlock (lines'' i)).2 q → RtMem σ' T lines' st.data.dmem q := fun i hi q hq ↦ by
    rcases hln i (hXT ▸ hi) q hq with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · rcases h with h | h | ⟨j, hj, h⟩
      · have h1 := (hsi h.1).lines i (hXT ▸ hi) q hq
        have h2 : RtMem σ' T lines' st.data.dmem q ∨ InRegions [] q := by rw [hXT] at h1; exact h1
        exact h2.resolve_right fun ⟨r, hr, _⟩ ↦ absurd hr List.not_mem_nil
      · exact absurd (.inr (.inl h)) (hD.linesApart i (hXT ▸ hi) q hq)
      · exact .inr (.inr ⟨j, hXT ▸ hj, h⟩)
  have hsrc' : ∀ q, InRange buf (24 * 2 ^ z.length) q → σ'.own q ∨ (st.data.dmem.get? q).isNone := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact hsrc i hi
  obtain ⟨hDR, hso⟩ := dispatchRt_new (extra := [(buf, 24 * 2 ^ z.length)]) (W := fun q ↦ InRange (fr m0 o) 24 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) hP (σ' := σ'') (lines' := lines'') (m' := st2.data)
    (fun q hq ↦ hq.elim (fun h ↦ ⟨_, List.mem_append_left _ List.mem_cons_self, h⟩) fun h ↦ ⟨_, List.mem_append_right _ List.mem_cons_self, h⟩)
    (fun q hq ↦ .inr (by rwa [show Scratches.tbs { sc with lines := lines' } 0 = tb from htb] at hq)) hfr
    (fun q hq ↦ hq.imp_right fun h ↦ h.imp .inl fun h ↦ hX ▸ h) (fun q ⟨i, hi, h⟩ ↦ ⟨i, hXT ▸ hi, h⟩)
    (fun b hb hnb ↦ hkeep b hb (hk.la.2.2 b hb).2.2.2.2.1 fun i hi he ↦ hnb (List.mem_map.mpr ⟨i, List.mem_range.mpr (hXT ▸ hi), he.symm⟩)) (hX ▸ hD) (fun hT ↦ by
      have h := hsi (hXT.symm ▸ hT)
      rw [hX] at h
      exact h) hlines (by rw [hXT] at hnl; exact hnl) fun b hb q hq ↦ by
        obtain rfl := List.mem_singleton.mp hb
        exact (hsrc' q hq).imp_right .inl
  have hit : WordAt st2.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 := hXit ▸ hD.pub.inTask
  have hso' : SameOutside st.data.dmem st2.data.dmem fun q ↦ DispatchMem Sr σ' pool wp T { sc with lines := lines' } st.data q ∨ InRange (fr m0 o) 24 q := fun q hq ↦ by
    by_cases ht : InRange (tb + addrOf inTaskDtpoffLabel) 1 q
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists ht
      rw [hit.byte hi, hk.inTask.byte hi]
    · exact hso q fun hx ↦ hx.elim (fun h ↦ hq (.inl h)) fun hx ↦ hx.elim (fun h ↦ hq (.inr h)) ht
  have hnew : (buf, 24 * 2 ^ z.length) ∉ own := fun hb ↦ hk.own_rt hb (inRange_self hN0) ((hsrc' _ (inRange_self hN0)).imp id .inl)
  have hk2 : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ'' lines'' ((buf, 24 * 2 ^ z.length) :: own) st2.data := by
    refine hk.dispatch H (by decide) hSr hDR (fun q hq hm ↦ hsv.2 q (fun h ↦ hq (.inl (hXT ▸ h))) hm) (fun _ hb ↦ absurd hb List.not_mem_nil) hso' (fun q hq ↦ (f4 q hq).2.2.2.2.1) (rsp_back H hk hS hsp2) hdf (fun b hb ↦ ?_)
      (List.nodup_cons.mpr ⟨hnew, own_nodup hk.own hk.la⟩)
    rcases List.mem_cons.mp hb with rfl | hb
    · refine .inr ⟨hlive, fun q hq ↦ .inl ((hsrc' q hq).imp_right .inl), fun hx ↦ ?_⟩
      obtain ⟨i, hi, he⟩ := List.mem_map.mp hx
      have h1 : InRange (lineBlock (lines'' i)).1 (lineBlock (lines'' i)).2 buf := by
        have he : lineBlock (lines'' i) = (buf, 24 * 2 ^ z.length) := he
        rw [he]
        exact inRange_self hN0
      exact hlb i (by rw [hXT]; exact List.mem_range.mp hi) buf h1 (inRange_self hN0)
    · exact .inl ⟨hb, List.not_mem_nil⟩
  have hpw : 2 ^ z.length < 2 ^ 59 := Nat.pow_lt_pow_right (by decide) h59
  refine cont st2 σ'' lines'' buf hk2 (frSame_disp H hAr hk hSr hso' fun o' ho' hw ↦ ?_) (ownSame_cons (ps_same_disp H hk hSr hso' fun q hq hw ↦ (f4 q hw).2.1 hq) (ownSame_disp H hk hSr hso' (fun _ h ↦ h) fun b hb q hq hw ↦ (f4 q hw).2.2.2.1 ⟨b, hb, hq⟩)) hpc2 hsv.1 ?_
    ⟨w0, by unfold FrWord; rw [fr_off]; exact w8, by unfold FrWord; rw [fr_off]; exact w16⟩ hr2
  · obtain ⟨i, hi, he⟩ := slot_of hw
    have hr := H.rsp
    have e1 := H.slot_nat hAr.wrap (F := recFrame) (by omega) ho'
    have e2 := H.slot_nat hAr.wrap (F := recFrame) (by omega) (o := o + i) (by omega)
    rw [he, e2] at e1
    exact ⟨_, List.mem_singleton.mpr rfl, by simp only; omega, by simp only; omega⟩
  · have hlen : (eqTable z).toList.length = 2 ^ z.length := by rw [Array.length_toList, ProverAsm.Mle.eqTable_size]
    refine ⟨buf, ⟨⟨2 ^ z.length, ProverAsm.Bus.X64.usizeAt_of_wordAt w0 (by omega), ProverAsm.Bus.X64.usizeAt_of_wordAt w8 buf.isLt, ?_, ?_, by omega, hbuf0, hbuf8⟩, ?_, eqTable_bytes hval⟩, ?_⟩
    · rw [hlen]
      exact ProverAsm.Bus.X64.usizeAt_of_wordAt w16 (by omega)
    · exact Nat.le_of_eq hlen
    · rw [hlen]
      exact (hk2.la.2.2 _ (hk2.own.live _ List.mem_cons_self)).2.1
    · rw [hlen]
      exact .inr ⟨_, List.mem_cons_self, rfl, le_rfl⟩

/-- The same without the words. -/
theorem eqTable_call (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hspec : ∀ X S σ lines D r, SpecOrAbort (Kraken.label! eqTableL) (EqTabPre rt S Sc σ X lines D r) (EqTabPost rt S σ X lines D r)) (hSr : Sr + (recFrame + 8) ≤ S) (hSc : 160 ≤ Sc)
    (hk : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! eqTableL) (hr : Reaches s0 st)
    {o : Nat} (ho : o + 24 + 48 ≤ recFrame) {z : List E} {p : BitVec 64} {c : Nat} (hb : (p, c) ∈ own) (hc : 24 * z.length ≤ c) (h0 : 0 < z.length) (h59 : z.length < 59)
    (hstk : ProverX64V3Clmul.Mle.EqTab.frameSize + ProverX64V3Clmul.Mle.FillTab.stackFor z.length Sc ≤ Sr) (hz : ProverX64V3Clmul.Mle.EqEval.EsAt st.data.dmem p z)
    (hdi : reg st.data .rdi = fr m0 o) (hsi : reg st.data .rsi = p) (hdx : reg st.data .rdx = BitVec.ofNat 64 z.length) {R : MachineState → Prop} (stop : ∀ st', AllocAbort st' → Reaches st st' → R st')
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (lines'' : Nat → BitVec 64 × Nat) (buf : BitVec 64),
      CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ'' lines'' ((buf, 24 * 2 ^ z.length) :: own) st'.data →
      FrSame m0 recFrame frN [(o, o + 24)] st.data.dmem st'.data.dmem → OwnSame ((a.ps, 288) :: own) st.data.dmem st'.data.dmem → st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      VecHeld [(buf, 24 * 2 ^ z.length)] st'.data.dmem (fr m0 o) (eqTable z).toList → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  eqTable_words hE hI htb hspec hSr hSc hk hpc hr ho hb hc h0 h59 hstk hz hdi hsi hdx stop fun st' σ'' l buf h1 h2 h3 h4 h5 h6 _ h7 ↦ cont st' σ'' l buf h1 h2 h3 h4 h5 h6 h7

end

end

end ProverAsm.Whir.Rec.Commit
