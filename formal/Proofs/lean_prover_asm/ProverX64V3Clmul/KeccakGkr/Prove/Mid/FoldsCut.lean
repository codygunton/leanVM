module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FoldsSite
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SeamsKeep
import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueZero
import ProverAsm.Runtime.EndState

/-!
# `Witness::prove` after the `BitFold`s' dispatch (`883`): the cut (x86-64)

`FoldsEnd.cut`: the dispatch's end is the seam `c883` with `P883`: the groups and the weights as at the head, the `BitFold`s, and the run with their
blocks.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- A word of `c883`: one of the head's, in the frame off the site's slots or in a region past it, or `IN_TASK`'s address in its slot. -/
def foldWordOk (w : Write) : Bool :=
  (decide (w ∈ c746.words) && (decide (w.r = 0 ∧ 16 ≤ w.off ∧ w.off + w.n ≤ 2016 ∧ (w.off + w.n ≤ 48 ∨ 56 ≤ w.off) ∧ (w.off + w.n ≤ 64 ∨ 76 ≤ w.off)) ||
    (decide (w.r ≠ 0) && match c746.rs[w.r]? with
      | some p => decide (w.off + w.n ≤ p.2)
      | none => false))) || decide (w = ⟨0, 48, 8, .var 112⟩)

end

public section

theorem words883_ok : c883.words.all foldWordOk = true := by decide +kernel

theorem labels746_ok : (c746.labels.all fun p ↦ decide (c746.labels.lookup p.1 = some p.2)) = true := by decide +kernel

variable [Host] {k : Nat} {c : Call} {g : Nat → BitVec 64}

/-- **The cut after the `BitFold`s' dispatch.** -/
theorem FoldsEnd.cut (he : Entry c) {st0 : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c746 (P746 c) g st0 (rtRel (RelC c)))
    {lines lines' : Nat → BitVec 64 × Nat} {σc σ' : RtState} (hr : RunAt c lines (blk731 c g) (sp1 c) σc st0.data) {tn : Nat → BitVec 64 × BitVec 64}
    {st : MachineState} (E : FoldsEnd k c g st0 lines σc lines' σ' tn st) : At2 k c.m0 2008 (Out c) NoH c883 (P883 c) g st (rtRel (RelC c)) := by
  have hP := hA.p
  have h702 := hP.p.p.p
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  have hap := hP.p.p.run.2.2
  have hv : ∀ o < 2016, (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o := fun o ho ↦ toNat_add_ofNat _ _ (by omega)
  have hfr : ∀ i, 16 ≤ i → i < 2016 → (i < 48 ∨ 56 ≤ i) → (i < 64 ∨ 76 ≤ i) →
      st.data.dmem.get? (c.base + BitVec.ofNat 64 i) = st0.data.dmem.get? (c.base + BitVec.ofNat 64 i) := fun i h1 h2 h3 h4 ↦ by
    have hst := he.frame_stack (i := i) h2
    refine E.same _ fun hx ↦ ?_
    have hno := off_disp (K := kitK1) hr (hr.stackX _ (.inl hst)) (KeccakGkr.Frame.not_own he.rt hr.frame (fun _ hp ↦ (he.oldLine_off hp).1) hst)
      (hr.stackMapped he hst) (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hv i h2]; omega) (fun s hs ↦ by
        have e' : s = (48, 8, .it) ∨ s = (64, 8, .lock) ∨ s = (72, 4, .zero) := by simpa [kitK1] using hs
        rcases e' with rfl | rfl | rfl
        · change ¬ InRange (c.base + BitVec.ofNat 64 48) 8 _
          rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hv _ (by decide)]; omega), hv _ (by decide), hv i h2]; omega
        · change ¬ InRange (c.base + BitVec.ofNat 64 64) 8 _
          rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hv _ (by decide)]; omega), hv _ (by decide), hv i h2]; omega
        · change ¬ InRange (c.base + BitVec.ofNat 64 72) 4 _
          rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hv _ (by decide)]; omega), hv _ (by decide), hv i h2]; omega)
      (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hv i h2]; omega)
    rcases hx with hx | hx | hx
    · exact hno (.inl hx)
    · obtain ⟨b, hb, hin⟩ := buf_blk hP hx
      exact he.block_not_stack hr (List.mem_append_right _ hb) hin hst
    · exact hno (.inr hx)
  have hbl : AgreeBl (blk702 c g) st0.data.dmem st.data.dmem := fun b hb i hi ↦ by
    have hb' : b ∈ blk731 c g := List.mem_append_left _ hb
    have hin := inRange_of_lt b.1 hi
    have hno := (jobByte_block (K := kitK1) he slotsIn1 hr hb' hin).disp
    refine E.same _ fun hx ↦ ?_
    rcases hx with hx | hx | hx
    · exact hno (.inl hx)
    · obtain ⟨b2, hb2, hin2⟩ := buf_blk hP hx
      exact ProverX64V3Clmul.Runtime.not_inRange_of_apart ((List.pairwise_append.mp hap).2.2 b hb b2 hb2) (hr.blockNw hb')
        (hr.blockNw (List.mem_append_right _ hb2)) hin2 hin
    · exact hno (.inr hx)
  have hdf := E.away.df
  have hmu : AgreeOn st0.data.dmem st.data.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length) := fun i hi ↦ by
    rw [show (firstM c).mu.length = 16 from muM_length he] at hi
    rw [ofNat_fr, add_add_ofNat]
    exact hfr _ (by omega) (by omega) (.inr (by omega)) (.inr (by omega))
  have hrun := E.away.run
  have h702' : P702 c g st.data := h702.keep hbl hmu hdf ⟨⟨lines', σ', hrun.mono fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)⟩,
    h702.run.2.1, h702.run.2.2⟩
  have hla := hrun.frame.rtAt.2.1
  -- A block of the head's run is none of the new ones.
  have hcross : ∀ a ∈ blk731 c g, ∀ b ∈ foldsNb c tn, Apart a.1 a.2 b.1 b.2 := fun a ha b hb ↦ by
    refine live_apart hla.2.1 a (hrun.blocks a (List.mem_append_right _ ha)).1 b (hrun.blocks b (List.mem_append_left _ hb)).1 fun e ↦ ?_
    subst e
    have hq : InRange a.1 a.2 a.1 := by unfold InRange; rw [BitVec.sub_self]; exact hP.p.p.run.2.1 a ha
    obtain ⟨ho, hm⟩ := hr.block_off ha hq
    rcases ((E.new.new a hb).2 a.1 hq).1 with h | h | ⟨i, hi, h⟩
    · exact ho h
    · exact not_isNone_of_isSome hm h
    · exact (hr.blOff a ha a.1 hq).1 (Disp.shared_iff.mpr (.inr ⟨i, hi, h⟩))
  have hmid : MidRun c (blk731 c g ++ foldsNb c tn) st.data := by
    refine ⟨⟨lines', σ', hrun.mono fun b hb ↦ ?_⟩, fun b hb ↦ ?_, List.pairwise_append.mpr ⟨hap, E.new.apart, hcross⟩⟩
    · exact (List.mem_append.mp hb).elim (List.mem_append_right _) (List.mem_append_left _)
    · exact (List.mem_append.mp hb).elim (hP.p.p.run.2.1 b) (E.new.pos b)
  have hb0 : (c746.envAt k g st0.data).regions[0]? = some (c.base, 2016) := region0 hA rfl
  have h48 := E.slot
  have hP883 : P883 c g st.data := {
    k := h702'.k
    cw := h702'.cw
    cwLen := h702'.cwLen
    bw := h702'.bw
    bwLen := h702'.bwLen
    bws := h702'.bws
    slots0 := h702'.slots0
    slots1 := h702'.slots1
    groups := h702'.groups
    groupsLen := h702'.groupsLen
    tls := ⟨hP.it, hP.p.tb⟩
    folds := by
      refine ⟨(List.range (nG c)).map tn, by simp, hP.p.p.cap, hP.p.p.nw, fun i h h' ↦ ?_, ?_⟩
      · have := E.new.fold i h
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some] at this
        rwa [List.getElem_map, List.getElem_range]
      · rw [foldsNb_zip]
        exact hmid }
  have hregs : (c883.envAt k g st.data).regions = (c746.envAt k g st0.data).regions := rfl
  have hbase : ∀ r, (c883.envAt k g st.data).base r = (c746.envAt k g st0.data).base r := fun r ↦ by unfold Env.base; rw [hregs]
  have hbase0 : (c746.envAt k g st0.data).base 0 = c.base := Env.base_eq hb0
  have hreg : ∀ {p}, InRegs (c746.envAt k g st0.data) p → ¬ Out c p ∧ (c.m0.dmem.get? p).isSome := fun hp ↦ regByte he hA ⟨rfl, rfl⟩ hp
  have hmap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c746.envAt k g st0.data).regions[r]? = some (b, n) → Mapped st.data.dmem b n :=
    fun r b n hrb i hi ↦ by
      obtain ⟨hno, hm⟩ := hreg ⟨r, b, n, hrb, inRange_of_lt b hi⟩
      refine E.kept _ (fun hx ↦ ?_) (hA.wf.mapped r b n hrb i hi)
      have h3 : c.σ.own (b + BitVec.ofNat 64 i) ∨ Unm c.m0 (b + BitVec.ofNat 64 i) ∨ oldLine c (b + BitVec.ofNat 64 i) := by
        rcases hx with hx | hx | ⟨w, hw, hx⟩
        · exact hr.born (.inl hx)
        · exact hr.born (.inr hx)
        · exact hr.linesFrom w hw _ hx
      exact (born3_out h3).elim hno (not_unm_of_isSome hm)
  have hvals : ∀ w ∈ c746.words, w.v.eval (c883.envAt k g st.data) = w.v.eval (c746.envAt k g st0.data) := fun w hw ↦ by
    have hg : ∀ w ∈ c746.words, w.v.ghostOff (fun _ ↦ false) = true := by decide +kernel
    have hvars : ∀ i, (fun _ ↦ false : Nat → Bool) i = false → (c883.envAt k g st.data).vars i = (c746.envAt k g st0.data).vars i := fun _ _ ↦ rfl
    exact Sym.eval_ghostOff hvars hregs w.v (hg w hw)
  refine Away.enter he E.away (B := c883) E.pc rfl rfl rfl rfl (fun p hp ↦ of_decide_eq_true (List.all_eq_true.mp labels746_ok p hp)) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) rfl rfl rfl (by decide) (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
    (bound_frame (B := c883) (d := st.data) he hA rfl rfl rfl) hmap hP883
  · have hptr : ∀ o : Nat, (Sym.ptr 0 o).eval (c883.envAt k g st.data) = c.base + BitVec.ofNat 64 o := fun o ↦ by
      show (c883.envAt k g st.data).base 0 + BitVec.ofInt 64 o = _
      rw [hbase, hbase0, BitVec.ofInt_natCast]
    have hp : p = (.rsp, .ptr 0 16) ∨ p = (.r13, .var 112) ∨ p = (.r14, .var 102) ∨ p = (.r15, .ptr 0 104) ∨ p = (.rbp, .var 105) := by simpa [c883, base] using hp
    have h14 : reg st0.data .r14 = g 102 := hA.m.regs .r14 (.var 102) rfl
    have hR := fun r (hr : r ∈ kitK1.outRegs) ↦ E.regs r hr
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact E.rsp.trans (hptr 16).symm
    · exact (hR (.r13, .it) (by simp [kitK1])).trans hP.it.symm
    · exact (hR (.r14, .kept .r14) (by simp [kitK1])).trans h14
    · exact (hR (.r15, .lea 104) (by simp [kitK1])).trans (hptr 104).symm
    · have h16 := At2.wordAt0 hA hb0 (o := 16) (v := .var 105) (by decide)
      refine (hR (.rbp, .word 16) (by simp [kitK1])).trans ?_
      show BitVec.ofNat 64 (wordOf st0.data.dmem (c.base + BitVec.ofNat 64 16) 8) = _
      rw [h16.2]
      exact toNat_ofNat_eq (g 105)
  · have hok := List.all_eq_true.mp words883_ok w hw
    unfold foldWordOk at hok
    rcases Bool.or_eq_true_iff.mp hok with hok | hok
    · obtain ⟨h1, hok⟩ := Bool.and_eq_true_iff.mp hok
      have h1 := of_decide_eq_true h1
      have hkn := hA.m.known w h1 i hi
      rw [hbase, hvals w h1]
      refine Eq.trans ?_ hkn
      rcases Bool.or_eq_true_iff.mp hok with hok | hok
      · obtain ⟨h0, o1, o2, o3, o4⟩ := of_decide_eq_true hok
        rw [h0, hbase0]
        exact hfr _ (by omega) (by omega) (by omega) (by omega)
      · obtain ⟨h0, h4⟩ := Bool.and_eq_true_iff.mp hok
        have h0 := of_decide_eq_true h0
        split at h4
        swap
        · cases h4
        next p hrp =>
        have h4 := of_decide_eq_true h4
        have hrb : (c746.envAt k g st0.data).regions[w.r]? = some (g p.1, p.2) := by
          show (c746.regions g)[w.r]? = _
          rw [Cut.regions_get, hrp]
          rfl
        rw [show (c746.envAt k g st0.data).base w.r = g p.1 from Env.base_eq hrb]
        have hin : InRange (g p.1) p.2 (g p.1 + BitVec.ofNat 64 (w.off + i)) := inRange_of_lt _ (by omega)
        obtain ⟨hno, hm⟩ := hreg ⟨w.r, _, _, hrb, hin⟩
        refine E.away.same _ fun hx ↦ ?_
        rcases hx with (hx | hx) | hx | hx
        · exact hx
        · have hap := hA.wf.disjointOf 0 w.r c.base (g p.1) 2016 p.2 (show 0 ∉ c746.ro by decide) (Ne.symm h0) hb0 hrb
          exact ProverX64V3Clmul.Runtime.not_inRange_of_apart hap (hA.wf.noWrap 0 _ _ hb0) (hA.wf.noWrap w.r _ _ hrb) hin
            (Nat.lt_of_lt_of_le hx (by decide))
        · exact hno hx
        · exact not_unm_of_isSome hm hx
    · obtain rfl := of_decide_eq_true hok
      rw [hbase, hbase0]
      show st.data.dmem.get? (c.base + BitVec.ofNat 64 (48 + i)) = some (Sym.byteOf (g 112) i)
      have hi : i < 8 := hi
      rw [← add_add_ofNat, hP.it]
      exact ProverX64V3Clmul.BitFold.bytes_of_wordAt h48 i hi

end

#guard_axioms FoldsEnd.cut

end ProverX64V3Clmul.KeccakGkr.Prove
