module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.StepsV
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Cert

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s `put`: `spread`

- `put_s3`: a cell not written, `put` is `s3`, then `spread` if the cell was linked;
- `linked_next`: from `linked`, not linked: `exit`; linked: `Segment::spread` (`SpreadSpec`) with
  the value's copy at `192(%rsp)`, then `afterSpread`; or a stop entry in `spread`;
- `afterSpread_exit`: to `exit`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH RcIns rc_frame inLim_of sub8_add
  nw_sub apart_sub')
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (PCtx PPre pctx Gh Stepped WP s2 s3 cx base_rs
  regions_rs cut_rsp cut_word slot_frame stepped_call hframe)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (own_false own_true1 own_true2 setSlot_g
  setSlot_ownR s1_slot s1_seg_own put_s3 wordAt_of_bytes toBitVec_eq_ofNat word_eq load_word
  cellAt_written linked_eval events_block stepped_withQ stepped_same blocks_out out_pgt
  stepped_setSlot)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Execute (CellState)
open ProverAsm.Model.Hints (GPow)

public section


variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx}


/-- **After `spread`**: to `exit`. -/
theorem afterSpread_exit (hR : ρ.Ok) (hI : HIn ρ (pctx X)) (hp : Placed code k) (H : PPre X) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.m 8 (Out (pctx X)) (Hn X) afterSpread (BX X) g st) :
    Eventually ρ.tr (AtB k X exit (BX X)) st := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  refine At2.walkE hR hp hA (Arith.Put.cut0 hR hI rfl hA.p.1 _) wS ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hsame : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p := fun p ↦
    hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim ok_SX.1) p fun ⟨_, hq, _⟩ ↦ by cases hq
  have hv : GOk [] [] (afterSpread.envAt k g st.data) (gOf [] (afterSpread.envAt k g st.data)) :=
    fun _ _ ↦ rfl
  have hg' := Gh.of_gok hg hv (keys_ok (ks := []) rfl (by decide))
  exact .done _ ⟨_, hA.next (B := exit) (σ := []) (p := 2) (lim := []) hm hpc ok_SX.1
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (bounds_ok H.mid.align (by
      rw [(base_rs (k := k) (B := exit) (rest := []) rfl).1]; exact hg'.base))
    (hcov_of (B := exit) (rest := []) rfl hg hv hA.wf ok_SX.2
      fun q hq ↦ .inl (by rwa [List.append_nil] at hq))
    ⟨hg', hm.df.trans hdf, stepped_same hst hsame⟩⟩

/-- **The old state's test**: not linked, `put` done (`exit`); linked, `spread`, then
`afterSpread`; or a stop entry in `spread`. -/
theorem linked_next (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ (pctx X)) (hp : Placed code k) (hSp : SpreadE ρ X.c.rt X.c.S) (H : PPre X)
    (htLt : X.t < 2 ^ 32) (hcell : X.t < 2 ^ 28) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) (Hn X) linked (BL X) g st) :
    Eventually ρ.tr
      (fun st' ↦ AtB k X afterSpread (BX X) st' ∨ AtB k X exit (BX X) st' ∨ ρ.Stp st') st := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  obtain ⟨-, -, -, -, hnw, h48⟩ := id hst
  set E := linked.envAt k g st.data with hE
  have hreg := regions_rs (k := k) (B := linked) (rest := []) rfl (g := g) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have h0 : E.regions[0]? = some (X.c.R - 8#64, 2808) := by rw [hreg]; rfl
  have h1 : E.regions[1]? = some (X.c.sa, 272) := by rw [hreg]; rfl
  have hnwF : NoWrap (X.c.R - 8#64) 2808 := hA.wf.noWrap 0 _ _ h0
  have hrsp : rspOf st.data = X.c.R := cut_rsp (B := linked) (rest := []) rfl rfl hA hg
  have hput := put_s3 hnw
  have hown3 : (s3 X).seg.own = X.s.seg.own := by
    have e2 : (s2 X).seg.own = X.s.seg.own := by unfold s2; rw [setSlot_ownR]; exact s1_seg_own
    unfold s3; split
    · exact e2
    · exact e2
  have eL := linked_eval (E := E) (cs := (cx X).state) h48
  refine At2.walkE hR hp hA (Arith.Put.cut0 hR hI rfl hA.p.1 _) wL ⟨rfl, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · -- linked: `spread`
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 := hc.1
    dsimp only at c1
    rw [eL] at c1
    have hlk : (cx X).state = .linked := by simpa using c1
    obtain ⟨-, hlim, hcovC, hrsp1, hrdi, hrsi, hrdx⟩ := ok_LS
    have hr1 : rspOf st1.data = X.c.R - 8#64 := by
      show st1.data.regs.get64 .rsp = _
      rw [hm.regs .rsp _ hrsp1]
      show E.base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq h0]
      exact BitVec.add_zero _
    have hrdi1 : reg st1.data .rdi = X.c.sa := by
      show st1.data.regs.get64 .rdi = _
      rw [hm.regs .rdi _ hrdi]
      show E.base 1 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq h1]
      exact BitVec.add_zero _
    have hrdx1 : reg st1.data .rdx = X.c.R + 192#64 := by
      show st1.data.regs.get64 .rdx = _
      rw [hm.regs .rdx _ hrdx]
      show E.base 0 + BitVec.ofInt 64 200 = _
      rw [Env.base_eq h0, show BitVec.ofInt 64 200 = BitVec.ofNat 64 200 from rfl,
        sub8_add _ 200 (by decide)]
    have hu32 : u32Arg st1.data .rsi = X.t := by
      have e : reg st1.data .rsi = BitVec.ofNat 64 X.t :=
        (hm.regs .rsi _ hrsi).trans (tLo_eval hg.t htLt)
      unfold u32Arg
      rw [e, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_mod_of_dvd _ (show 2 ^ 32 ∣ 2 ^ 64 from Nat.pow_dvd_pow 2 (by decide)),
        Nat.mod_eq_of_lt htLt]
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hw1 := hm.sameOutside_within hA.wf hlim
    have hYs : ∀ p, InLim E Arith.Put.limCall p →
        InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p ∧ WP X bFr p := by
      rintro p ⟨q, hq, b, sz, hb, hb1, hb2⟩
      simp only [Arith.Put.limCall, List.mem_singleton] at hq
      subst hq
      rw [h0] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at hb1 hb2
      have hs' : InRange (X.c.R - 8#64) 8 p := by
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwF; omega)]; omega
      exact ⟨slot_frame H hs', .inr (.inl hs')⟩
    -- The value's copy at `192(%rsp)`, kept by the walk to the call.
    have hcopy : ∀ {o x : Nat}, 200 ≤ o → o + 8 ≤ 224 → (⟨0, o, 8, .var x⟩ : Write) ∈ linked.words →
        ∀ {w : Nat}, ((Sym.var x).eval E).toNat = w →
        WordAt st1.data.dmem (X.c.R + BitVec.ofNat 64 (o - 8)) 8 w := by
      intro o x ho1 ho2 hmem w hx
      have hW := cut_word hA hmem hx (by rw [← hx]; exact BitVec.isLt _)
      rw [Env.base_eq h0, sub8_add _ o (by omega)] at hW
      refine wAgree hW (AgreeAt.of_inRange fun p hp ↦ hw1 p ?_)
      rintro ⟨q, hq, b, sz, hb, hb1, hb2⟩
      simp only [Arith.Put.limCall, List.mem_singleton] at hq
      subst hq
      rw [h0] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at hb1 hb2
      have hf : NoWrap (X.c.R + BitVec.ofNat 64 (o - 8)) 8 ∧
          (X.c.R + BitVec.ofNat 64 (o - 8)).toNat = X.c.R.toNat - 8 + o :=
        ⟨(FrameAddress.frame_sub (hframe H) (j := o) (n := 8) (by omega) (by
          simp only [frameRegBytes]; omega) (by decide)).1,
          (FrameAddress.frame_sub (hframe H) (j := o) (n := 8) (by omega) (by
          simp only [frameRegBytes]; omega) (by decide)).2.1⟩
      rw [ProverX64V3Clmul.Runtime.inRange_iff hf.1, hf.2] at hp
      rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by
        have := H.on.rt.1.1; rw [H.mid.rsp] at this; omega)] at hb1 hb2
      omega
    have hwe : WordE st1.data.dmem (X.c.R + 192#64) X.v :=
      ⟨hcopy (o := 200) (x := 30) (by decide) (by decide) (by simp [linked, mkCut, frameWords])
        (by rw [show (Sym.var 30).eval E = g 30 from rfl, hg.v0]; rfl),
        by
          have := hcopy (o := 208) (x := 31) (by decide) (by decide)
            (by simp [linked, mkCut, frameWords]) (w := X.v.c1.lane.toNat)
            (by rw [show (Sym.var 31).eval E = g 31 from rfl, hg.v1]; rfl)
          rw [show X.c.R + 192#64 + 8#64 = X.c.R + BitVec.ofNat 64 (208 - 8) by
            rw [BitVec.add_assoc]; rfl]
          exact this,
        by
          have := hcopy (o := 216) (x := 32) (by decide) (by decide)
            (by simp [linked, mkCut, frameWords, lane2W]) (w := X.v.c2.lane.toNat)
            (by rw [show (Sym.var 32).eval E = g 32 from rfl, hg.v2]; rfl)
          rw [show X.c.R + 192#64 + 16#64 = X.c.R + BitVec.ofNat 64 (216 - 8) by
            rw [BitVec.add_assoc]; rfl]
          exact this⟩
    have hst' : Stepped X bFr (s3 X) (fun _ ↦ True) st.data := by
      obtain ⟨σ2, h2, tb2, hs, -⟩ := hst
      exact ⟨σ2, h2, tb2, hs, trivial⟩
    obtain ⟨σ0, h02, tb0, hs0, -⟩ := hst'
    obtain ⟨σ2, h2, tb2, he0, hFr, hPc, hpost⟩ := stepped_call hF hI (Q := fun h ↦ h = h02) H (frIn H) ⟨σ0, h02, tb0, hs0, rfl⟩ hrsp hA.kept hdf hown3 hr1
      (hm.df.trans hdf) hk1 hw1 hYs
    have hmap0 : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
        ∀ i < n, (X.m.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
      intro r b n hb i hi
      rw [hreg] at hb
      have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp hb).1
      match r, hr2 with
      | 0, _ =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact H.frame.mapped i hi
      | 1, _ =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact H.on.held.mapped _ List.mem_cons_self i hi
    have hnwS : NoWrap X.c.sa 272 := hA.wf.noWrap 1 _ _ h1
    refine Eventually.bindR (At2.callSR hA (Stp := ρ.Stp) (B := afterSpread) (σ := []) (res := [])
      (resM := []) (p := 2) (cp := []) (H' := Hn X) (P' := BX X) (Rc := RcIns E (pctx X))
      (Pc := fun m ↦ (SegCallPre X.c.rt X.c.S σ2 (reg m .rdi) h2 (s3 X) X.c.pg X.c.pgt X.c.ga
        X.c.n X.c.gh tb2 m ∧ SpreadArgs σ2 m X.c.S (reg m .rdi) X.c.ga X.c.pgt X.c.n X.c.pg h2
          (s3 X) X.c.gh tb2 X.v) ∧ SegIn ρ X.c.S (reg m .rdi) h2 (s3 X) X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh m ∧
          Reads ρ (InRange (reg m .rdx) 24) ∧ Room ρ (s3 X) 1 1)
      (Qc := fun m m' ↦ SegCallPost X.c.rt X.c.S σ2 (reg m .rdi) h2 (s3 X) X.c.pg X.c.pgt
        X.c.ga X.c.n X.c.gh tb2 ((s3 X).spread (u32Arg m .rsi) X.v) (fun _ ↦ False)
        (fun _ _ ↦ True) m m') hm hpc
      (fun m hm' ↦ hSp σ2 h2 (s3 X) X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2 X.v m hm')
      (by
        have hfs := FrameAddress.frame_sub (hframe H) (j := 200) (n := 24) (by decide) (by decide) (by decide)
        rw [hrdi1]
        refine ⟨⟨hPc, .of_frame (j := 200) hFr hPc hr1 (by decide) (by decide)
          (by rw [hrdx1, sub8_add _ 200 (by decide)]) (by rw [hrdx1]; exact hwe)
          (ownPaged_of_own (ownPaged_of_own H.mid.ownPaged H.mid.own) hown3)⟩,
          by rw [he0]; exact hI.segIn hr1 (Arith.Put.s3_ranges X).1 (Arith.Put.s3_ranges X).reads hs0.g hs0.empty, fun d q hq ↦ ?_, Arith.Put.s3_room hI.room hcell hnw⟩
        rw [hrdx1] at hq
        exact (hR.stk d q (hI.frame q (hfs.2.2 q hq))).1)
      rfl ok_LS.1 ?_) ?_
    · intro st2 hq
      rw [hrdi1, hu32] at hq
      obtain ⟨hsv, hdf2, ⟨σ3, h3, tb3, hs3, -⟩, hchg⟩ := hpost hq
      have hv : GOk [] (exOf [] []) E (gC [] [] [] E st2.data) := gC_gok _ _ _ _ _
      have hg'' : Gh X (gC [] [] [] E st2.data) :=
        Gh.of_gok hg hv (keys_ok (ks := []) rfl (by decide))
      have chg : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
          InLim E Arith.Put.climSeg a ∨ Out (pctx X) a ∨ Unm X.m a := by
        intro a hne
        rcases hchg a hne with h | h | h
        · have h' : InRange X.c.sa 272 a := h
          rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS] at h'
          exact .inl (inLim_of h1 (by omega) (by omega))
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      have hput' : X.s.put X.t X.v = (s3 X).spread X.t X.v := by rw [hput]; simp only [hlk, ↓reduceIte]
      refine ⟨⟨rc_frame hA rfl hmap0 chg, fun a h ↦ h.out, fun r b n hb i hi ↦ RcIns.apart hb hi,
          hsv.2, fun r hr ↦ hsv.1 r hr⟩, (fun _ h ↦ by cases h), fresh2_none (by decide),
        (fun q hq ↦ by cases hq),
        bounds_ok H.mid.align (by
          rw [(base_rs (k := k) (B := afterSpread) (rest := []) rfl).1]; exact hg''.base),
        fun a ha ↦ (hcov_of (A := linked) (B := afterSpread) (rest := []) rfl hg hv hA.wf
          (lim := Arith.Put.limCall ++ Arith.Put.climSeg) hcovC
          (fun q hq ↦ .inl (by simpa only [List.append_assoc] using hq)) a
          (by rwa [List.append_assoc] at ha)).elim .inl (fun h ↦ .inr (.inl h)),
        hg'', hdf2, σ3, h3, tb3, by rw [hput']; exact hs3, trivial⟩
    · intro st2 h2
      exact h2.elim (fun h ↦ .done _ (.inl ⟨_, h⟩)) (fun h ↦ .done _ (.inr (.inr h)))
  · -- not linked: `put` done
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 := hc.1
    dsimp only at c1
    rw [eL] at c1
    have hnl : ¬ (cx X).state = .linked := by simpa using c1
    have hsame : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p := fun p ↦
      hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim ok_LX.1) p
        fun ⟨_, hq, _⟩ ↦ by cases hq
    have hv : GOk [] [] E (gOf [] E) := fun _ _ ↦ rfl
    have hg' : Gh X (gOf [] E) := Gh.of_gok hg hv (keys_ok (ks := []) rfl (by decide))
    refine .done _ (.inr (.inl ⟨_, hA.next (B := exit) (σ := []) (p := 2) (lim := []) hm hpc
      ok_LX.1 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (bounds_ok H.mid.align (by
        rw [(base_rs (k := k) (B := exit) (rest := []) rfl).1]; exact hg'.base))
      (hcov_of (B := exit) (rest := []) rfl hg hv hA.wf ok_LX.2
        fun q hq ↦ .inl (by rwa [List.append_nil] at hq))
      ⟨hg', hm.df.trans hdf, ?_⟩⟩))
    rw [hput]
    simp only [hnl, ↓reduceIte]
    exact stepped_withQ (stepped_same hst hsame) fun _ _ ↦ trivial

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put
