module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.StepsC
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Cert
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Bump

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s `put`: the event's room

`stored_next`: from the cell stored, an own cell to `linked` (no event); any other's events'
`Vec` with room to `grow`, or full, `grow_one<Event>` (`growVec_seg`), then `grow`; or a stop
entry in `grow_one`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH RcIns rc_frame inLim_of)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (PCtx PPre pctx Gh Stepped WP s2 s3 cx Flag
  base_rs regions_rs cut_rsp lim0_in slot_frame stepped_call)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (own_false own_true1 own_true2 setSlot_g
  setSlot_ownR s1_slot s1_seg_own put_s3 wordAt_of_bytes toBitVec_eq_ofNat word_eq load_word
  cellAt_written linked_eval events_block stepped_withQ stepped_same blocks_out out_pgt
  stepped_setSlot)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- A ghost's low byte as the code tests it (`cmpb $0, 144(%rsp)`). -/
theorem byte0_low (x : BitVec 64) : low .W8 (Sym.bytesOf x 0 1) = x.setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [low, Width.bits, Sym.bytesOf, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx}

/-- **The not-own flag's test**: zero exactly for an own cell. -/
theorem flag_eval {E : Env} (hfl : Flag X E.vars) :
    (SBool.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 34)) (.lit 0)).eval E = X.s.own X.t := by
  show (low .W8 (Sym.bytesOf (E.vars 34) 0 1) == low .W8 (BitVec.ofNat 64 0)) = _
  rw [byte0_low, hfl]
  cases X.s.own X.t <;> decide


/-- **The event `Put`'s room**: from the cell stored, an own cell to `linked`; any other's to
`grow` (through `grow_one<Event>` if the events' `Vec` is full); or a stop entry in `grow_one`. -/
theorem stored_next (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ (pctx X)) (hp : Placed code k) (hG : GrowOneE ρ eventGrowOneSym 32 8 X.c.rt X.c.S)
    (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) (Hn X) stored (BT X) g st) :
    Eventually ρ.tr
      (fun st' ↦ AtB k X linked (BL X) st' ∨ AtB k X grow (BG X) st' ∨ ρ.Stp st') st := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  obtain ⟨σ2, h2, tb2, hs, hnw, h48, hfl⟩ := id hst
  set E := stored.envAt k g st.data with hE
  have hreg := regions_rs (k := k) (B := stored) (rest := []) rfl (g := g) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have h0 : E.regions[0]? = some (X.c.R - 8#64, 2808) := by rw [hreg]; rfl
  have h1 : E.regions[1]? = some (X.c.sa, 272) := by rw [hreg]; rfl
  have hnwF : NoWrap (X.c.R - 8#64) 2808 := hA.wf.noWrap 0 _ _ h0
  have hrsp : rspOf st.data = X.c.R := cut_rsp (B := stored) (rest := []) rfl rfl hA hg
  have hown2 : (s2 X).seg.own = X.s.seg.own := by
    unfold s2; rw [setSlot_ownR]; exact s1_seg_own
  -- The events' `Vec`: its capacity and length.
  have hV := hs.held.full.seg.events
  have lLen : (Sym.load 1 16 8).eval E = BitVec.ofNat 64 (s2 X).seg.events.size :=
    load_word (Env.base_eq h1) hV.2.2.1
  have lCap : (Sym.load 1 0 8).eval E = BitVec.ofNat 64 h2.x.events.cap.toNat :=
    load_word (Env.base_eq h1) (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hV.1)
  have hlen64 : (s2 X).seg.events.size < 2 ^ 64 := by
    have := FrameAddress.wordAt_lt hV.2.2.1; simpa using this
  have eRoom : (SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8)).not.eval E =
      !decide ((s2 X).seg.events.size = h2.x.events.cap.toNat) := by
    show (!CmpOp.apply .eq .W64 ((Sym.load 1 16 8).eval E) ((Sym.load 1 0 8).eval E)) = _
    rw [lLen, lCap, Arith.Put.eq64 hlen64 (BitVec.isLt _)]
  have eF := flag_eval (E := E) hfl
  -- The edges' frame writes: the return slot, the events' length at `144(%rsp)`.
  have hYf : ∀ p, InLim E [(0, 0, 8), (0, 152, 160)] p →
      InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p ∧ WP X bFr p := by
    rintro p ⟨q, hq, b, sz, hb, hb1, hb2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rw [h0] at hb <;>
      simp only [Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;>
      dsimp only at hb1 hb2
    · have hs' : InRange (X.c.R - 8#64) 8 p := by
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwF; omega)]; omega
      exact ⟨slot_frame H hs', .inr (.inl hs')⟩
    · obtain ⟨hr, hf⟩ := lim0_in H (lo := 152) (hi := 160) (by decide) (by decide) hb1 (by omega)
      exact ⟨hf, .inr (.inr ⟨(144, 8), by simp [bFr], hr⟩)⟩
  have hYlen : ∀ p, InLim E limLen p →
      InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p ∧ WP X bFr p := fun p ⟨q, hq, rest⟩ ↦
    hYf p ⟨q, by simp only [limLen, List.mem_singleton] at hq; subst hq; simp, rest⟩
  refine At2.walkE hR hp hA (Arith.Put.cut0 hR hI rfl hA.p.1 _) wT ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · -- own: no event
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 := hc.1
    dsimp only at c1
    rw [eF] at c1
    have hsame : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p := fun p ↦
      hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim ok_TL.1) p
        fun ⟨_, hq, _⟩ ↦ by cases hq
    have hv : GOk [] [] E (gOf [] E) := fun _ _ ↦ rfl
    have hg' : Gh X (gOf [] E) := Gh.of_gok hg hv (keys_ok (ks := []) rfl (by decide))
    have hs3 : s3 X = s2 X := by unfold s3; rw [c1]; rfl
    refine .done _ (.inl ⟨_, hA.next (B := linked) (σ := []) (p := 2) (lim := []) hm hpc ok_TL.1
      (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (bounds_ok H.mid.align (by
        rw [(base_rs (k := k) (B := linked) (rest := []) rfl).1]; exact hg'.base))
      (hcov_of (B := linked) (rest := []) rfl hg hv hA.wf ok_TL.2
        fun q hq ↦ .inl (by rwa [List.append_nil] at hq))
      ⟨hg', hm.df.trans hdf, ?_⟩⟩)
    rw [hs3]
    exact stepped_withQ (stepped_same hst hsame) fun _ _ ↦ ⟨hnw, h48⟩
  · -- not own, room: to `grow`
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 := hc.1; have c2 := hc.2.1
    dsimp only at c1 c2
    rw [eRoom] at c1; rw [eF] at c2
    have hroom : (s2 X).seg.events.size < h2.x.events.cap.toNat :=
      Nat.lt_of_le_of_ne hV.2.2.2 (by simpa using c1)
    set g' := gOf (σG wT.S1) E with hg'def
    have hv : GOk (σG wT.S1) [] E g' := fun _ _ ↦ rfl
    have hg' : Gh X g' := Gh.of_gok hg hv (keys_ok (ks := [38]) rfl (by decide))
    have h38 : g' 38 = BitVec.ofNat 64 (s2 X).seg.events.size := by
      show (Arith.Put.rg wT.S1 .rcx).eval E = _
      rw [ok_T_rcx.1]; exact lLen
    have hstep : Stepped X bFr (s2 X) (fun h ↦ h = h2) st'.data :=
      stepped_frame H ⟨σ2, h2, tb2, hs, rfl⟩ hrsp (hm.kept_ro hA.wf)
        (hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim ok_TG.1)) hYlen hown2
    obtain ⟨σ3, h3, tb3, hs3, hsame3⟩ := hstep
    refine .done _ (.inr (.inl ⟨g', hA.next (B := grow) (σ := σG wT.S1) (p := 2) (lim := limLen)
      hm hpc ok_TG.1 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (bounds_ok H.mid.align (by
        rw [(base_rs (k := k) (B := grow) (rest := []) rfl).1]; exact hg'.base))
      (hcov_of (B := grow) (rest := []) rfl hg hv hA.wf ok_TG.2 fun q hq ↦ .inl hq)
      ⟨hg', hm.df.trans hdf, σ3, h3, tb3, hs3, by simpa using c2, hnw, h48, h38, ?_⟩⟩))
    rw [hsame3]; exact hroom
  · -- not own, full: `grow_one<Event>`, then `grow`
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 := hc.1; have c2 := hc.2.1
    dsimp only at c1 c2
    rw [eRoom] at c1; rw [eF] at c2
    have hfull : (s2 X).seg.events.size = h2.x.events.cap.toNat := by simpa using c1
    have hfit := hI.room.eventsFit (n := 0) Arith.Put.s2_events hfull.symm
    have hnown : X.s.own X.t = false := by simpa using c2
    obtain ⟨-, hlim, hcovC, hrsp1, hrdi⟩ := ok_TGc
    have hr1 : rspOf st'.data = X.c.R - 8#64 := by
      show st'.data.regs.get64 .rsp = _
      rw [hm.regs .rsp _ hrsp1]
      show E.base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq h0]
      exact BitVec.add_zero _
    have hrdi1 : reg st'.data .rdi = X.c.sa + BitVec.ofNat 64 SegVec.events.off := by
      show st'.data.regs.get64 .rdi = _
      rw [hm.regs .rdi _ hrdi]
      show E.base 1 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq h1]
      rfl
    have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hw1 := hm.sameOutside_within hA.wf hlim
    obtain ⟨σ2', h2', tb2', hh2, -, hPc, hpost⟩ := stepped_call hF hI H (frIn H)
      (Q := fun h ↦ h = h2) ⟨σ2, h2, tb2, hs, rfl⟩ hrsp hA.kept hdf hown2 hr1 (hm.df.trans hdf) hk1 hw1
      hYf
    subst hh2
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
    refine Eventually.bindR (At2.callSR hA (Stp := ρ.Stp) (B := grow) (σ := σG wT.S2) (res := [])
      (resM := []) (p := 2) (cp := []) (H' := Hn X) (P' := BG X) (Rc := RcIns E (pctx X))
      hm hpc (growVec_seg .events hG σ2' X.c.sa h2' (s2 X) X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2')
      ⟨⟨hPc, hrdi1⟩, hI.growIn (H.on.held.disj.1 _ List.mem_cons_self) hr1 .events hrdi1 hPc.toSegOn hs.g hfit⟩ rfl ok_TGc.1 ?_) ?_
    · intro st2 hq
      obtain ⟨hsv, hdf2, ⟨σ3, h3, tb3, hs3, y, rfl, -, hlt⟩, hchg⟩ := hpost hq
      have hv : GOk (σG wT.S2) (exOf [] []) E (gC (σG wT.S2) [] [] E st2.data) :=
        gC_gok _ _ _ _ _
      have hg'' : Gh X (gC (σG wT.S2) [] [] E st2.data) :=
        Gh.of_gok hg hv (keys_ok (ks := [38]) rfl (by decide))
      have h38 : gC (σG wT.S2) [] [] E st2.data 38 = BitVec.ofNat 64 (s2 X).seg.events.size := by
        show (Arith.Put.rg wT.S2 .rcx).eval E = _
        rw [ok_T_rcx.2]; exact lLen
      have chg : ∀ a, st2.data.dmem.get? a ≠ st'.data.dmem.get? a →
          InLim E Arith.Put.climSeg a ∨ Out (pctx X) a ∨ Unm X.m a := by
        intro a hne
        rcases hchg a hne with h | h | h
        · have h' : InRange X.c.sa 272 a := h
          rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS] at h'
          exact .inl (inLim_of h1 (by omega) (by omega))
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      refine ⟨⟨rc_frame hA rfl hmap0 chg, fun a h ↦ h.out, fun r b n hb i hi ↦ RcIns.apart hb hi,
          hsv.2, fun r hr ↦ hsv.1 r hr⟩, (fun _ h ↦ by cases h), fresh2_none (by decide),
        (fun q hq ↦ by cases hq),
        bounds_ok H.mid.align (by
          rw [(base_rs (k := k) (B := grow) (rest := []) rfl).1]; exact hg''.base),
        fun a ha ↦ (hcov_of (A := stored) (B := grow) (rest := []) rfl hg hv hA.wf
          (lim := limGc ++ Arith.Put.climSeg) hcovC
          (fun q hq ↦ .inl (by simpa only [List.append_assoc] using hq)) a
          (by rwa [List.append_assoc] at ha)).elim .inl (fun h ↦ .inr (.inl h)),
        hg'', hdf2, σ3, _, tb3, hs3, hnown, hnw, h48, h38, hlt⟩
    · intro st2 h2
      exact h2.elim (fun h ↦ .done _ (.inr (.inl ⟨_, h⟩))) (fun h ↦ .done _ (.inr (.inr h)))


end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put
