module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.StepsN
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Cert
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Slot
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.SetOver

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s `put`: the slot through `over`

- `ens_over`: any other cell, `Segment::over`'s call (`OverSpec`), to `cell` with the cell in its
  bucket, or a stop entry in `over`;
- `ens_next`: the own test's outcomes, from `ens`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH RcIns rc_frame inLim_of nw_sub
  apart_sub')
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (PCtx PPre pctx Gh Stepped WP s0 s1 cx base_rs
  regions_rs cut_rsp lim0_in hframe slot_frame stepped_call)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (own_false own_true1 own_true2 setSlot_g
  setSlot_ownR s1_slot s1_seg_own put_s3 wordAt_of_bytes toBitVec_eq_ofNat word_eq load_word
  cellAt_written linked_eval events_block stepped_withQ stepped_same blocks_out out_pgt
  stepped_setSlot)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx}

/-- **Any other cell, through `Segment::over`**: from the leaf calling `over`, the cell in its
overlay bucket at `cell`, or a stop entry in `over`. -/
theorem ens_over (hF : ρ.Full) (hI : HIn ρ (pctx X)) (hO : OverE ρ X.c.rt X.c.S) (H : PPre X) (htLt : X.t < 2 ^ 32)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) (Hn X) ens (BN X) g st) {st1 : MachineState}
    (hm : Match (ens.envAt k g st.data) wN.S0 st1.data)
    (hpc : (Stop.call overLabel 8844).Ok (ens.envAt k g st.data) k st1)
    (hown : X.s.own X.t = false)
    (hfl : ((wv wN.S0 0 152).eval (ens.envAt k g st.data)).setWidth 8 = 1#8) :
    Eventually ρ.tr (fun st' ↦ AtB k X cell (BC X) st' ∨ ρ.Stp st') st1 := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  set E := ens.envAt k g st.data with hE
  obtain ⟨-, hlim, hcovC, hrsp, hrdi, hrsi⟩ := ok_NO0
  have hreg := regions_rs (k := k) (B := ens) (rest := []) rfl (g := g) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have h0 : E.regions[0]? = some (X.c.R - 8#64, 2808) := by rw [hreg]; rfl
  have h1 : E.regions[1]? = some (X.c.sa, 272) := by rw [hreg]; rfl
  have hnwF : NoWrap (X.c.R - 8#64) 2808 := hA.wf.noWrap 0 _ _ h0
  have hr1 : rspOf st1.data = X.c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h0]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = X.c.sa := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show E.base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h1]
    exact BitVec.add_zero _
  have hu32 : u32Arg st1.data .rsi = X.t := by
    have e : reg st1.data .rsi = BitVec.ofNat 64 X.t :=
      (hm.regs .rsi _ hrsi).trans (tLo_eval hg.t htLt)
    unfold u32Arg
    rw [e, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_mod_of_dvd _ (show 2 ^ 32 ∣ 2 ^ 64 from Nat.pow_dvd_pow 2 (by decide)),
      Nat.mod_eq_of_lt htLt]
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  -- The walk wrote the return slot and the not-own flag.
  have hw1 := hm.sameOutside_within hA.wf hlim
  have hY : ∀ p, InLim E limNc p →
      InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p ∧ WP X bFr p := by
    rintro p ⟨q, hq, b, sz, hb, hb1, hb2⟩
    simp only [limNc, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rw [h0] at hb <;>
      simp only [Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;>
      dsimp only at hb1 hb2
    · have hs : InRange (X.c.R - 8#64) 8 p := by
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwF; omega)]; omega
      exact ⟨slot_frame H hs, .inr (.inl hs)⟩
    · obtain ⟨hr, hf⟩ := lim0_in H (lo := 152) (hi := 160) (by decide) (by decide) hb1 (by omega)
      exact ⟨hf, .inr (.inr ⟨(144, 8), by simp [bFr], hr⟩)⟩
  have hown0 : (s0 X).own X.t = false := hown
  obtain ⟨σ0, h02, tb0, hs0, -⟩ := hst
  obtain ⟨σ2, h2, tb2, he0, -, hPc, hpost⟩ := stepped_call hF hI (Q := fun h ↦ h = h02) H (frIn H) ⟨σ0, h02, tb0, hs0, rfl⟩
    (cut_rsp (B := ens) (rest := []) rfl rfl hA hg) hA.kept hdf rfl hr1 (hm.df.trans hdf) hk1 hw1 hY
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
  refine Eventually.bindR (At2.callSR hA (Stp := ρ.Stp) (B := cell) (σ := σO wN.S0)
    (res := Arith.Put.resOver) (resM := []) (p := 2) (cp := []) (H' := Hn X) (P' := BC X)
    (Rc := RcIns E (pctx X)) (Pc := fun m ↦ SegCallPre X.c.rt X.c.S σ2 (reg m .rdi) h2 (s0 X)
      X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2 m ∧ SegIn ρ X.c.S (reg m .rdi) h2 (s0 X) X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh m)
    (Qc := fun m m' ↦ SegCallPost X.c.rt X.c.S σ2 (reg m .rdi) h2 (s0 X) X.c.pg X.c.pgt X.c.ga
      X.c.n X.c.gh tb2 ((s0 X).over (u32Arg m .rsi)).2 (fun _ ↦ False)
      (fun h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
        h'.x.over.key i = u32Arg m .rsi ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
        CellAt m'.dmem (reg m' .rax) ((s0 X).over (u32Arg m .rsi)).1) m m') hm hpc
    (fun m hm' ↦ hO σ2 h2 (s0 X) X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2 m hm')
    ⟨by rw [hrdi1]; exact hPc, by rw [hrdi1, he0]; exact hI.segIn hr1 (Arith.Put.s0_ranges X).1 (Arith.Put.s0_ranges X).reads hs0.g hs0.empty⟩
    rfl ok_NO0.1 ?_) ?_
  · intro st2 hq
    rw [hrdi1, hu32] at hq
    obtain ⟨hsv, hdf2, ⟨σ3, h3, tb3, hs3, i, hi, hfull, hkey, hrax, hcell⟩, hchg⟩ := hpost hq
    have hv : GOk (σO wN.S0) (exOf Arith.Put.resOver []) E
        (gC (σO wN.S0) Arith.Put.resOver [] E st2.data) := gC_gok _ _ _ _ _
    have hg'' : Gh X (gC (σO wN.S0) Arith.Put.resOver [] E st2.data) :=
      Gh.of_gok hg hv (keys_ok (ks := [34]) rfl (by decide))
    have h22 : gC (σO wN.S0) Arith.Put.resOver [] E st2.data 22 = reg st2.data .rax := rfl
    obtain ⟨blk, hblk, o, ho, hb8⟩ := hs3.held.overCell_at hi hfull
    have hnwB : NoWrap blk.1 blk.2 := hs3.held.disj.1 _ (mem_segRegions hblk)
    have hin : ∀ p, InRange (blk.1 + BitVec.ofNat 64 o) 32 p → InRange blk.1 blk.2 p :=
      fun p hp ↦ inRange_of_off hnwB ho hp
    have hreg2 : (cell.envAt k (gC (σO wN.S0) Arith.Put.resOver [] E st2.data) st2.data).regions =
        [(X.c.R - 8#64, 2808), (X.c.sa, 272), (blk.1 + BitVec.ofNat 64 o, 32)] := by
      rw [regions_rs (k := k) (B := cell) (rest := [(22, 32)]) rfl, hg''.base, hg''.sa]
      simp only [List.map_cons, List.map_nil, h22, hrax, hb8]
    have hF3 := (FrameOk.of_step H.on H.frame H.lk hs3).1
    -- The cell, in the overlay's block: new at the edge, born.
    have hfr : Fresh2 X.m st2.data (Out (pctx X)) cell
        (gC (σO wN.S0) Arith.Put.resOver [] E st2.data) 2 := by
      intro r hr b n hb
      have hb' : (cell.envAt k (gC (σO wN.S0) Arith.Put.resOver [] E st2.data)
        st2.data).regions[r]? = some (b, n) := hb
      rw [hreg2] at hb'
      have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp hb').1
      obtain rfl : r = 2 := by omega
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      refine ⟨fun j hj ↦ mapped_byte (hs3.held.live blk hblk).2.1 (hin _ (inRange_off0 hj)),
        nw_sub hnwB ho (by decide), fun r2 b2 n2 hne hb2 _ ↦ ?_,
        fun h ↦ absurd (show 2 ∈ cell.born by decide) h, fun _ j hj ↦ ?_⟩
      · have hb2' : (cell.envAt k (gC (σO wN.S0) Arith.Put.resOver [] E st2.data)
          st2.data).regions[r2]? = some (b2, n2) := hb2
        rw [hreg2] at hb2'
        have hr23 : r2 < 3 := (List.getElem?_eq_some_iff.mp hb2').1
        match r2, hr23 with
        | 0, _ =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2'
          obtain ⟨rfl, rfl⟩ := hb2'
          exact apart_sub' hnwB ho (by decide)
            (ProverX64V3Clmul.KeccakGkr.apart_symm (hF3.seg blk (mem_segRegions hblk)))
        | 1, _ =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hb2'
          obtain ⟨rfl, rfl⟩ := hb2'
          exact apart_sub' hnwB ho (by decide) (ProverX64V3Clmul.KeccakGkr.apart_symm
            ((List.pairwise_cons.1 hs3.held.disj.2).1 blk (by simp [hblk])))
        | 2, _ => exact absurd rfl hne
      · rcases blocks_out hs3 ⟨blk, hblk, hin _ (inRange_off0 hj)⟩ with h | h
        · exact .inl h
        · exact .inr (Option.isNone_iff_eq_none.1 h)
    -- What `over` changed: the segment, the callees' outer memory, unmapped bytes.
    have chg : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
        InLim E Arith.Put.climSeg a ∨ Out (pctx X) a ∨ Unm X.m a := by
      intro a hne
      rcases hchg a hne with h | h | h
      · have h' : InRange X.c.sa 272 a := h
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS] at h'
        exact .inl (inLim_of h1 (by omega) (by omega))
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    have hs1 : s1 X = ((s0 X).over X.t).2 := by
      unfold s1; rw [Arith.slot_over_eq hown0]
    have hcx : cx X = ((s0 X).over X.t).1 := by
      unfold cx; rw [Arith.slot_over_eq hown0]
    refine ⟨⟨rc_frame hA rfl hmap0 chg, fun a h ↦ h.out, fun r b n hb i hi ↦ RcIns.apart hb hi,
        hsv.2, fun r hr ↦ hsv.1 r hr⟩, (fun _ h ↦ by cases h), hfr, (fun q hq ↦ by cases hq),
      bounds_ok H.mid.align (by
        rw [(base_rs (k := k) (B := cell) (rest := [(22, 32)]) rfl).1]; exact hg''.base),
      fun a ha ↦ (hcov_of (A := ens) (B := cell) (rest := []) rfl hg hv hA.wf
        (lim := limNc ++ Arith.Put.climSeg) hcovC
        (fun q hq ↦ .inl (by simpa only [List.append_assoc] using hq)) a
        (by rwa [List.append_assoc] at ha)).elim .inl (fun h ↦ .inr (.inl h)),
      hg'', hdf2, σ3, h3, tb3, by rw [hs1]; exact hs3, ?_, .inr ⟨hown, i, hi, hfull, hkey,
        h22.trans hrax⟩, ?_⟩
    · rw [h22, hcx]; exact hcell
    · show ((wv wN.S0 0 152).eval E).setWidth 8 = _
      rw [hfl, hown]
      rfl
  · intro st2 h2
    exact h2.elim (fun h ↦ .done _ (.inl ⟨_, h⟩)) (fun h ↦ .done _ (.inr h))

/-- **The own test and the slot**: from `ens`, an own cell's page slot (`pgSlot`), any other's
cell through `Segment::over` (`cell`), or a stop entry in `over`; a page
past the table is dead (`ownPaged_page_lt`). -/
theorem ens_next (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ (pctx X)) (hp : Placed code k) (hO : OverE ρ X.c.rt X.c.S) (H : PPre X)
    (htLt : X.t < 2 ^ 32) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) (Hn X) ens (BN X) g st) :
    Eventually ρ.tr
      (fun st' ↦ AtB k X pgSlot (BP X) st' ∨ AtB k X cell (BC X) st' ∨ ρ.Stp st') st := by
  obtain ⟨hg, -, hst⟩ := hA.p
  have h49 : g 49 = BitVec.ofNat 64 X.t := by obtain ⟨_, _, _, _, h⟩ := hst; exact h
  obtain ⟨n0, n1, n2, n3, nn⟩ := nums H
  obtain ⟨f0, f2, f4, r2a, r2c, r4a, r4c⟩ := ok_N_vals
  -- The tests' outcomes, as numbers.
  have eA := Arith.Put.inRange_eval (env := ens.envAt k g st.data) (.reg .rsi) (.reg .rdx) hg.t
    hg.own2 hg.own3 htLt n2 n3
  have eB := Arith.Put.below_eval (env := ens.envAt k g st.data) (j := 40) hg.t hg.own0 htLt n0
  have eC := Arith.Put.atLeast_eval (env := ens.envAt k g st.data) (j := 41) hg.t hg.own1 htLt n1
  have eD := idxLt_eval (env := ens.envAt k g st.data) h49 hg.n htLt nn
  have eF := flagB_low (env := ens.envAt k g st.data) hg.t hg.own2 hg.own3 htLt n2 n3
  have hpg : (SBool.cmp .ult .W64 idxB (.var 46)).not.eval (ens.envAt k g st.data) = false →
      X.t / pageCells < X.c.n := fun c ↦ by
    change (!(SBool.cmp .ult .W64 idxB (.var 46)).eval _) = false at c
    rw [eD] at c
    show X.t / 65536 < X.c.n
    simpa using c
  -- The page past the table: dead, an own cell's page is one of the `n`.
  have hpo : ∀ t, X.s.own t = true → t < pageCells * X.c.n :=
    ownPaged_of_own H.mid.ownPaged H.mid.own
  have past : (SBool.cmp .ult .W64 idxB (.var 46)).not.eval (ens.envAt k g st.data) = true →
      ¬ X.t / pageCells < X.c.n := fun c ↦ by
    change (!(SBool.cmp .ult .W64 idxB (.var 46)).eval _) = true at c
    rw [eD] at c
    show ¬ X.t / 65536 < X.c.n
    simpa using c
  have flag0 : ∀ v : Sym, v = .un .trunc .W32 flagB → X.s.seg.own.2.1 ≤ X.t →
      X.t < X.s.seg.own.2.2 → (v.eval (ens.envAt k g st.data)).setWidth 8 = 0#8 := by
    rintro v rfl h1 h2
    rw [eF]; simp [h1, h2]
  refine At2.walkE hR hp hA (Arith.Put.cut0 hR hI rfl hA.p.1 _) wN ⟨rfl, trivial, trivial, rfl, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_,
      fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · -- below the first own range, not in the second: `over`
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 := hc.1; have c2 := hc.2.1
    dsimp only at c1 c2
    rw [eA] at c1; rw [eB] at c2
    have hn2 : ¬ (X.s.seg.own.2.1 ≤ X.t ∧ X.t < X.s.seg.own.2.2) := fun h ↦ by simp [h] at c1
    have hl1 : X.t < X.s.seg.own.1.1 := by simpa using c2
    exact (ens_over hF hI hO H htLt hA hm hpc (own_false (.inl hl1) hn2) (by
      rw [f0, eF]; simp [hn2])).monoR fun _ h ↦ h.elim (.inr ∘ .inl) (.inr ∘ .inr)
  · -- the page past the table, below the first own range, in the second: dead
    obtain ⟨-, hc, -⟩ := hl
    have c1 := hc.1; have c2 := hc.2.1
    dsimp only at c1 c2
    rw [eA] at c2
    have h2 : X.s.seg.own.2.1 ≤ X.t ∧ X.t < X.s.seg.own.2.2 := by simpa using c2
    exact absurd (ownPaged_page_lt hpo (own_true2 h2)) (past c1)
  · -- below the first own range, in the second: the page's slot
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 := hc.1; have c2 := hc.2.1; have c3 := hc.2.2.1
    dsimp only at c1 c2 c3
    rw [eA] at c2; rw [eB] at c3
    have h2 : X.s.seg.own.2.1 ≤ X.t ∧ X.t < X.s.seg.own.2.2 := by simpa using c2
    exact .done _ (.inl (ens_pgSlot H htLt hA hm hpc ok_NP2.1 ok_NP2.2 r2a r2c
      (own_true2 h2) (hpg c1) (flag0 _ f2 h2.1 h2.2)))
  · -- above the first own range, not in the second: `over`
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 := hc.1; have c2 := hc.2.1
    dsimp only at c1 c2
    rw [eA] at c1; rw [eC] at c2
    have hn2 : ¬ (X.s.seg.own.2.1 ≤ X.t ∧ X.t < X.s.seg.own.2.2) := fun h ↦ by simp [h] at c1
    have hh1 : X.s.seg.own.1.2 ≤ X.t := by simpa using c2
    exact (ens_over hF hI hO H htLt hA hm hpc (own_false (.inr hh1) hn2) (by
      rw [f0, eF]; simp [hn2])).monoR fun _ h ↦ h.elim (.inr ∘ .inl) (.inr ∘ .inr)
  · -- the page past the table, above the first own range, in the second: dead
    obtain ⟨-, hc, -⟩ := hl
    have c1 := hc.1; have c2 := hc.2.1
    dsimp only at c1 c2
    rw [eA] at c2
    have h2 : X.s.seg.own.2.1 ≤ X.t ∧ X.t < X.s.seg.own.2.2 := by simpa using c2
    exact absurd (ownPaged_page_lt hpo (own_true2 h2)) (past c1)
  · -- above the first own range, in the second: the page's slot
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 := hc.1; have c2 := hc.2.1
    dsimp only at c1 c2
    rw [eA] at c2
    have h2 : X.s.seg.own.2.1 ≤ X.t ∧ X.t < X.s.seg.own.2.2 := by simpa using c2
    exact .done _ (.inl (ens_pgSlot H htLt hA hm hpc ok_NP2.1 ok_NP2.2 r2a r2c
      (own_true2 h2) (hpg c1) (flag0 _ f2 h2.1 h2.2)))
  · -- the page past the table, in the first own range: dead
    obtain ⟨-, hc, -⟩ := hl
    have c1 := hc.1; have c2 := hc.2.1; have c3 := hc.2.2.1
    dsimp only at c1 c2 c3
    rw [eC] at c2; rw [eB] at c3
    have h1 : X.s.seg.own.1.1 ≤ X.t ∧ X.t < X.s.seg.own.1.2 := by
      constructor
      · simpa using c3
      · simpa using c2
    exact absurd (ownPaged_page_lt hpo (own_true1 h1)) (past c1)
  · -- in the first own range: the page's slot
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 := hc.1; have c2 := hc.2.1; have c3 := hc.2.2.1
    dsimp only at c1 c2 c3
    rw [eC] at c2; rw [eB] at c3
    have h1 : X.s.seg.own.1.1 ≤ X.t ∧ X.t < X.s.seg.own.1.2 := by
      constructor
      · simpa using c3
      · simpa using c2
    have hown := own_true1 h1
    exact .done _ (.inl (ens_pgSlot H htLt hA hm hpc ok_NP4.1 ok_NP4.2 r4a r4c hown
      (hpg c1) (by rw [f4]; rfl)))

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put
