module

public import ProverX64V3Clmul.Execute.SegWalk.Set.Put.StepsN


/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `put`: the own test, `over` and the page's bound
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Arith (slot_own slot_own_eq slot_over_eq over_step
  abandon_step event_slot_in event_step stop898)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverAsm.Model.Segments (SegMem)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx}

/-- **Through `Segment::over`**: a leaf of `wN` at `over`'s call, a cell not own; `over`'s
contract; at `cell`, the overlay bucket's cell, or a stop entry in `over`. -/
theorem over_leaf (hF : ρ.Full) (hI : HIn ρ (pctx X)) (hO : OverE ρ X.c.rt X.c.S) (H : PPre X) (ht : X.t = X.ac)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH ens (PN X) g st) (hown : X.s.own X.t = false)
    (hfl : ((rg wN.S0 .rbp).eval (ens.envAt k g st.data)).setWidth 8 = 1#8)
    {st1 : MachineState} (hm : Match (ens.envAt k g st.data) wN.S0 st1.data)
    (hpc : Stop.Ok (ens.envAt k g st.data) k st1 (.call overLabel 5346)) :
    Eventually ρ.tr (fun st' ↦ AtP k X cell (PC X) st' ∨ ρ.Stp st') st1 := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  obtain ⟨-, hlim, -, hrsp, hrdi, hrsi⟩ := ok_NO
  have hc : X.t < 2 ^ 28 := ht ▸ H.mid.acLt
  have hwf := hA.wf
  have hreg := regions_eq (k := k) (B := ens) (rest := []) rfl hg (d := st.data)
  have hb0 : (ens.envAt k g st.data).base 0 = X.c.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hb1 : (ens.envAt k g st.data).base 1 = X.c.sa := Env.base_eq (by rw [hreg]; rfl)
  have hr0 : rspOf st.data = X.c.R := cut_rsp (B := ens) (rest := []) rfl rfl hA hg
  have hr1 : rspOf st1.data = X.c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (ens.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = X.c.sa := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (ens.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [hb1]
    exact BitVec.add_zero _
  have hrsi1 : u32Arg st1.data .rsi = X.t := by
    show ((st1.data.regs.get64 .rsi).setWidth 32).toNat = _
    rw [hm.regs .rsi _ hrsi]
    show ((g 33).setWidth 32).toNat = _
    rw [hg.t, BitVec.toNat_setWidth, FrameAddress.toNat_ofNat_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hnwF : NoWrap (X.c.R - 8#64) 2808 := H.frame.noWrap
  have hk1 := hm.kept_ro hwf
  -- The walk wrote only the call's return slot.
  have hw1 : SameOutside st.data.dmem st1.data.dmem (InRange (X.c.R - 8#64) 8) := fun p hp ↦
    hm.sameOutside_within hwf hlim p fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ hp (by
      simp only [limCall, List.mem_singleton] at hq
      subst hq
      rw [hreg] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      unfold NoWrap at hnwF
      exact (ProverX64V3Clmul.Runtime.inRange_iff (by omega)).2 ⟨by omega, h2⟩)
  obtain ⟨σ0, h0, tb0, hs0, -⟩ := hst
  obtain ⟨σ2, h2, tb2, he0, -, hPc, hpost⟩ :=
    stepped_call hF hI (Q := fun h ↦ h = h0) H (putFr_in H) ⟨σ0, h0, tb0, hs0, rfl⟩ hr0 hA.kept hdf rfl hr1 (hm.df.trans hdf) hk1 hw1
      fun p h ↦ ⟨slot_frame H h, .inr (.inl h)⟩
  have e : (s0 X).slot X.t = (s0 X).over X.t := slot_over_eq (s := s0 X) hown
  -- What `over` may change: the segment, the callees' outer memory, unmapped bytes.
  have hmap0 : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (ens.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        (X.m.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
    intro r b n hb i hi
    rw [hreg] at hb
    rcases r with _ | _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact H.frame.mapped i hi
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact H.on.held.mapped _ List.mem_cons_self i hi
    · simp at hb
  have hS := hO σ2 h2 (s0 X) X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2
  unfold RunCfg.SpecStop at hS
  have hPc' : SegCallPre X.c.rt X.c.S σ2 (reg st1.data .rdi) h2 (s0 X) X.c.pg X.c.pgt X.c.ga
      X.c.n X.c.gh tb2 st1.data := by rw [hrdi1]; exact hPc
  have hin : SegIn ρ X.c.S (reg st1.data .rdi) h2 (s0 X) X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh st1.data := by
    rw [hrdi1, he0]
    exact hI.segIn hr1 rfl (SegMem.ensure_ranges X.s X.t).reads hs0.g hs0.empty
  refine (At2.callSR hA (Stp := ρ.Stp) (B := cell) (σ := σO wN.S0) (res := resOver) (resM := [])
    (p := 2) (cp := []) (H' := NoH) (P' := PC X) (lim := limCall) (clim := climSeg)
    (Rc := FrameAddress.RcIns (ens.envAt k g st.data) (pctx X))
    (Pc := fun m ↦ SegCallPre X.c.rt X.c.S σ2 (reg m .rdi) h2 (s0 X) X.c.pg X.c.pgt X.c.ga X.c.n
      X.c.gh tb2 m ∧ SegIn ρ X.c.S (reg m .rdi) h2 (s0 X) X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh m)
    (Qc := fun m m' ↦ SegCallPost X.c.rt X.c.S σ2 (reg m .rdi) h2 (s0 X) X.c.pg X.c.pgt X.c.ga
      X.c.n X.c.gh tb2 ((s0 X).over (u32Arg m .rsi)).2 (fun _ ↦ False)
      (fun h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
        h'.x.over.key i = u32Arg m .rsi ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
        CellAt m'.dmem (reg m' .rax) ((s0 X).over (u32Arg m .rsi)).1) m m')
    hm hpc hS ⟨hPc', hin⟩ rfl ok_NO.1
    ?_).monoR
    fun _ h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  intro st2 hq
  have hq' : SegCallPost X.c.rt X.c.S σ2 X.c.sa h2 (s0 X) X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2
      ((s0 X).over X.t).2 (fun _ ↦ False)
      (fun h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
        h'.x.over.key i = X.t ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
        CellAt m'.dmem (reg m' .rax) ((s0 X).over X.t).1) st1.data st2.data := by
    have := hq
    simp only [hrsi1, hrdi1] at this
    exact this
  obtain ⟨hsv, hdf2, ⟨σ3, h3, tb3, hs3, i, hi, hfull, hkey, hrax, hcell⟩, hchg⟩ := hpost hq'
  have hg2 : Gh X (gC (σO wN.S0) resOver [] (ens.envAt k g st.data) st2.data) :=
    hg.of_eq fun j hj ↦ by
      simp only [keptGh, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rfl
  have g22 : gC (σO wN.S0) resOver [] (ens.envAt k g st.data) st2.data 22 = reg st2.data .rax :=
    rfl
  -- The overlay bucket's cell, in a block of the tables after `over`.
  obtain ⟨b, hb, o, ho32, hbo⟩ := hs3.held.overCell_at hi hfull
  have hnwb : NoWrap b.1 b.2 := hs3.held.disj.1 _ (mem_segRegions hb)
  have hcellA : reg st2.data .rax = b.1 + BitVec.ofNat 64 o := hrax.trans hbo
  have hF3 := (FrameOk.of_step H.on H.frame H.lk hs3).1
  have hfr : Fresh2 X.m st2.data (Out (pctx X)) cell
      (gC (σO wN.S0) resOver [] (ens.envAt k g st.data) st2.data) 2 := by
    refine fresh3 (B := cell) (j := 22) (n := 32) rfl hg2 ?_ ?_ ?_ ?_
      (fun h ↦ absurd (by decide) h) ?_
    all_goals rw [g22, hcellA]
    · exact mapped_sub (hs3.held.live b hb).2.1 ho32
    · exact noWrap_sub hnwb ho32 (by decide)
    · exact apart_sub hnwb ho32 (by decide) (apart_symm (hF3.seg b (mem_segRegions hb)))
    · exact apart_sub hnwb ho32 (by decide)
        (apart_symm ((List.pairwise_cons.1 hs3.held.disj.2).1 b (by simp [hb])))
    · intro _ j hj
      exact (blocks_out hs3 ⟨b, hb, inRange_sub hnwb ho32 (inRange_add hj)⟩).imp_right
        Option.isNone_iff_eq_none.mp
  have chg : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
      InLim (ens.envAt k g st.data) climSeg a ∨ Out (pctx X) a ∨ Unm X.m a := fun a hne ↦ by
    rcases hchg a hne with h | h | h
    · have hnwS : NoWrap X.c.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
      obtain ⟨h1, h2⟩ := (ProverX64V3Clmul.Runtime.inRange_iff hnwS).1 h
      exact .inl (FrameAddress.inLim_of (b := X.c.sa) (sz := 272) (by rw [hreg]; rfl) (by omega)
        (by unfold segBytes at h2; omega))
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  refine ⟨⟨FrameAddress.rc_frame (c := pctx X) hA rfl hmap0 chg, fun a h ↦ h.out,
    fun r b n hb i hi ↦ FrameAddress.RcIns.apart hb hi, hsv.2, fun r hr ↦ hsv.1 r hr⟩,
    (fun _ h ↦ by cases h), hfr, (fun q hq ↦ by cases hq),
    (fun q hq ↦ by cases hq),
    fun a ha ↦ Or.inl (covered_all (gC_gok _ _ _ _ _) ok_NO.2.2.1 (ha.elim id False.elim)),
    hg2, hdf2, σ3, h3, tb3, ?_, ?_⟩
  · unfold s1
    rw [e]
    exact hs3
  · refine ⟨?_, .inr ⟨hown, i, hi, hfull, hkey, hrax⟩, ?_⟩
    · unfold cx
      rw [e]
      exact hcell
    · unfold Flag
      simp only [hown, Bool.false_eq_true, ↓reduceIte]
      exact hfl

/-- **The own test and the slot**: from `ens`, an own cell's page slot (`pgSlot`), any other's
cell through `Segment::over` (`cell`), or a stop entry in `over`; a page
past the table is dead (`ownPaged_page_lt`). -/
theorem ens_next (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ (pctx X)) (hp : Placed code k) (hO : OverE ρ X.c.rt X.c.S) (H : PPre X)
    (ht : X.t = X.ac)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH ens (PN X) g st) :
    Eventually ρ.tr
      (fun st' ↦ AtP k X pgSlot (PP X) st' ∨ AtP k X cell (PC X) st' ∨ ρ.Stp st') st := by
  have hg : Gh X g := hA.p.1
  have hc : X.t < 2 ^ 28 := ht ▸ H.mid.acLt
  obtain ⟨ho0, ho1, ho2, ho3⟩ := own_lt H
  have hpg : ∀ t, X.s.own t = true → t < pageCells * X.c.n :=
    ownPaged_of_own H.mid.ownPaged H.mid.own
  have hn : X.c.n < 2 ^ 64 := by
    have e : (256 : Nat) ^ 8 = 2 ^ 64 := by norm_num
    exact e ▸ FrameAddress.wordAt_lt H.on.held.full.pages.2
  have h33 : (ens.envAt k g st.data).vars 33 = BitVec.ofNat 64 X.t := hg.t
  -- The walk's conditions, as numbers.
  have eA : ((SBool.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 40)) (.var 33)).not.and
      (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 40)) (.var 33)).not).eval
      (ens.envAt k g st.data) = decide (X.t < X.s.seg.own.1.1) :=
    below_eval h33 hg.own0 (by omega) ho0
  have eB : (SBool.cmp .ult .W32 (.var 33) (.un (.bytes 0 4) .W64 (.var 41))).not.eval
      (ens.envAt k g st.data) = decide (X.s.seg.own.1.2 ≤ X.t) :=
    atLeast_eval h33 hg.own1 (by omega) ho1
  have eC : (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 (.reg .rdx)
      (.ite ((SBool.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 42)) (.var 33)).or
        (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 42)) (.var 33))) (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.reg .rcx) (.ite (SBool.cmp .ult .W32 (.var 33)
        (.un (.bytes 0 4) .W64 (.var 43))) (.lit 1) (.lit 0)))) (.lit 0)).eval
      (ens.envAt k g st.data) =
      decide (¬ (X.s.seg.own.2.1 ≤ X.t ∧ X.t < X.s.seg.own.2.2)) := by
    rw [inRange_eval _ _ h33 hg.own2 hg.own3 (by omega) ho2 ho3]
    by_cases h1 : X.s.seg.own.2.1 ≤ X.t <;> by_cases h2 : X.t < X.s.seg.own.2.2 <;> simp [h1, h2]
  have eI : (SBool.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 16)) (.var 46)).not.eval
      (ens.envAt k g st.data) = decide (¬ X.t / 65536 < X.c.n) := by
    show (!(SBool.cmp .ult .W64 idxSym (.var 46)).eval _) = _
    rw [pageLt_eval h33 hg.n (by omega) hn]
    by_cases h : X.t / 65536 < X.c.n <;> simp [h]
  -- The not-own flag at the leaves.
  have fl : low .W8 (flagSym.eval (ens.envAt k g st.data)) =
      if decide (X.s.seg.own.2.1 ≤ X.t) && decide (X.t < X.s.seg.own.2.2) then 0#8 else 1#8 :=
    outFlag_low (.reg .rbp) (.reg .rax) h33 hg.own2 hg.own3 (by omega) ho2 ho3
  have fl0 : X.s.seg.own.2.1 ≤ X.t ∧ X.t < X.s.seg.own.2.2 →
      ((rg wN.S2 .rbp).eval (ens.envAt k g st.data)).setWidth 8 = 0#8 := fun h ↦ by
    rw [ok_N_regs.2.1]
    exact fl.trans (by simp [h.1, h.2])
  have fl1 : ¬ (X.s.seg.own.2.1 ≤ X.t ∧ X.t < X.s.seg.own.2.2) →
      ((rg wN.S0 .rbp).eval (ens.envAt k g st.data)).setWidth 8 = 1#8 := fun h ↦ by
    rw [ok_N_regs.1]
    refine fl.trans ?_
    by_cases h1 : X.s.seg.own.2.1 ≤ X.t
    · have h2 : ¬ X.t < X.s.seg.own.2.2 := fun h2 ↦ h ⟨h1, h2⟩
      simp [h2]
    · simp [h1]
  have fl4 : ((rg wN.S4 .rbp).eval (ens.envAt k g st.data)).setWidth 8 = 0#8 := by
    rw [ok_N_regs.2.2.2.2.1]
    rfl
  have over_ : ∀ st', (X.t < X.s.seg.own.1.1 ∨ X.s.seg.own.1.2 ≤ X.t) →
      ¬ (X.s.seg.own.2.1 ≤ X.t ∧ X.t < X.s.seg.own.2.2) →
      Match (ens.envAt k g st.data) wN.S0 st'.data →
      Stop.Ok (ens.envAt k g st.data) k st' (.call overLabel 5346) →
      Eventually ρ.tr
        (fun st' ↦ AtP k X pgSlot (PP X) st' ∨ AtP k X cell (PC X) st' ∨ ρ.Stp st') st' :=
    fun st' h1 h2 hm hpc ↦ (over_leaf hF hI hO H ht hA (own_false h1 h2) (fl1 h2) hm hpc).monoR
      fun _ h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h)
  refine At2.walkE hR hp hA (cut0 (B := ens) hR hI rfl hg _) wN ⟨rfl, trivial, trivial, rfl, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, eA, eB, eC, eI, decide_eq_true_eq, decide_eq_false_iff_not,
      not_not, and_true] at hcd
  · exact over_ st' (by omega) (by omega) hm hpc
  · exact absurd (ownPaged_page_lt hpg (t := X.t) (own_true2 ⟨by omega, by omega⟩))
      (by simp only [pageCells]; omega)
  · exact .done _ (.inl (pg_leaf H ht hA ok_NP2 ok_N_regs.2.2.1 ok_N_regs.2.2.2.1
      (own_true2 (by omega)) (by omega) (fl0 (by omega)) hm hpc))
  · exact over_ st' (by omega) (by omega) hm hpc
  · exact absurd (ownPaged_page_lt hpg (t := X.t) (own_true2 ⟨by omega, by omega⟩))
      (by simp only [pageCells]; omega)
  · exact .done _ (.inl (pg_leaf H ht hA ok_NP2 ok_N_regs.2.2.1 ok_N_regs.2.2.2.1
      (own_true2 (by omega)) (by omega) (fl0 (by omega)) hm hpc))
  · exact absurd (ownPaged_page_lt hpg (t := X.t) (own_true1 ⟨by omega, by omega⟩))
      (by simp only [pageCells]; omega)
  · exact .done _ (.inl (pg_leaf H ht hA ok_NP4 ok_N_regs.2.2.2.2.2.1
      ok_N_regs.2.2.2.2.2.2 (own_true1 (by omega)) (by omega) fl4 hm hpc))

end

end ProverX64V3Clmul.Execute.SegWalk.Set.Put
