module

public import ProverX64V3Clmul.Execute.SegWalk.Set.Put.Call
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Bump
public import ProverX64V3Clmul.Execute.SegWalk.Set.Put.Cert

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `put`: the event

From the cell stored (`stored`): an own cell to `linked` (`own_leaf`); any other's event pushed,
through `grow_one<Event>` when the events' `Vec` is full (`room_leaf`, `grow_leaf` to `grow`),
the new event's place (`grow_next`, to `evSlot`), the event and the length written
(`ev_next`, to `linked`).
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
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Runtime.LibcWitness (wordAt_of_write)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx}

omit [Host] in
/-- **The not-own test** (`testb %bpl, %bpl`): zero exactly for an own cell. -/
theorem flag_eval [Kraken.Labels] {env : Env} (h : Flag X env.vars) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.var 34) (.var 34)) (.lit 0)).eval env = X.s.own X.t := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.vars 34) (env.vars 34)) (BitVec.ofNat 64 0) = _
  have hm : ∀ x y : BitVec 64, BinOp.apply .and .W8 x y = ext .W8 (low .W8 x &&& low .W8 y) :=
    fun _ _ ↦ rfl
  have hl : low .W8 (env.vars 34) = if X.s.own X.t then 0#8 else 1#8 := h
  rw [hm, hl]
  cases X.s.own X.t <;> decide

/-- The events' words: capacity, pointer, length. -/
theorem ev_words {σ : RtState} {d : DataMem} {h : SegHdrs} {s : SegMem GPow} {tb : Option GPowHdr}
    (H : SegHeld σ d X.c.sa h s X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb) {env : Env}
    (hb : env.base 1 = X.c.sa) (hd : env.mem0 = d) :
    (Sym.load 1 0 8).eval env = BitVec.ofNat 64 h.x.events.cap.toNat ∧
      (Sym.load 1 8 8).eval env = h.x.events.ptr ∧
      (Sym.load 1 16 8).eval env = BitVec.ofNat 64 s.seg.events.size ∧
      s.seg.events.size ≤ h.x.events.cap.toNat := by
  have hv := H.full.seg.events
  subst hd
  refine ⟨load_word hb (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hv.1),
    ?_, load_word hb hv.2.2.1, hv.2.2.2⟩
  rw [load_word hb hv.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **An own cell: no event**, a leaf of `wT` at `linked`. -/
theorem own_leaf (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH stored (PT X) g st) (hown : X.s.own X.t = true)
    {st' : MachineState} (hm : Match (stored.envAt k g st.data) wT.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + 5387)) : AtP k X linked (PL X) st' := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hs3 : s3 X = s2 X := by unfold s3; simp only [hown, ↓reduceIte]
  have hg' : Gh X (gOf [] (stored.envAt k g st.data)) :=
    hg.over (lookup_none (ks := []) rfl (by simp))
  have hstep : Stepped X putFr (s3 X) (fun _ ↦ (cx X).state ≠ .written ∧
      gOf [] (stored.envAt k g st.data) 48 = BitVec.ofNat 64 (stateCode (cx X).state)) st'.data := by
    rw [hs3]
    exact stepped_keep H hst (cut_rsp (B := stored) (rest := []) rfl rfl hA hg)
      (hm.kept_ro hA.wf) (same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim ok_TL.1))
      s2_seg_own fun _ h ↦ ⟨h.1, h.2.1⟩
  exact ⟨_, hA.next (B := linked) (P' := PL X) (H' := NoH) hm hpc ok_TL.1 (fresh2_none (by decide))
    (fun q hq ↦ by cases hq)
    (fun q hq ↦ by cases hq)
    (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) ok_TL.2
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

omit [Host] in
/-- `PG`'s facts, at a step whose tables `h2` hold the stored machine, the length ghost `g 38`. -/
theorem pg_facts {g g' : Nat → BitVec 64} (hT : (cx X).state ≠ .written ∧
    g 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧ Flag X g) (hown : X.s.own X.t = false)
    (h48 : g' 48 = g 48) {h2 : SegHdrs} (h38 : g' 38 = BitVec.ofNat 64 (s2 X).seg.events.size)
    (hlt : (s2 X).seg.events.size < h2.x.events.cap.toNat) :
    X.s.own X.t = false ∧ (cx X).state ≠ .written ∧
      g' 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧
      g' 38 = BitVec.ofNat 64 (s2 X).seg.events.size ∧
      (s2 X).seg.events.size < h2.x.events.cap.toNat :=
  ⟨hown, hT.1, h48.trans hT.2.1, h38, hlt⟩

omit [Host] in
/-- The stored cell pushes no event. -/
theorem s2_events : (s2 X).seg.events.size = X.s.seg.events.size :=
  congrArg Array.size (((ProverAsm.Model.Segments.SegMem.setSlot_rest (s1 X) X.t (newCell X)).2.2.2.1).trans (ProverAsm.Model.Segments.SegMem.slot_events (s0 X) X.t))

/-- **Room for the event**, a leaf of `wT` at `grow`. -/
theorem room_leaf (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH stored (PT X) g st) (hown : X.s.own X.t = false)
    {st' : MachineState} (hm : Match (stored.envAt k g st.data) wT.S1 st'.data)
    (hroom : CmpOp.apply .eq .W64 ((Sym.load 1 16 8).eval (stored.envAt k g st.data))
      ((Sym.load 1 0 8).eval (stored.envAt k g st.data)) = false)
    (hpc : st'.pc = Host.addrOf (k + 5374)) : AtP k X grow (PG X) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hT⟩ := hA.p
  have hb1 : (stored.envAt k g st.data).base 1 = X.c.sa :=
    Env.base_eq (by rw [regions_eq (B := stored) (rest := []) rfl hg]; rfl)
  obtain ⟨ecap, -, elen, hle⟩ := ev_words hs.held hb1 rfl
  have hcap := hs.held.caps
  have hlt : (s2 X).seg.events.size < h2.x.events.cap.toNat := by
    rw [elen, ecap, eq64_eval, decide_eq_false_iff_not] at hroom
    refine Nat.lt_of_le_of_ne hle fun he ↦ hroom (by rw [he])
  have hg' : Gh X (gOf (σG wT.S1) (stored.envAt k g st.data)) :=
    hg.over (lookup_none (ks := [38]) rfl (by simp [keptGh]))
  have h38 : gOf (σG wT.S1) (stored.envAt k g st.data) 38 =
      BitVec.ofNat 64 (s2 X).seg.events.size := by
    show (rg wT.S1 .rbp).eval _ = _
    rw [ok_T_rbp.1, elen]
  have hstep := stepped_keep H (Q := fun h ↦ h = h2) (Q' := fun h ↦ X.s.own X.t = false ∧
      (cx X).state ≠ .written ∧
      gOf (σG wT.S1) (stored.envAt k g st.data) 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧
      gOf (σG wT.S1) (stored.envAt k g st.data) 38 = BitVec.ofNat 64 (s2 X).seg.events.size ∧
      (s2 X).seg.events.size < h.x.events.cap.toNat) ⟨σ2, h2, tb2, hs, rfl⟩
    (cut_rsp (B := stored) (rest := []) rfl rfl hA hg) (hm.kept_ro hA.wf)
    (same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim ok_TG.1))
    s2_seg_own
    fun _ e ↦ by
      subst e
      exact pg_facts (g' := gOf (σG wT.S1) (stored.envAt k g st.data)) hT hown rfl h38 hlt
  exact ⟨_, hA.next (B := grow) (P' := PG X) (H' := NoH) hm hpc ok_TG.1 (fresh2_none (by decide))
    (fun q hq ↦ by cases hq)
    (fun q hq ↦ by cases hq)
    (fun a ha ↦ .inl (covered_all (σ := σG wT.S1) (ex := []) (fun _ _ ↦ rfl) ok_TG.2
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-- **The events' `Vec` full: `grow_one<Event>`**, a leaf of `wT`, to `grow`, or a stop entry. `hfull`: the leaf's test. -/
theorem grow_leaf (hF : ρ.Full) (hI : HIn ρ (pctx X)) (hG : GrowOneE ρ
      ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 X.c.rt X.c.S) (H : PPre X)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH stored (PT X) g st) (hown : X.s.own X.t = false)
    {st1 : MachineState} (hm : Match (stored.envAt k g st.data) wT.S2 st1.data)
    (hfull : CmpOp.apply .eq .W64 ((Sym.load 1 16 8).eval (stored.envAt k g st.data)) ((Sym.load 1 0 8).eval (stored.envAt k g st.data)) = true)
    (hpc : Stop.Ok (stored.envAt k g st.data) k st1
      (.call ProverAsm.Statement.RawVec.eventGrowOneSym 5374)) :
    Eventually ρ.tr (fun st' ↦ AtP k X grow (PG X) st' ∨ ρ.Stp st') st1 := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  obtain ⟨σ0, h0, tb0, hs0, hT⟩ := hst
  obtain ⟨hok, hlim, hcov, hrsp, hrdi⟩ := ok_TGc
  have hreg := regions_eq (k := k) (B := stored) (rest := []) rfl hg (d := st.data)
  have hb1 : (stored.envAt k g st.data).base 1 = X.c.sa := Env.base_eq (by rw [hreg]; rfl)
  have hrdi1 : reg st1.data .rdi = X.c.sa + BitVec.ofNat 64 SegVec.events.off := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (stored.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [hb1]
    rfl
  have hcap : h0.x.events.cap.toNat = (s2 X).seg.events.size := by
    obtain ⟨ecap, -, elen, hle⟩ := ev_words hs0.held hb1 rfl
    rw [elen, ecap, eq64_eval, decide_eq_true_iff] at hfull
    have e := congrArg BitVec.toNat hfull
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle h0.x.events.cap.isLt), Nat.mod_eq_of_lt h0.x.events.cap.isLt] at e
    exact e.symm
  have hfit := hI.room.eventsFit (n := 0) s2_events hcap
  have hS := growVec_seg .events hG
  have hg' : Gh X (gC (σG wT.S2) [] [] (stored.envAt k g st.data) st1.data) :=
    hg.over (lookup_none (ks := [38]) rfl (by simp [keptGh]))
  refine (seg_call hF hI (B := grow) H rfl rfl rfl rfl hA hg hdf
    (Q := fun h ↦ h = h0 ∧ _) ⟨σ0, h0, tb0, hs0, rfl, hT⟩
    (cut_rsp (B := stored) (rest := []) rfl rfl hA hg)
    s2_seg_own hm hpc rfl hok hlim hcov hrsp
    (Pc := fun σ2 h2 tb2 m ↦ (SegCallPre X.c.rt X.c.S σ2 X.c.sa h2 (s2 X) X.c.pg X.c.pgt X.c.ga
      X.c.n X.c.gh tb2 m ∧ reg m .rdi = X.c.sa + BitVec.ofNat 64 SegVec.events.off) ∧
      GrowIn ρ σ2 X.c.S SegVec.events.size (SegVec.events.hdr h2.x) m)
    (Qc := fun σ2 h2 tb2 m m' ↦ SegCallPost X.c.rt X.c.S σ2 X.c.sa h2 (s2 X) X.c.pg X.c.pgt X.c.ga
      X.c.n X.c.gh tb2 (s2 X) (fun _ ↦ False) (fun h' _ ↦ GrownVec .events h2 (s2 X).seg h') m m')
    (P' := PG X)
    (fun σ2 h2 tb2 m hm' ↦ hS σ2 X.c.sa h2 (s2 X) X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2 m hm')
    (fun σ2 h2 tb2 hq _ hpre hr ↦ ⟨⟨hpre, hrdi1⟩,
      hI.growIn (H.on.held.disj.1 _ List.mem_cons_self) hr .events hrdi1 hpre.toSegOn hs0.g (hq.1 ▸ hfit)⟩) ?_).monoR fun _ h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  rintro σ2 h2 tb2 d2 ⟨rfl, -⟩ hq
  refine ⟨s2 X, _, hq, fun σ3 h3 tb3 hs3 hret hdf2 ↦ ⟨hg', fresh2_none (by decide), hg', hdf2,
    σ3, h3, tb3, hs3, ?_⟩⟩
  obtain ⟨y, rfl, -, hlty⟩ := hret
  obtain ⟨-, -, elen, -⟩ := ev_words hs0.held hb1 rfl
  refine pg_facts (g' := gC (σG wT.S2) [] [] (stored.envAt k g st.data) d2)
    (h2 := SegVec.events.setHdr h2 y) hT hown rfl ?_ hlty
  show (rg wT.S2 .rbp).eval _ = _
  rw [ok_T_rbp.2, elen]

/-- **The event's place**: from `grow`, the new event's 32 bytes in the events' block
(`evSlot`). -/
theorem grow_next (hR : ρ.Ok) (hI : HIn ρ (pctx X)) (hp : Placed code k) (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH grow (PG X) g st) :
    Eventually ρ.tr (AtP k X evSlot (PV X)) st := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hown, hw, h48, h38, hlt⟩ := hA.p
  refine At2.walkE hR hp hA (cut0 (B := grow) hR hI rfl hA.p.1 _) wG ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hb1 : (grow.envAt k g st.data).base 1 = X.c.sa :=
    Env.base_eq (by rw [regions_eq (B := grow) (rest := []) rfl hg]; rfl)
  obtain ⟨-, eptr, -, -⟩ := ev_words hs.held hb1 rfl
  have hblk := events_block hlt
  have hnwB : NoWrap h2.x.events.ptr (32 * h2.x.events.cap.toNat) :=
    hs.held.disj.1 _ (mem_segRegions hblk)
  have hoff : 32 * (s2 X).seg.events.size + 32 ≤ 32 * h2.x.events.cap.toNat := by omega
  have hsz : 32 * (s2 X).seg.events.size < 2 ^ 64 := by
    unfold NoWrap at hnwB; omega
  -- The new event's place, `ptr + 32 · len`.
  have hshl : BinOp.apply .shl .W64 (g 38) (BitVec.ofNat 64 5) =
      BitVec.ofNat 64 (32 * (s2 X).seg.events.size) := by
    rw [h38]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_shiftLeft,
      shiftCount, shiftMask]
    rw [show (BitVec.setWidth 8 (BitVec.ofNat 64 5)).toNat &&& 63 = 5 from rfl,
      FrameAddress.toNat_ofNat_lt (by omega), FrameAddress.toNat_ofNat_lt hsz, Nat.shiftLeft_eq]
    omega
  have h39 : gOf (σV wG.S0) (grow.envAt k g st.data) 39 = h2.x.events.ptr := by
    show (rg wG.S0 .rax).eval _ = _
    rw [ok_G_regs.1, eptr]
  have h23 : gOf (σV wG.S0) (grow.envAt k g st.data) 23 =
      h2.x.events.ptr + BitVec.ofNat 64 (32 * (s2 X).seg.events.size) := by
    show (mkAdd64 (rg wG.S0 .rax) (rg wG.S0 .rcx)).eval _ = _
    rw [eval_mkAdd64, ok_G_regs.1, ok_G_regs.2, eptr]
    show _ + BinOp.apply .shl .W64 (g 38) (BitVec.ofNat 64 5) = _
    rw [hshl]
  have hg' : Gh X (gOf (σV wG.S0) (grow.envAt k g st.data)) :=
    hg.over (lookup_none (ks := [23, 39]) rfl (by simp [keptGh]))
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hF := (FrameOk.of_step H.on H.frame H.lk hs).1
  have hfr : Fresh2 X.m st'.data (Out (pctx X)) evSlot
      (gOf (σV wG.S0) (grow.envAt k g st.data)) 2 := by
    refine fresh3 (B := evSlot) (j := 23) (n := 32) rfl hg' ?_ ?_ ?_ ?_
      (fun h ↦ absurd (by decide) h) ?_
    all_goals rw [h23]
    · exact fun i hi ↦ hk _ (mapped_sub (hs.held.live _ hblk).2.1 hoff i hi)
    · exact noWrap_sub hnwB hoff (by decide)
    · exact apart_sub hnwB hoff (by decide) (apart_symm (hF.seg _ (mem_segRegions hblk)))
    · exact apart_sub hnwB hoff (by decide)
        (apart_symm ((List.pairwise_cons.1 hs.held.disj.2).1
          (h2.x.events.ptr, 32 * h2.x.events.cap.toNat) (by simp [hblk])))
    · intro _ i hi
      exact (blocks_out hs ⟨_, hblk, inRange_sub hnwB hoff (inRange_add hi)⟩).imp_right
        Option.isNone_iff_eq_none.mp
  have hstep := stepped_keep H (Q := fun h ↦ h = h2) (Q' := fun h ↦ X.s.own X.t = false ∧
      (cx X).state ≠ .written ∧
      gOf (σV wG.S0) (grow.envAt k g st.data) 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧
      gOf (σV wG.S0) (grow.envAt k g st.data) 38 = BitVec.ofNat 64 (s2 X).seg.events.size ∧
      (s2 X).seg.events.size < h.x.events.cap.toNat ∧
      gOf (σV wG.S0) (grow.envAt k g st.data) 39 = h.x.events.ptr ∧
      gOf (σV wG.S0) (grow.envAt k g st.data) 23 =
        h.x.events.ptr + BitVec.ofNat 64 (32 * (s2 X).seg.events.size))
    ⟨σ2, h2, tb2, hs, rfl⟩ (cut_rsp (B := grow) (rest := []) rfl rfl hA hg) hk
    (same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim ok_GV.1))
    s2_seg_own
    fun _ e ↦ by subst e; exact ⟨hown, hw, h48, h38, hlt, h39, h23⟩
  refine .done _ ⟨_, hA.next (B := evSlot) (P' := PV X) (H' := NoH) hm hpc ok_GV.1 hfr ?_
    (fun q hq ↦ by cases hq)
    (fun a ha ↦ .inl (covered_all (σ := σV wG.S0) (ex := []) (fun _ _ ↦ rfl) ok_GV.2
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩
  -- The event's alias: the events' pointer plus `32 · len`.
  intro q hq'
  simp only [evSlot, mkCut, List.mem_singleton] at hq'
  subst hq'
  show evSym.eval _ = _ + BitVec.ofInt 64 0
  rw [base2 (k := k) (B := evSlot) (j := 23) (n := 32) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero]
  show (mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))).eval _ = _
  rw [eval_mkAdd64]
  show gOf (σV wG.S0) (grow.envAt k g st.data) 39 +
    BinOp.apply .shl .W64 (gOf (σV wG.S0) (grow.envAt k g st.data) 38) (BitVec.ofNat 64 5) = _
  rw [h39, h23, show gOf (σV wG.S0) (grow.envAt k g st.data) 38 = g 38 from rfl, hshl]

/-- **The event pushed**: from `evSlot`, the event `Put(c, v)` and the length plus one written,
to `linked`. -/
theorem ev_next (hR : ρ.Ok) (hI : HIn ρ (pctx X)) (H : PPre X) (ht : X.t = X.ac) {g : Nat → BitVec 64} {st : MachineState}
    (hp : Placed code k) (hA : At2 k X.m 8 (Out (pctx X)) NoH evSlot (PV X) g st) :
    Eventually ρ.tr (AtP k X linked (PL X)) st := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hown, hw, h48, h38, hlt, h39, h23⟩ := hA.p
  refine At2.walkE hR hp hA (cut_ev hR hI hA.p) wV ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hc : X.t < 2 ^ 28 := ht ▸ H.mid.acLt
  have hreg := regions_eq (k := k) (B := evSlot) (rest := [(23, 32)]) rfl hg (d := st.data)
  have hb1 : (evSlot.envAt k g st.data).regions[1]? = some (X.c.sa, 272) := by rw [hreg]; rfl
  have hb2 : (evSlot.envAt k g st.data).regions[2]? = some (g 23, 32) := by rw [hreg]; rfl
  have hblk := events_block hlt
  have hnwB : NoWrap h2.x.events.ptr (32 * h2.x.events.cap.toNat) :=
    hs.held.disj.1 _ (mem_segRegions hblk)
  have hsz : 32 * (s2 X).seg.events.size + 32 ≤ 32 * h2.x.events.cap.toNat := by omega
  have hnwS : NoWrap X.c.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hnw23 : NoWrap (g 23) 32 := hA.wf.noWrap 2 (g 23) 32 hb2
  -- The walk wrote the length and the event.
  have hwY : SameOutside st.data.dmem st'.data.dmem (fun p ↦ InRange (X.c.sa + 16#64) 8 p ∨
      InRange (h2.x.events.ptr + BitVec.ofNat 64 (32 * (s2 X).seg.events.size)) 32 p) :=
    fun p hp ↦ hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim ok_VL.1) p fun h ↦ hp (by
      obtain ⟨q, hq, b, sz, hb, h1, h2'⟩ := h
      simp only [limEv, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl (inLim_range hb1 hnwS (by decide) ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2'⟩)
      · refine .inr ?_
        rw [← h23]
        have := inLim_range (r := 2) (lo := 0) (hi := 32) hb2 hnw23 le_rfl
          ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2'⟩
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)
  have hv : ∀ (j : Nat) (x : UInt64), g j = x.toBitVec →
      ((Sym.var j).eval (evSlot.envAt k g st.data)).toNat % 256 ^ 8 = x.toNat := fun j x h ↦ by
    show (g j).toNat % 2 ^ 64 = x.toBitVec.toNat
    rw [h]
    exact Nat.mod_eq_of_lt x.toBitVec.isLt
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := ok_V_push
  have hlen : WordAt st'.data.dmem (X.c.sa + 16#64) 8 ((s2 X).seg.events.size + 1) := by
    refine wordAt_of_write hm hb1 (o := 16) (n := 8) (by decide) p0 ?_
    show (BinOp.apply .add .W64 (g 38) (BitVec.ofNat 64 1)).toNat % 2 ^ 64 = _
    have hl : (s2 X).seg.events.size + 1 < 2 ^ 64 := by unfold NoWrap at hnwB; omega
    rw [h38, Nat.mod_eq_of_lt (BitVec.isLt _)]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add]
    rw [FrameAddress.toNat_ofNat_lt (by omega), FrameAddress.toNat_ofNat_lt (by decide),
      Nat.mod_eq_of_lt hl]
  have he : EventAt st'.data.dmem
      (h2.x.events.ptr + BitVec.ofNat 64 (32 * (s2 X).seg.events.size)) (.put X.t X.v) := by
    rw [← h23]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := wordAt_of_write hm hb2 (o := 0) (n := 4) (by decide) p1 (x := 0) rfl
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · refine wordAt_of_write hm hb2 (o := 4) (n := 4) (by decide) p2 ?_
      show (UnOp.apply .trunc .W32 (g 33)).toNat % 2 ^ 32 = X.t
      rw [hg.t]
      simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
      rw [FrameAddress.toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    · exact wordAt_of_write hm hb2 (o := 8) (n := 8) (by decide) p3 (hv 30 _ hg.v0)
    · exact wordAt_of_write hm hb2 (o := 16) (n := 8) (by decide) p4 (hv 31 _ hg.v1)
    · exact wordAt_of_write hm hb2 (o := 24) (n := 8) (by decide) p5 (hv 32 _ hg.v2)
  have hs3 : s3 X = (s2 X).event (.put X.t X.v) := by
    unfold s3; rw [hown]; rfl
  have hY : ∀ p, (InRange (X.c.sa + 16#64) 8 p ∨
      InRange (h2.x.events.ptr + BitVec.ofNat 64 (32 * (s2 X).seg.events.size)) 32 p) →
      ∃ r ∈ segRegions X.c.sa X.c.ga X.c.pgt X.c.n X.c.pg h2 X.c.gh (s2 X).mem.g,
        InRange r.1 r.2 p ∧ (InRange X.c.sa segBytes p ∨ InRegions h2.blocks p) := by
    rintro p (hp | hp)
    · have := inRange_of_off hnwS (o := 16) (k := 8) (by decide) hp
      exact ⟨_, List.mem_cons_self, this, .inl this⟩
    · have := inRange_sub hnwB hsz hp
      exact ⟨_, mem_segRegions hblk, this, .inr ⟨_, hblk, this⟩⟩
  have hstep : Stepped X putFr (s3 X) (fun _ ↦ (cx X).state ≠ .written ∧
      gOf [] (evSlot.envAt k g st.data) 48 = BitVec.ofNat 64 (stateCode (cx X).state)) st'.data := by
    rw [hs3]
    refine stepped_write' H (Q := fun h ↦ h = h2) ⟨σ2, h2, tb2, hs, rfl⟩
      (cut_rsp (B := evSlot) (rest := [(23, 32)]) rfl rfl hA hg) hk hwY ?_ rfl
      s2_seg_own
      (fun p hp ↦ by
        obtain ⟨r, hr, hin, -⟩ := hY p hp; exact hs.held.isSome_of_regions ⟨r, hr, hin⟩)
    intro σ3 h3 tb3 hs3' e
    subst e
    refine ⟨fun p hp ↦ .inl ?_, fun p hp ↦ ?_, fun l hl i hi hp ↦ ?_, h3, rfl, fun _ h ↦ h,
      hs3'.held.event hk hlt (fun p _ h1 h2' ↦ hwY p fun h ↦ h.elim h1 h2') hlen he, hw, h48⟩
    · obtain ⟨-, -, -, h⟩ := hY p hp
      exact h.elim (fun h ↦ .inl h) fun h ↦ .inr (.inl h)
    · obtain ⟨r, hr, hin, -⟩ := hY p hp
      exact hs3'.held.notOwned p ⟨r, hr, hin⟩
    · obtain ⟨r, hr, hin, -⟩ := hY _ hp
      exact hs3'.held.got r hr l hl i hi hin
  have hg' : Gh X (gOf [] (evSlot.envAt k g st.data)) :=
    hg.over (lookup_none (ks := []) rfl (by simp))
  refine .done _ ⟨_, at2_nextO (B := linked) (P' := PL X) (H' := NoH) hA hm hpc ok_VL.1
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (fun q hq ↦ by cases hq) ?_
    ⟨hg', hm.df.trans hdf, hstep⟩⟩
  rintro a (ha | ha)
  · obtain ⟨q, hq, b, sz, hb, h1, h2'⟩ := ha
    have hq' : q ∈ dirtyRs ++ [(1, 16, 24)] ∨ q = (2, 0, 32) := by
      simp only [evSlot, mkCut, limEv, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hq ⊢
      tauto
    rcases hq' with hq' | rfl
    · exact .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) ok_VL.2
        ⟨q, hq', b, sz, hb, h1, h2'⟩)
    · rw [hb2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr (.inr (born_out hA (r := 2) (by decide) hb2 (by omega) h2'))
  · exact ha.elim

/-- **The event `Put`**: from the cell stored, an own cell to `linked`; any other's event pushed
(through `grow_one<Event>` if the events' `Vec` is full), then `linked`; or a stop entry in
`grow_one`. -/
theorem stored_next (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ (pctx X)) (hp : Placed code k)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.c.rt X.c.S) (H : PPre X) (ht : X.t = X.ac) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH stored (PT X) g st) :
    Eventually ρ.tr (fun st' ↦ AtP k X linked (PL X) st' ∨ ρ.Stp st') st := by
  have hfl : Flag X (stored.envAt k g st.data).vars := hA.p.2.2.choose_spec.choose_spec.choose_spec.2.2.2
  have eF := flag_eval hfl
  -- From `grow`, the event's place, then the event.
  have fromGrow : ∀ st', AtP k X grow (PG X) st' →
      Eventually ρ.tr (fun st' ↦ AtP k X linked (PL X) st' ∨ ρ.Stp st') st' :=
    fun st' ⟨_, hG'⟩ ↦ ((grow_next hR hI hp H hG').bindR fun st'' ⟨_, hV⟩ ↦ ev_next hR hI H ht hp hV).monoR
      fun _ h ↦ .inl h
  refine At2.walkE hR hp hA (cut0 (B := stored) hR hI rfl hA.p.1 _) wT ⟨trivial, trivial, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ <;>
    intro st' ⟨hm, hcd, hpc⟩ <;> simp only [CondsOk, AllOf, eF, and_true] at hcd
  · exact .done _ (.inl (own_leaf H hA hcd hm hpc))
  · simp only [SBool.eval, Bool.not_eq_eq_eq_not, Bool.not_true] at hcd
    have hown : X.s.own X.t = false := by simpa using hcd.2
    exact fromGrow st' (room_leaf H hA hown hm hcd.1 hpc)
  · have hown : X.s.own X.t = false := by simpa using hcd.2
    simp only [SBool.eval, Bool.not_eq_eq_eq_not, Bool.not_false] at hcd
    exact (grow_leaf hF hI hG H hA hown hm hcd.1 hpc).bindR fun st'' h ↦
      h.elim (fromGrow st'') fun h ↦ .done _ (.inr h)

end

end ProverX64V3Clmul.Execute.SegWalk.Set.Put
