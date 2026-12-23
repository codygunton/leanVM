module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.StepsC
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Bump

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), the loop: the event

From the cell stored (`stored`): an own cell to `linked` (`own_leaf`); any other's event pushed,
through `grow_one<Event>` when the events' `Vec` is full (`room_leaf` to `grow`; `grow_leaf` to
`gret`, then `gret_grow`), the new event's place (`grow_next`, to `evSlot`), the event and the
length written (`ev_next`, to `linked`). As `Arith/Put/StepsT.lean`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (load_word inLim_range eq64_eval same_of_nil
  at2_nextO mapped_sub noWrap_sub apart_sub inRange_add inRange_sub)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Runtime.LibcWitness (wordAt_of_write)

public section

variable [Host] {k : Nat} {X : PCtx}

omit [Host] in
/-- **The not-own test** (`testb %r14b, %r14b`): zero exactly for an own cell. -/
theorem flag_eval [Kraken.Labels] {env : Env} (h : PutKit.Flag X env.vars) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.var 34) (.var 34)) (.lit 0)).eval env = X.d.s.own X.t := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.vars 34) (env.vars 34)) (BitVec.ofNat 64 0) = _
  have hm : ∀ x y : BitVec 64, BinOp.apply .and .W8 x y = ext .W8 (low .W8 x &&& low .W8 y) :=
    fun _ _ ↦ rfl
  have hl : low .W8 (env.vars 34) = if X.d.s.own X.t then 0#8 else 1#8 := h
  rw [hm, hl]
  cases X.d.s.own X.t <;> decide

/-- The events' words: capacity, pointer, length. -/
theorem ev_words {σ : RtState} {d : DataMem} {h : SegHdrs} {s : SegMem GPow} {tb : Option GPowHdr}
    (H : SegHeld σ d X.d.sa h s X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb) {env : Env}
    (hb : env.base 1 = X.d.sa) (hd : env.mem0 = d) :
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
theorem own_leaf (H : BPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH stored (PT X fr) g st) (hown : X.d.s.own X.t = true)
    {st' : MachineState} (hm : Match (stored.envAt k g st.data) wT.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + 2946)) : AtP k X linked (PL X fr) st' := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hs3 : s3 X = s2 X := by unfold s3; simp only [hown, ↓reduceIte]
  have hg' : Gh X (gOf [] (stored.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := []) rfl (by decide))
  have hstep : Stepped X fr (s3 X) (fun _ ↦ (cx X).state ≠ .written ∧
      gOf [] (stored.envAt k g st.data) 48 = BitVec.ofNat 64 (stateCode (cx X).state)) st'.data := by
    rw [hs3]
    exact stepped_keep H.toHFrame hst (cut_rsp (B := stored) (rest := []) rfl rfl hA hg)
      (hm.kept_ro hA.wf) (same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim ok_TL.1))
      s2_seg_own fun _ h ↦ ⟨h.1, h.2.1⟩
  exact ⟨_, hA.next (B := linked) (P' := PL X fr) (H' := NoH) hm hpc ok_TL.1
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (bounds_ok H.align (by
      rw [(base_rs (k := k) (B := linked) (rest := []) rfl).1]; exact hg'.base)
      (os := [56, 200]) (by decide))
    (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) ok_TL.2
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

omit [Host] in
/-- `PG`'s facts, at a step whose tables `h2` hold the stored machine, the length ghost `g 38`. -/
theorem pg_facts {g g' : Nat → BitVec 64} (hT : (cx X).state ≠ .written ∧
    g 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧ PutKit.Flag X g)
    (hown : X.d.s.own X.t = false)
    (h48 : g' 48 = g 48) {h2 : SegHdrs} (h38 : g' 38 = BitVec.ofNat 64 (s2 X).seg.events.size)
    (hlt : (s2 X).seg.events.size < h2.x.events.cap.toNat) :
    X.d.s.own X.t = false ∧ (cx X).state ≠ .written ∧
      g' 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧
      g' 38 = BitVec.ofNat 64 (s2 X).seg.events.size ∧
      (s2 X).seg.events.size < h2.x.events.cap.toNat :=
  ⟨hown, hT.1, h48.trans hT.2.1, h38, hlt⟩

/-- **Room for the event**, a leaf of `wT` at `grow`. -/
theorem room_leaf (H : BPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH stored (PT X fr) g st) (hown : X.d.s.own X.t = false)
    {st' : MachineState} (hm : Match (stored.envAt k g st.data) wT.S1 st'.data)
    (hroom : CmpOp.apply .eq .W64 ((Sym.load 1 16 8).eval (stored.envAt k g st.data))
      ((Sym.load 1 0 8).eval (stored.envAt k g st.data)) = false)
    (hpc : st'.pc = Host.addrOf (k + 2934)) : AtP k X grow (PG X fr) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hT⟩ := hA.p
  have hb1 : (stored.envAt k g st.data).base 1 = X.d.sa :=
    Env.base_eq (by rw [regions_eq (B := stored) (rest := []) rfl hg]; rfl)
  obtain ⟨ecap, -, elen, hle⟩ := ev_words hs.held hb1 rfl
  have hlt : (s2 X).seg.events.size < h2.x.events.cap.toNat := by
    rw [elen, ecap, eq64_eval, decide_eq_false_iff_not] at hroom
    refine Nat.lt_of_le_of_ne hle fun he ↦ hroom (by rw [he])
  have hg' : Gh X (gOf (σG wT.S1) (stored.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := [38]) rfl (by decide))
  have h38 : gOf (σG wT.S1) (stored.envAt k g st.data) 38 =
      BitVec.ofNat 64 (s2 X).seg.events.size := by
    show (rg wT.S1 .r14).eval _ = _
    rw [ok_T_r14.1, elen]
  have hstep := stepped_keep H.toHFrame (Q := fun h ↦ h = h2) (Q' := fun h ↦ X.d.s.own X.t = false ∧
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
  exact ⟨_, hA.next (B := grow) (P' := PG X fr) (H' := NoH) hm hpc ok_TG.1
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (bounds_ok H.align (by
      rw [(base_rs (k := k) (B := grow) (rest := []) rfl).1]; exact hg'.base)
      (os := [56, 200]) (by decide))
    (fun a ha ↦ .inl (covered_all (σ := σG wT.S1) (ex := []) (fun _ _ ↦ rfl) ok_TG.2
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-- **The events' `Vec` full: `grow_one<Event>`**, a leaf of `wT`, to `gret`, or a stop entry. -/
theorem grow_leaf (hG : ProverAsm.Statement.RawVec.GrowOneSpecFor
      ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 X.d.rt X.d.S) (H : BPre X)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH stored (PT X fr) g st) (hown : X.d.s.own X.t = false)
    {st1 : MachineState} (hm : Match (stored.envAt k g st.data) wT.S2 st1.data)
    (hpc : Stop.Ok (stored.envAt k g st.data) k st1
      (.call ProverAsm.Statement.RawVec.eventGrowOneSym 3039)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtP k X gret (PG X fr) st' ∨ AtStop st') st1 := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  obtain ⟨σ0, h0, tb0, hs0, hT⟩ := hst
  obtain ⟨hok, hlim, hcov, hrsp, hrdi⟩ := ok_TGc
  have hreg := regions_eq (k := k) (B := stored) (rest := []) rfl hg (d := st.data)
  have hb1 : (stored.envAt k g st.data).base 1 = X.d.sa := Env.base_eq (by rw [hreg]; rfl)
  have hrdi1 : reg st1.data .rdi = X.d.sa + BitVec.ofNat 64 SegVec.events.off := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (stored.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [hb1]
    rfl
  have hS := growVec_seg .events hG
  have hg' : Gh X (gC (σG wT.S2) [] [] (stored.envAt k g st.data) st1.data) :=
    hg.overC H.ex (lookup_none (ks := [38]) rfl (by decide)) (fun q hq ↦ by cases hq)
  refine (seg_call (B := gret) (rest := []) H.toHFrame (frIn_of H.toHFrame (fr := fr) (by decide))
    rfl rfl rfl rfl (os := [56, 200]) (by decide) rfl hA hg hdf
    (Q := fun h ↦ h = h0 ∧ _) ⟨σ0, h0, tb0, hs0, rfl, hT⟩
    (cut_rsp (B := stored) (rest := []) rfl rfl hA hg)
    s2_seg_own hm hpc rfl hok hlim hcov hrsp
    (Pc := fun σ2 h2 tb2 m ↦ SegCallPre X.d.rt X.d.S σ2 X.d.sa h2 (s2 X) X.d.pg X.d.pgt X.d.ga
      X.d.n X.d.gh tb2 m ∧ reg m .rdi = X.d.sa + BitVec.ofNat 64 SegVec.events.off)
    (Qc := fun σ2 h2 tb2 m m' ↦ SegCallPost X.d.rt X.d.S σ2 X.d.sa h2 (s2 X) X.d.pg X.d.pgt X.d.ga
      X.d.n X.d.gh tb2 (s2 X) (fun _ ↦ False) (fun h' _ ↦ GrownVec .events h2 (s2 X).seg h') m m')
    (P' := PG X fr)
    (fun σ2 h2 tb2 m hm' ↦ hS σ2 X.d.sa h2 (s2 X) X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 m hm')
    (fun σ2 h2 tb2 _ hpre ↦ ⟨hpre, hrdi1⟩) ?_).mono fun _ h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  rintro σ2 h2 tb2 d2 ⟨rfl, -⟩ hq
  refine ⟨s2 X, _, hq, fun σ3 h3 tb3 hs3 hret hdf2 ↦ ⟨hg', fresh2_none (by decide), hg', hdf2,
    σ3, h3, tb3, hs3, ?_⟩⟩
  obtain ⟨y, rfl, -, hlty⟩ := hret
  obtain ⟨-, -, elen, -⟩ := ev_words hs0.held hb1 rfl
  refine pg_facts (g' := gC (σG wT.S2) [] [] (stored.envAt k g st.data) d2)
    (h2 := SegVec.events.setHdr h2 y) hT hown rfl ?_ hlty
  show (rg wT.S2 .r14).eval _ = _
  rw [ok_T_r14.2, elen]

/-- **Back from `grow_one`**: from `gret`, to `grow`, nothing written. -/
theorem gret_grow (hp : Placed code k) (H : BPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH gret (PG X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X grow (PG X fr)) st := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  refine hA.walk hp wR ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hg' : Gh X (gOf [] (gret.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := []) rfl (by decide))
  exact .done _ ⟨_, hA.next (B := grow) (P' := PG X fr) (H' := NoH) hm hpc ok_RG.1
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (bounds_ok H.align (by
      rw [(base_rs (k := k) (B := grow) (rest := []) rfl).1]; exact hg'.base)
      (os := [56, 200]) (by decide))
    (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) ok_RG.2
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, stepped_keep H.toHFrame hst
      (cut_rsp (B := gret) (rest := []) rfl rfl hA hg) (hm.kept_ro hA.wf)
      (same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim ok_RG.1)) s2_seg_own fun _ h ↦ h⟩⟩

/-- **The event's place**: from `grow`, the new event's 32 bytes in the events' block
(`evSlot`). -/
theorem grow_next (hp : Placed code k) (H : BPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH grow (PG X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X evSlot (PV X fr)) st := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hown, hw, h48, h38, hlt⟩ := hA.p
  refine hA.walk hp wG ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hb1 : (grow.envAt k g st.data).base 1 = X.d.sa :=
    Env.base_eq (by rw [regions_eq (B := grow) (rest := []) rfl hg]; rfl)
  obtain ⟨-, eptr, -, -⟩ := ev_words hs.held hb1 rfl
  have hblk := Arith.Put.events_block hlt
  have hnwB : NoWrap h2.x.events.ptr (32 * h2.x.events.cap.toNat) :=
    hs.held.disj.1 _ (mem_segRegions hblk)
  have hoff : 32 * (s2 X).seg.events.size + 32 ≤ 32 * h2.x.events.cap.toNat := by omega
  have hsz : 32 * (s2 X).seg.events.size < 2 ^ 64 := by
    unfold NoWrap at hnwB; omega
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
    hg.over H.ex (lookup_none (ks := [23, 39]) rfl (by decide))
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hF := (FrameOk.of_step H.on H.frame H.lookupsOff hs).1
  have hfr : Fresh2 X.d.m0 st'.data (Out X.d) evSlot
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
  have hstep := stepped_keep H.toHFrame (Q := fun h ↦ h = h2) (Q' := fun h ↦ X.d.s.own X.t = false ∧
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
  refine .done _ ⟨_, hA.next (B := evSlot) (P' := PV X fr) (H' := NoH) hm hpc ok_GV.1 hfr ?_
    (bounds_ok H.align (by
      rw [(base_rs (k := k) (B := evSlot) (rest := [(23, 32)]) rfl).1]; exact hg'.base)
      (os := [56, 200]) (by decide))
    (fun a ha ↦ .inl (covered_all (σ := σV wG.S0) (ex := []) (fun _ _ ↦ rfl) ok_GV.2
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩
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

/-- **The event pushed**: from `evSlot`, the event `Put(t, v)` and the length plus one written,
to `linked`. -/
theorem ev_next (hp : Placed code k) (H : BPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH evSlot (PV X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X linked (PL X fr)) st := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hown, hw, h48, h38, hlt, h39, h23⟩ := hA.p
  refine hA.walk hp wV ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hc : X.t < 2 ^ 28 := H.tlt
  have hreg := regions_eq (k := k) (B := evSlot) (rest := [(23, 32)]) rfl hg (d := st.data)
  have hb1 : (evSlot.envAt k g st.data).regions[1]? = some (X.d.sa, 272) := by rw [hreg]; rfl
  have hb2 : (evSlot.envAt k g st.data).regions[2]? = some (g 23, 32) := by rw [hreg]; rfl
  have hblk := Arith.Put.events_block hlt
  have hnwB : NoWrap h2.x.events.ptr (32 * h2.x.events.cap.toNat) :=
    hs.held.disj.1 _ (mem_segRegions hblk)
  have hsz : 32 * (s2 X).seg.events.size + 32 ≤ 32 * h2.x.events.cap.toNat := by omega
  have hnwS : NoWrap X.d.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hnw23 : NoWrap (g 23) 32 := hA.wf.noWrap 2 (g 23) 32 hb2
  have hwY : SameOutside st.data.dmem st'.data.dmem (fun p ↦ InRange (X.d.sa + 16#64) 8 p ∨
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
  have hlen : WordAt st'.data.dmem (X.d.sa + 16#64) 8 ((s2 X).seg.events.size + 1) := by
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
    · exact wordAt_of_write hm hb2 (o := 16) (n := 8) (by decide) p4 (zero_lane H.v1)
    · exact wordAt_of_write hm hb2 (o := 24) (n := 8) (by decide) p5 (zero_lane H.v2)
  have hs3 : s3 X = (s2 X).event (.put X.t X.v) := by
    unfold s3; rw [hown]; rfl
  have hY : ∀ p, (InRange (X.d.sa + 16#64) 8 p ∨
      InRange (h2.x.events.ptr + BitVec.ofNat 64 (32 * (s2 X).seg.events.size)) 32 p) →
      ∃ r ∈ segRegions X.d.sa X.d.ga X.d.pgt X.d.n X.d.pg h2 X.d.gh (s2 X).mem.g,
        InRange r.1 r.2 p ∧ (InRange X.d.sa segBytes p ∨ InRegions h2.blocks p) := by
    rintro p (hp | hp)
    · have := inRange_of_off hnwS (o := 16) (k := 8) (by decide) hp
      exact ⟨_, List.mem_cons_self, this, .inl this⟩
    · have := inRange_sub hnwB hsz hp
      exact ⟨_, mem_segRegions hblk, this, .inr ⟨_, hblk, this⟩⟩
  have hstep : Stepped X fr (s3 X) (fun _ ↦ (cx X).state ≠ .written ∧
      gOf [] (evSlot.envAt k g st.data) 48 = BitVec.ofNat 64 (stateCode (cx X).state)) st'.data := by
    rw [hs3]
    refine stepped_write' H.toHFrame (Q := fun h ↦ h = h2) ⟨σ2, h2, tb2, hs, rfl⟩
      (cut_rsp (B := evSlot) (rest := [(23, 32)]) rfl rfl hA hg) hk hwY ?_ rfl
      s2_seg_own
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
    hg.over H.ex (lookup_none (ks := []) rfl (by decide))
  refine .done _ ⟨_, at2_nextO (B := linked) (P' := PL X fr) (H' := NoH) hA hm hpc ok_VL.1
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (bounds_ok H.align (by
      rw [(base_rs (k := k) (B := linked) (rest := []) rfl).1]; exact hg'.base)
      (os := [56, 200]) (by decide)) ?_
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
theorem stored_next (hp : Placed code k)
    (hG : ProverAsm.Statement.RawVec.GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (H : BPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH stored (PT X fr) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtP k X linked (PL X fr) st' ∨ AtStop st') st := by
  have hfl : PutKit.Flag X (stored.envAt k g st.data).vars :=
    hA.p.2.2.choose_spec.choose_spec.choose_spec.2.2.2
  have eF := flag_eval hfl
  have fromGrow : ∀ st', AtP k X grow (PG X fr) st' →
      Eventually (step1 Host.exe) (fun st' ↦ AtP k X linked (PL X fr) st' ∨ AtStop st') st' :=
    fun st' ⟨_, hG'⟩ ↦ ((grow_next hp H hG').bind fun st'' ⟨_, hV⟩ ↦ ev_next hp H hV).mono
      fun _ h ↦ .inl h
  refine hA.walk hp wT ⟨trivial, trivial, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ <;>
    intro st' ⟨hm, hcd, hpc⟩ <;> simp only [CondsOk, AllOf, eF, and_true] at hcd
  · exact .done _ (.inl (own_leaf H hA hcd hm hpc))
  · simp only [SBool.eval, Bool.not_eq_eq_eq_not, Bool.not_true] at hcd
    have hown : X.d.s.own X.t = false := by simpa using hcd.2
    exact fromGrow st' (room_leaf H hA hown hm hcd.1 hpc)
  · have hown : X.d.s.own X.t = false := by simpa using hcd.2
    exact (grow_leaf hG H hA hown hm hpc).bind fun st'' h ↦
      h.elim (fun ⟨_, hR⟩ ↦ (gret_grow hp H hR).bind fun st3 h3 ↦ fromGrow st3 h3)
        fun h ↦ .done _ (.inr h)

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body
