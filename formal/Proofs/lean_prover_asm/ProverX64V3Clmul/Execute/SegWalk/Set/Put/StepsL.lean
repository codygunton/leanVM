module

public import ProverX64V3Clmul.Execute.SegWalk.Set.Put.Call
public import ProverX64V3Clmul.Execute.SegWalk.Put.Model
public import ProverX64V3Clmul.Execute.SegWalk.Set.Put.Cert

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `put`: `spread`

From `linked`: a linked cell through `Segment::spread` (`spread_leaf`, to `afterSpread`, then
`spread_exit`), any other to `exit` (`plain_leaf`); there `put` is done (`put_s3`).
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

public section

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx}

omit [Host] in
theorem s3_seg_own : (s3 X).seg.own = X.s.seg.own := by
  unfold s3; split
  · exact s2_seg_own
  · exact s2_seg_own

omit [Host] in
/-- The event's machine has the segment's ranges. -/
theorem s3_ranges : SegMem.SameRanges X.s (s3 X) := by
  have h : SegMem.SameRanges X.s (s2 X) :=
    ((SegMem.ensure_ranges _ _).trans (SegMem.slot_ranges (s0 X) X.t)).trans (SegMem.setSlot_ranges _ _ _)
  unfold s3
  split
  · exact h
  · exact h.trans (SegMem.event_ranges _ _)

/-- **`put` done** at a cut over the frame and the segment `B`, from `A`, no writes. -/
theorem keep_leaf (H : PPre X) {A B : Cut2} (hArs : A.rs = rs) (hBrs : B.rs = rs)
    (hBa : B.aliases = []) (hBb : B.bounds = []) (hrsp : A.S.reg .rsp = some (.ptr 0 8))
    {s' : SegMem GPow} (hput : X.s.put X.t X.v = s') (ho : s'.seg.own = X.s.seg.own)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH A P g st) (hP : P g st.data → PF X s' (fun _ ↦ True) g st.data)
    {S : SState} (hok : edgeOk2 [] A B 2 S [] = true)
    (hcov : A.dirty.all (covered [] [] A B) = true)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (PX X) st' := by
  obtain ⟨hg, hdf, hst⟩ := hP hA.p
  have hg' : Gh X (gOf [] (A.envAt k g st.data)) := hg.over (lookup_none (ks := []) rfl (by simp))
  have hstep : Stepped X putFr (X.s.put X.t X.v) (fun _ ↦ True) st'.data := by
    rw [hput]
    exact stepped_keep H hst (cut_rsp (B := A) (rest := []) (by rw [hArs, List.append_nil]) hrsp hA hg)
      (hm.kept_ro hA.wf) (same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim hok)) ho fun _ h ↦ h
  exact ⟨_, hA.next (B := B) (P' := PX X) (H' := NoH) hm hpc hok (fresh2_none (by rw [hBrs]; decide))
    (fun q hq ↦ by rw [hBa] at hq; cases hq)
    (fun q hq ↦ by rw [hBb] at hq; cases hq)
    (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) hcov
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-- **After `spread`**: to `exit`. -/
theorem spread_exit (hR : ρ.Ok) (hI : HIn ρ (pctx X)) (hp : Placed code k) (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH afterSpread (PX X) g st) :
    Eventually ρ.tr (AtP k X exit (PX X)) st :=
  At2.walkE hR hp hA (cut0 (B := afterSpread) hR hI rfl hA.p.1 _) wS ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (keep_leaf H rfl rfl rfl rfl rfl rfl (ProverAsm.Model.Segments.SegMem.keeps_put X.s X.t X.v).1
      hA id ok_SX.1 ok_SX.2 hl.1 hl.2.2), trivial⟩

/-- **The value's copy at `192(%rsp)`** (the cut's words `valWords`): the word `v`. -/
theorem val_word {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = rs ++ rest)
    (hv : ∀ w ∈ valWords, w ∈ B.words) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k X.m 8 (Out (pctx X)) NoH B P g st)
    (hg : Gh X g) : WordE st.data.dmem (X.c.R + 192#64) X.v := by
  have hb0 := (base_rs (k := k) (g := g) (d := st.data) hrs).1
  rw [hg.base] at hb0
  have hx : ∀ (j : Nat) (x : UInt64), g j = x.toBitVec →
      ((Sym.var j).eval (B.envAt k g st.data)).toNat = x.toNat := fun j x h ↦ by
    show (g j).toNat = _; rw [h]; rfl
  have w : ∀ (o j : Nat) (x : UInt64), ⟨0, o, 8, .var j⟩ ∈ valWords → g j = x.toBitVec →
      WordAt st.data.dmem (X.c.R - 8#64 + BitVec.ofNat 64 o) 8 x.toNat := fun o j x hw h ↦ by
    have := cut_word hA (hv _ hw) (hx j x h) (by have := x.toBitVec.isLt; exact this)
    rwa [hb0] at this
  refine ⟨?_, ?_, ?_⟩
  · have := w 200 30 _ (by simp [valWords]) hg.v0
    rwa [FrameAddress.sub8_add _ 200 (by decide)] at this
  · have := w 208 31 _ (by simp [valWords]) hg.v1
    rwa [FrameAddress.sub8_add _ 208 (by decide), show (208 - 8 : Nat) = 192 + 8 from rfl,
      BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · have := w 216 32 _ (by simp [valWords]) hg.v2
    rwa [FrameAddress.sub8_add _ 216 (by decide), show (216 - 8 : Nat) = 192 + 16 from rfl,
      BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- The machine before `spread` has the room that the machine before the `put` has. -/
theorem s3_room (hr : Room ρ X.s 1 1) (hc : X.t < 2 ^ 28) (hw : (cx X).state ≠ .written) : Room ρ (s3 X) 1 1 :=
  hr.uses (ProverAsm.Model.Segments.Uses.stored X.s hc X.v hw)

/-- **A linked cell: `Segment::spread`**, a leaf of `wL`, to `afterSpread`, or a stop entry. -/
theorem spread_leaf (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ (pctx X)) (hSp : SpreadE ρ X.c.rt X.c.S) (H : PPre X) (ht : X.t = X.ac)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH linked (PL X) g st)
    (hlk : (cx X).state = .linked) {st1 : MachineState}
    (hm : Match (linked.envAt k g st.data) wL.S0 st1.data)
    (hpc : Stop.Ok (linked.envAt k g st.data) k st1 (.call spreadLabel 9560)) :
    Eventually ρ.tr (fun st' ↦ AtP k X afterSpread (PX X) st' ∨ ρ.Stp st') st1 := by
  obtain ⟨hg, hdf, σ0, h0, tb0, hs0, hw, -⟩ := hA.p
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi, hrdx⟩ := ok_LS
  have hc : X.t < 2 ^ 28 := ht ▸ H.mid.acLt
  have hreg := regions_eq (k := k) (B := linked) (rest := []) rfl hg (d := st.data)
  have hb0 : (linked.envAt k g st.data).base 0 = X.c.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hb1 : (linked.envAt k g st.data).base 1 = X.c.sa := Env.base_eq (by rw [hreg]; rfl)
  have hrdi1 : reg st1.data .rdi = X.c.sa := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (linked.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [hb1]
    exact BitVec.add_zero _
  have hrsi1 : u32Arg st1.data .rsi = X.t := by
    show ((st1.data.regs.get64 .rsi).setWidth 32).toNat = _
    rw [hm.regs .rsi _ hrsi]
    show ((g 33).setWidth 32).toNat = _
    rw [hg.t, BitVec.toNat_setWidth, FrameAddress.toNat_ofNat_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hrdx1 : reg st1.data .rdx = X.c.R + 192#64 := by
    show st1.data.regs.get64 .rdx = _
    rw [hm.regs .rdx _ hrdx]
    show (linked.envAt k g st.data).base 0 + BitVec.ofInt 64 200 = _
    rw [hb0, show BitVec.ofInt 64 200 = BitVec.ofNat 64 200 from rfl,
      FrameAddress.sub8_add _ 200 (by decide)]
  -- The value's copy, kept by the walk, which wrote only the return slot.
  have hfs := FrameAddress.frame_sub (hframe H) (j := 200) (n := 24) (by decide) (by decide)
    (by decide)
  have hT1 := H.on.rt.1.1
  rw [H.mid.rsp] at hT1
  have hnwF : NoWrap (X.c.R - 8#64) 2808 := H.frame.noWrap
  have hval1 : WordE st1.data.dmem (X.c.R + 192#64) X.v := by
    have hv0 := val_word (B := linked) (rest := []) rfl (fun w hw ↦ by
      simp only [linked, mkCut, storedWords, List.mem_append]; exact .inr hw) hA hg
    have hag : ∀ o < 24, st1.data.dmem.get? (X.c.R + 192#64 + BitVec.ofNat 64 o) =
        st.data.dmem.get? (X.c.R + 192#64 + BitVec.ofNat 64 o) := fun o ho ↦ by
      refine hm.sameOutside_within hA.wf hlim _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
      simp only [limCall, List.mem_singleton] at hq
      subst hq
      rw [hreg] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      have e8 : (X.c.R - 8#64).toNat = X.c.R.toNat - 8 :=
        ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
      have e : (X.c.R + 192#64).toNat = X.c.R.toNat - 8 + 200 := hfs.2.1
      have hnw : (X.c.R + 192#64).toNat + 24 ≤ 2 ^ 64 := hfs.1
      rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), e] at h2
      omega
    exact ⟨WordAt.of_agree hv0.1 fun i hi ↦ hag i (by omega),
      WordAt.of_agree hv0.2.1 fun i hi ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hag (8 + i) (by omega),
      WordAt.of_agree hv0.2.2 fun i hi ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hag (16 + i) (by omega)⟩
  have hput : X.s.put X.t X.v = (s3 X).spread X.t X.v := by rw [put_s3 hw]; simp [hlk]
  have hg' : Gh X (gC [] [] [] (linked.envAt k g st.data) st1.data) :=
    hg.over (lookup_none (ks := []) rfl (by simp))
  have hS := fun σ2 h2 tb2 ↦ hSp σ2 h2 (s3 X) X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2 X.v
  refine (seg_call hF hI (B := afterSpread) H rfl rfl rfl rfl hA hg hdf
    (Q := fun h ↦ h = h0) ⟨σ0, h0, tb0, hs0, rfl⟩
    (cut_rsp (B := linked) (rest := []) rfl rfl hA hg) s3_seg_own hm hpc rfl hok hlim hcov hrsp
    (Pc := fun σ2 h2 tb2 m ↦ (SegCallPre X.c.rt X.c.S σ2 (reg m .rdi) h2 (s3 X) X.c.pg X.c.pgt
      X.c.ga X.c.n X.c.gh tb2 m ∧ SpreadArgs σ2 m X.c.S (reg m .rdi) X.c.ga X.c.pgt X.c.n X.c.pg h2
        (s3 X) X.c.gh tb2 X.v) ∧ SegIn ρ X.c.S (reg m .rdi) h2 (s3 X) X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh m ∧
        Reads ρ (InRange (reg m .rdx) 24) ∧ Room ρ (s3 X) 1 1)
    (Qc := fun σ2 h2 tb2 m m' ↦ SegCallPost X.c.rt X.c.S σ2 (reg m .rdi) h2 (s3 X) X.c.pg X.c.pgt
      X.c.ga X.c.n X.c.gh tb2 ((s3 X).spread (u32Arg m .rsi) X.v) (fun _ ↦ False)
      (fun _ _ ↦ True) m m')
    (P' := PX X) (fun σ2 h2 tb2 m hm' ↦ hS σ2 h2 tb2 m hm') ?_ ?_).monoR
    fun _ h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  · rintro σ2 h2 tb2 rfl hFr hpre hr1
    refine ⟨⟨by rw [hrdi1]; exact hpre, by
      rw [hrdi1]
      exact .of_frame (j := 200) hFr hpre hr1 (by decide) (by decide)
        (by rw [hrdx1, FrameAddress.sub8_add _ 200 (by decide)]) (by rw [hrdx1]; exact hval1)
        (ownPaged_of_own (ownPaged_of_own H.mid.ownPaged H.mid.own) s3_seg_own)⟩,
      by rw [hrdi1]; exact hI.segIn hr1 s3_seg_own s3_ranges.reads hs0.g hs0.empty, fun d q hq ↦ ?_, s3_room hI.room hc hw⟩
    rw [hrdx1] at hq
    exact (hR.stk d q (hI.frame q (hfs.2.2 q hq))).1
  · rintro σ2 h2 tb2 d2 rfl hq
    refine ⟨(s3 X).spread X.t X.v, fun _ _ ↦ True, ?_, fun σ3 h3 tb3 hs3 _ hdf2 ↦
      ⟨hg', fresh2_none (by decide), hg', hdf2, σ3, h3, tb3, by rw [hput]; exact hs3, trivial⟩⟩
    have := hq
    simp only [hrdi1, hrsi1] at this
    exact this

/-- **`spread` if the cell was linked**: from `linked`, `put` done at `exit` (through
`Segment::spread` for a linked cell), or a stop entry in `spread`. -/
theorem linked_next (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ (pctx X)) (hp : Placed code k) (hSp : SpreadE ρ X.c.rt X.c.S) (H : PPre X)
    (ht : X.t = X.ac) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH linked (PL X) g st) :
    Eventually ρ.tr (fun st' ↦ AtP k X exit (PX X) st' ∨ ρ.Stp st') st := by
  obtain ⟨hg, -, -, -, -, -, hw, h48⟩ := hA.p
  have eL := linked_eval (E := linked.envAt k g st.data) h48
  refine At2.walkE hR hp hA (cut0 (B := linked) hR hI rfl hA.p.1 _) wL ⟨rfl, trivial, trivial⟩ ⟨?_, ?_, trivial⟩ <;>
    intro st' ⟨hm, hcd, hpc⟩ <;> simp only [CondsOk, AllOf, eL, and_true] at hcd
  · refine (spread_leaf hR hF hI hSp H ht hA (by simpa using hcd) hm hpc).bindR fun st'' h ↦ ?_
    rcases h with ⟨_, hS⟩ | h
    · exact (spread_exit hR hI hp H hS).monoR fun _ h ↦ .inl h
    · exact .done _ (.inr h)
  · have hput : X.s.put X.t X.v = s3 X := by
      have hne : (cx X).state ≠ .linked := by simpa using hcd
      rw [put_s3 hw]; simp [hne]
    exact .done _ (.inl (keep_leaf H rfl rfl rfl rfl rfl hput s3_seg_own hA
      (fun ⟨hg, hdf, σ2, h2, tb2, hs, _⟩ ↦ ⟨hg, hdf, σ2, h2, tb2, hs, trivial⟩) ok_LX.1 ok_LX.2
      hm hpc))

end

end ProverX64V3Clmul.Execute.SegWalk.Set.Put
