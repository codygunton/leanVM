module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.StepsT
public import ProverX64V3Clmul.Execute.SegWalk.Put.Model

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), the loop: `spread`

From `linked`: a linked cell's `Segment::spread` (`spread_leaf`, to `afterSpread`, then
`spread_exit`), else `put` done (`keep_leaf`, to `exit`). As `Arith/Put/StepsL.lean`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (same_of_nil apart_sub linked_eval)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {k : Nat} {X : PCtx}

omit [Host] in
theorem s3_seg_own : (s3 X).seg.own = X.d.s.seg.own := by
  unfold s3; split
  · exact s2_seg_own
  · exact s2_seg_own

/-- **`put` done** at a cut over the frame and the segment `B`, from `A`, no writes. -/
theorem keep_leaf (H : BPre X) {A B : Cut2} (hArs : A.rs = PutKit.rs) (hBrs : B.rs = PutKit.rs)
    (hBa : B.aliases = []) (hBb : B.bounds = frameAligned) (hrsp : A.S.reg .rsp = some (.ptr 0 8))
    {s' : SegMem GPow} (hput : X.d.s.put X.t X.v = s') (ho : s'.seg.own = X.d.s.seg.own)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st)
    (hP : P g st.data → PF X fr s' (fun _ ↦ True) g st.data)
    {S : SState} (hok : edgeOk2 [] A B 2 S [] = true)
    (hcov : A.dirty.all (covered [] [] A B) = true)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (PX X fr) st' := by
  obtain ⟨hg, hdf, hst⟩ := hP hA.p
  have hg' : Gh X (gOf [] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := []) rfl (by decide))
  have hstep : Stepped X fr (X.d.s.put X.t X.v) (fun _ ↦ True) st'.data := by
    rw [hput]
    exact stepped_keep H.toHFrame hst
      (cut_rsp (B := A) (rest := []) (by rw [hArs, List.append_nil]) hrsp hA hg)
      (hm.kept_ro hA.wf) (same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim hok)) ho fun _ h ↦ h
  exact ⟨_, hA.next (B := B) (P' := PX X fr) (H' := NoH) hm hpc hok
    (fresh2_none (by rw [hBrs]; decide))
    (fun q hq ↦ by rw [hBa] at hq; cases hq)
    (fun q hq ↦ bounds_ok H.align (by
      rw [(base_rs (k := k) (B := B) (rest := []) (by rw [hBrs, List.append_nil])).1]
      exact hg'.base) (os := [56, 200]) (by decide) q (by rw [hBb] at hq; exact hq))
    (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) hcov
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-- **After `spread`**: to `exit`. -/
theorem spread_exit (hp : Placed code k) (H : BPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH afterSpread (PX X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X exit (PX X fr)) st :=
  hA.walk hp wS ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (keep_leaf H rfl rfl rfl rfl rfl rfl
      (ProverAsm.Model.Segments.SegMem.keeps_put X.d.s X.t X.v).1
      hA id ok_SX.1 ok_SX.2 hl.1 hl.2.2), trivial⟩

/-- **The word at `528(%rsp)`** (the cut's words `valWords`): `v`. -/
theorem val_word {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = rs ++ rest)
    (hv : ∀ w ∈ valWords, w ∈ B.words) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH B P g st)
    (hg : Gh X g) : WordE st.data.dmem (X.d.R + 528#64) X.v := by
  have hb0 := (base_rs (k := k) (g := g) (d := st.data) hrs).1
  rw [hg.base] at hb0
  have hx : ∀ (j : Nat) (x : UInt64), g j = x.toBitVec →
      ((Sym.var j).eval (B.envAt k g st.data)).toNat = x.toNat := fun j x h ↦ by
    show (g j).toNat = _; rw [h]; rfl
  have w : ∀ (o j : Nat) (x : UInt64), ⟨0, o, 8, .var j⟩ ∈ valWords → g j = x.toBitVec →
      WordAt st.data.dmem (X.d.R - 8#64 + BitVec.ofNat 64 o) 8 x.toNat := fun o j x hw h ↦ by
    have := cut_word hA (hv _ hw) (hx j x h) (by have := x.toBitVec.isLt; exact this)
    rwa [hb0] at this
  refine ⟨?_, ?_, ?_⟩
  · have := w 536 30 _ (by simp [valWords]) hg.v0
    rwa [FrameAddress.sub8_add _ 536 (by decide)] at this
  · have := w 544 31 _ (by simp [valWords]) hg.v1
    rwa [FrameAddress.sub8_add _ 544 (by decide), show (544 - 8 : Nat) = 528 + 8 from rfl,
      BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · have := w 552 32 _ (by simp [valWords]) hg.v2
    rwa [FrameAddress.sub8_add _ 552 (by decide), show (552 - 8 : Nat) = 528 + 16 from rfl,
      BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- **A linked cell: `Segment::spread`**, a leaf of `wL`, to `afterSpread`, or a stop entry. -/
theorem spread_leaf (hSp : SpreadSpec X.d.rt X.d.S) (H : BPre X)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH linked (PL X fr) g st)
    (hlk : (cx X).state = .linked) {st1 : MachineState}
    (hm : Match (linked.envAt k g st.data) wL.S0 st1.data)
    (hpc : Stop.Ok (linked.envAt k g st.data) k st1 (.call spreadLabel 3051)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtP k X afterSpread (PX X fr) st' ∨ AtStop st') st1 := by
  obtain ⟨hg, hdf, σ0, h0, tb0, hs0, hw, -⟩ := hA.p
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi, hrdx⟩ := ok_LS
  have hc : X.t < 2 ^ 28 := H.tlt
  have hreg := regions_eq (k := k) (B := linked) (rest := []) rfl hg (d := st.data)
  have hb0 : (linked.envAt k g st.data).base 0 = X.d.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hb1 : (linked.envAt k g st.data).base 1 = X.d.sa := Env.base_eq (by rw [hreg]; rfl)
  have hrdi1 : reg st1.data .rdi = X.d.sa := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (linked.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [hb1]
    exact BitVec.add_zero _
  have hrsi1 : u32Arg st1.data .rsi = X.t := by
    show ((st1.data.regs.get64 .rsi).setWidth 32).toNat = _
    rw [hm.regs .rsi _ hrsi,
      trunc_eval (e := .var 33) (env := linked.envAt k g st.data) hg.t (by omega),
      BitVec.toNat_setWidth, FrameAddress.toNat_ofNat_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hrdx1 : reg st1.data .rdx = X.d.R + 528#64 := by
    show st1.data.regs.get64 .rdx = _
    rw [hm.regs .rdx _ hrdx]
    show (linked.envAt k g st.data).base 0 + BitVec.ofInt 64 536 = _
    rw [hb0, show BitVec.ofInt 64 536 = BitVec.ofNat 64 536 from rfl,
      FrameAddress.sub8_add _ 536 (by decide)]
  have hfs := FrameAddress.frame_sub H.toHFrame (j := 536) (n := 24) (by decide) (by decide)
    (by decide)
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hnwF : NoWrap (X.d.R - 8#64) 2808 := H.frame.noWrap
  have hval1 : WordE st1.data.dmem (X.d.R + 528#64) X.v := by
    have hv0 := val_word (B := linked) (rest := []) rfl (fun w hw ↦ by
      simp only [linked, mkCut, List.mem_append]; exact .inr hw) hA hg
    have hag : ∀ o < 24, st1.data.dmem.get? (X.d.R + 528#64 + BitVec.ofNat 64 o) =
        st.data.dmem.get? (X.d.R + 528#64 + BitVec.ofNat 64 o) := fun o ho ↦ by
      refine hm.sameOutside_within hA.wf hlim _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
      simp only [limCall, List.mem_singleton] at hq
      subst hq
      rw [hreg] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      have e8 : (X.d.R - 8#64).toNat = X.d.R.toNat - 8 :=
        ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
      have e : (X.d.R + 528#64).toNat = X.d.R.toNat - 8 + 536 := hfs.2.1
      have hnw : (X.d.R + 528#64).toNat + 24 ≤ 2 ^ 64 := hfs.1
      rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), e] at h2
      omega
    exact ⟨WordAt.of_agree hv0.1 fun i hi ↦ hag i (by omega),
      WordAt.of_agree hv0.2.1 fun i hi ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hag (8 + i) (by omega),
      WordAt.of_agree hv0.2.2 fun i hi ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hag (16 + i) (by omega)⟩
  have hput : X.d.s.put X.t X.v = (s3 X).spread X.t X.v := by rw [put_s3 hw]; simp [hlk]
  have hg' : Gh X (gC [] [] [] (linked.envAt k g st.data) st1.data) :=
    hg.overC H.ex (lookup_none (ks := []) rfl (by decide)) (fun q hq ↦ by cases hq)
  have hS := fun σ2 h2 tb2 ↦ hSp σ2 h2 (s3 X) X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 X.v
  refine (seg_call (B := afterSpread) (rest := []) H.toHFrame
    (frIn_of H.toHFrame (fr := fr) (by decide)) rfl rfl rfl rfl (os := [56, 200]) (by decide)
    rfl hA hg hdf (Q := fun h ↦ h = h0) ⟨σ0, h0, tb0, hs0, rfl⟩
    (cut_rsp (B := linked) (rest := []) rfl rfl hA hg) s3_seg_own hm hpc rfl hok hlim hcov hrsp
    (Pc := fun σ2 h2 tb2 m ↦ SegCallPre X.d.rt X.d.S σ2 (reg m .rdi) h2 (s3 X) X.d.pg X.d.pgt
      X.d.ga X.d.n X.d.gh tb2 m ∧ WordE m.dmem (reg m .rdx) X.v ∧
      ∀ r ∈ segRegions (reg m .rdi) X.d.ga X.d.pgt X.d.n X.d.pg h2 X.d.gh (s3 X).mem.g,
        Apart (reg m .rdx) 24 r.1 r.2)
    (Qc := fun σ2 h2 tb2 m m' ↦ SegCallPost X.d.rt X.d.S σ2 (reg m .rdi) h2 (s3 X) X.d.pg X.d.pgt
      X.d.ga X.d.n X.d.gh tb2 ((s3 X).spread (u32Arg m .rsi) X.v) (fun _ ↦ False)
      (fun _ _ ↦ True) m m')
    (P' := PX X fr) (fun σ2 h2 tb2 m hm' ↦ hS σ2 h2 tb2 m hm') ?_ ?_).mono
    fun _ h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  · rintro σ2 h2 tb2 rfl hpre
    refine ⟨by rw [hrdi1]; exact hpre, by rw [hrdx1]; exact hval1, fun r hr ↦ ?_⟩
    rw [hrdi1] at hr
    have hF := (FrameOk.of_step H.on H.frame H.lookupsOff hs0).1
    rw [hrdx1]
    exact apart_sub hnwF (o := 536) (n := 24) (by decide) (by decide) (hF.seg r hr) |>.imp
      (fun h ↦ by rwa [FrameAddress.sub8_add _ 536 (by decide)] at h)
      (fun h ↦ by rwa [FrameAddress.sub8_add _ 536 (by decide)] at h)
  · rintro σ2 h2 tb2 d2 rfl hq
    refine ⟨(s3 X).spread X.t X.v, fun _ _ ↦ True, ?_, fun σ3 h3 tb3 hs3 _ hdf2 ↦
      ⟨hg', fresh2_none (by decide), hg', hdf2, σ3, h3, tb3, by rw [hput]; exact hs3, trivial⟩⟩
    have := hq
    simp only [hrdi1, hrsi1] at this
    exact this

/-- **`spread` if the cell was linked**: from `linked`, `put` done at `exit` (through
`Segment::spread` for a linked cell), or a stop entry in `spread`. -/
theorem linked_next (hp : Placed code k) (hSp : SpreadSpec X.d.rt X.d.S) (H : BPre X)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH linked (PL X fr) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtP k X exit (PX X fr) st' ∨ AtStop st') st := by
  obtain ⟨hg, -, -, -, -, -, hw, h48⟩ := hA.p
  have eL := linked_eval (E := linked.envAt k g st.data) h48
  refine hA.walk hp wL ⟨rfl, trivial, trivial⟩ ⟨?_, ?_, trivial⟩ <;>
    intro st' ⟨hm, hcd, hpc⟩ <;> simp only [CondsOk, AllOf, eL, and_true] at hcd
  · refine (spread_leaf hSp H hA (by simpa using hcd) hm hpc).bind fun st'' h ↦ ?_
    rcases h with ⟨_, hS⟩ | h
    · exact (spread_exit hp H hS).mono fun _ h ↦ .inl h
    · exact .done _ (.inr h)
  · have hput : X.d.s.put X.t X.v = s3 X := by
      have hne : (cx X).state ≠ .linked := by simpa using hcd
      rw [put_s3 hw]; simp [hne]
    exact .done _ (.inl (keep_leaf H rfl rfl rfl rfl rfl hput s3_seg_own hA
      (fun ⟨hg, hdf, σ2, h2, tb2, hs, _⟩ ↦ ⟨hg, hdf, σ2, h2, tb2, hs, trivial⟩) ok_LX.1 ok_LX.2
      hm hpc))

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body
