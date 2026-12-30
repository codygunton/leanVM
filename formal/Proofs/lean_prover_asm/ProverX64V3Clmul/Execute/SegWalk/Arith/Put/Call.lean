module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Store

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `put`: a call on the segment

`seg_call`: from a cut over the frame and the segment, a call leaf (RSP `R - 8`, the walk writing
only the return slot) to a callee on the segment: the callee's contract, its precondition from
`stepped_call`, and the cut after it from the callee's `SegCallPost` (a step from the piece's
entry), or a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {k : Nat} {X : PCtx}

/-- **A call on the segment from a cut over the frame and the segment.** -/
theorem seg_call {E : RunCfg} (hF : E.Full) (hI : HIn E (pctx X)) (H : PPre X) {A B : Cut2} (hArs : A.rs = rs) (hAb : A.born = [])
    {rest : List (Nat × Nat)} (hBrs : B.rs = rs ++ rest) (hBa : B.aliases = [])
    (hBb : B.bounds = frameAligned)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH A P g st) (hg : Gh X g) (hdf : st.data.df = false)
    {s' : SegMem GPow} {Q : SegHdrs → Prop} (hst : Stepped X putFr s' Q st.data)
    (hr0 : rspOf st.data = X.c.R) (ho : s'.seg.own = X.s.seg.own)
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) (hi : B.i = i)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    (hok : callOk2 σ res [] A B 2 S limCall climSeg [] = true)
    (hlim : writesWithin S limCall = true)
    (hcov : (A.dirty ++ limCall ++ climSeg).all (covered σ (exOf res []) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0))
    {Pc : RtState → SegHdrs → Option GPowHdr → MachineData → Prop}
    {Qc : RtState → SegHdrs → Option GPowHdr → MachineData → MachineData → Prop}
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hspec : ∀ σ2 h2 tb2 m, Pc σ2 h2 tb2 m → Eventually E.tr (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc σ2 h2 tb2 m st.data) ∨ E.Stp st)
      ⟨m, Kraken.Labels.label! l⟩)
    (hPc : ∀ σ2 h2 tb2, Q h2 →
      FrameOk σ2 st.data.dmem X.c.R X.c.sa h2 s' X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2 →
      SegCallPre X.c.rt X.c.S σ2 X.c.sa h2 s' X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2 st1.data →
      rspOf st1.data = X.c.R - 8#64 → Pc σ2 h2 tb2 st1.data)
    (hB : ∀ σ2 h2 tb2 d2, Q h2 → Qc σ2 h2 tb2 st1.data d2 → ∃ (s'' : SegMem GPow)
      (ret : SegHdrs → MachineData → Prop),
      SegCallPost X.c.rt X.c.S σ2 X.c.sa h2 s' X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2 s''
        (fun _ ↦ False) ret st1.data d2 ∧
      ∀ σ3 h3 tb3, SegStep X.c.rt (X.c.S + 8) X.σ1 X.c.sa X.h1 X.s X.c.pg X.c.pgt X.c.ga X.c.n
        X.c.gh X.tb1 (WP X putFr) σ3 h3 s'' tb3 X.m d2 → ret h3 d2 → d2.df = false →
        Gh X (gC σ res [] (A.envAt k g st.data) d2) ∧ Fresh2 X.m d2 (Out (pctx X)) B (gC σ res [] (A.envAt k g st.data) d2) 2 ∧
        P' (gC σ res [] (A.envAt k g st.data) d2) d2) :
    Eventually E.tr (fun st2 ↦ At2 k X.m 8 (Out (pctx X)) NoH B P'
      (gC σ res [] (A.envAt k g st.data) st2.data) st2 ∨ E.Stp st2) st1 := by
  have hwf := hA.wf
  have hreg := regions_eq (k := k) (B := A) (rest := []) (by rw [hArs, List.append_nil]) hg
    (d := st.data)
  have hb0 : (A.envAt k g st.data).base 0 = X.c.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hr1 : rspOf st1.data = X.c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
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
  obtain ⟨σ2, h2, tb2, hq2, hF2, hPc2, hpost⟩ :=
    stepped_call hF hI H (putFr_in H) hst hr0 hA.kept hdf ho hr1 (hm.df.trans hdf) hk1 hw1
      fun p h ↦ ⟨slot_frame H h, .inr (.inl h)⟩
  have hmap0 : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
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
  refine At2.callSR hA (Stp := E.Stp) (B := B) (σ := σ) (res := res) (resM := []) (p := 2) (cp := [])
    (H' := NoH) (P' := P') (lim := limCall) (clim := climSeg)
    (Rc := FrameAddress.RcIns (A.envAt k g st.data) (pctx X)) hm hpc (hspec σ2 h2 tb2)
    (hPc σ2 h2 tb2 hq2 hF2 hPc2 hr1) hi hok ?_
  intro st2 hq
  obtain ⟨s'', ret, hcp, hB2⟩ := hB σ2 h2 tb2 st2.data hq2 hq
  obtain ⟨hsv, hdf2, ⟨σ3, h3, tb3, hs3, hret⟩, hchg⟩ := hpost hcp
  obtain ⟨hg2, hfr, hP'⟩ := hB2 σ3 h3 tb3 hs3 hret hdf2
  have chg : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
      InLim (A.envAt k g st.data) climSeg a ∨ Out (pctx X) a ∨ Unm X.m a := fun a hne ↦ by
    rcases hchg a hne with h | h | h
    · have hnwS : NoWrap X.c.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
      obtain ⟨h1, h2⟩ := (ProverX64V3Clmul.Runtime.inRange_iff hnwS).1 h
      exact .inl (FrameAddress.inLim_of (b := X.c.sa) (sz := 272) (by rw [hreg]; rfl) (by omega)
        (by unfold segBytes at h2; omega))
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  refine ⟨⟨FrameAddress.rc_frame (c := pctx X) hA hAb hmap0 chg, fun a h ↦ h.out,
    fun r b n hb i hi ↦ FrameAddress.RcIns.apart hb hi, hsv.2, fun r hr ↦ hsv.1 r hr⟩,
    (fun _ h ↦ by cases h), hfr, (fun q hq ↦ by rw [hBa] at hq; cases hq),
    fun q hq ↦ bounds_ok H.mid.align (by
      rw [(base_rs (k := k) (B := B) hBrs).1]; exact hg2.base) q (by rw [hBb] at hq; exact hq),
    fun a ha ↦ Or.inl (covered_all (gC_gok _ _ _ _ _) hcov (ha.elim id False.elim)), hP'⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Put
