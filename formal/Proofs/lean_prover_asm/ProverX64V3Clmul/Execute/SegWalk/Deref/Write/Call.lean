module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Glue

/-!
# A call on the segment that keeps every region of its cut (x86-64)

`PutKit.seg_callW`'s call (the callee's contract, its precondition from `stepped_callW`, the cut
after it from its `SegCallPost`, its aliases at the callee's result), where the cut after the call inherits every region of the cut
before it, read-only ones included (`callOk2` from index `B.rs.length`: no region is new). The
write's cache insert runs so between its cuts over the frame, the segment, the g-power table and
the lookup.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh Stepped WP FrIn regions_eq stepped_callW
  slot_frame rs)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (limCall)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {E : RunCfg} {k : Nat} {X : PCtx}

/-- **What the cache insert takes at a handler's call after a step** (`HIn.cacheIn`), the tables `h'` with no new static group. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.HIn.cacheInAt {E : RunCfg} {c : HCtx} (h : HIn E c) {h' : SegHdrs} (he : ∀ e ∈ emptyCtrls h', e ∈ emptyCtrls c.h) (hnw : NoWrap c.sa segBytes) {m : MachineData}
    (hr : rspOf m = c.R - 8#64) (hdi : reg m .rdi = c.sa + 192#64) {rt : Runtime} {σ : RtState} {s : SegMem GPow} {tb : Option GPowHdr}
    (O : SegOn rt c.S σ c.sa h' s c.pg c.pgt c.ga c.n c.gh tb m) (hg : s.mem.g = c.s.mem.g) : TableIn E σ c.S 16 cachePools h'.cx.ctrl h'.cx.t.mask m :=
  have hw : ∀ q, InRange (reg m .rdi) 32 q → InRange c.sa segBytes q := fun q hq ↦
    inRange_of_off (o := 192) (k := 32) hnw (by decide) (by rw [hdi] at hq; exact hq)
  {
  stk := h.onStk hr
  hdr d q hq := h.seg d q (hw q hq)
  pools d q := fun ⟨r, hr, hq⟩ ↦ h.pools d q ⟨r, by simp [walkRo, segPoolRegions, hr], hq⟩
  empty hm := h.empty _ (he _ (by simp [emptyCtrls, hm]))
  thaw := SegOn.thaw (hg ▸ h.frozen) O fun q hq ↦ hq.elim
    (fun hq ↦ .inl (hw q hq))
    fun ⟨b, hb, hin⟩ ↦ .inr ⟨b, by simp [SegHdrs.blocks, hb], hin⟩ }

/-- **A call on the segment from a cut, every region inherited**: as `seg_callW`, the cut `B`
after the call inheriting all its regions (`callOk2` from `B.rs.length`), its bounds `hBbd`. -/
theorem seg_callKeep (hF : E.Full) (hI : HIn E X.d) (H : HFrame X.d) {fr : List (Nat × Nat)} (hfr : FrIn X fr) {A B : Cut2}
    {restA : List (Nat × Nat)} (hArs : A.rs = rs ++ restA) (hAb : A.born = [])
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st) (hg : Gh X g) (hdf : st.data.df = false)
    (hmapA : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      2 ≤ r → ∀ i < n, (X.d.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    {s' : SegMem GPow} {Q : SegHdrs → Prop} (hst : Stepped X fr s' Q st.data)
    (hr0 : rspOf st.data = X.d.R) (ho : s'.seg.own = X.d.s.seg.own)
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) (hi : B.i = i)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B B.rs.length S limCall clim [] = true)
    (hlim : writesWithin S limCall = true)
    (hcov : (A.dirty ++ limCall ++ clim).all (covered σ (exOf res resM) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hclS : ∀ a, InRange X.d.sa segBytes a → InLim (A.envAt k g st.data) clim a)
    (hBbd : ∀ d2 : MachineData, Gh X (gC σ res resM (A.envAt k g st.data) d2) → ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) d2) d2)).toNat < q.2)
    {Pc : RtState → SegHdrs → Option GPowHdr → MachineData → Prop}
    {Qc : RtState → SegHdrs → Option GPowHdr → MachineData → MachineData → Prop}
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hspec : ∀ σ2 h2 tb2 m, Pc σ2 h2 tb2 m → Eventually E.tr (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc σ2 h2 tb2 m st.data) ∨ E.Stp st)
      ⟨m, Kraken.Labels.label! l⟩)
    (hPc : ∀ σ2 h2 tb2, Q h2 →
      SegCallPre X.d.rt X.d.S σ2 X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 st1.data →
      rspOf st1.data = X.d.R - 8#64 →
      (∀ e ∈ emptyCtrls h2, e ∈ emptyCtrls X.d.h) → Pc σ2 h2 tb2 st1.data)
    (hB : ∀ σ2 h2 tb2 d2, Q h2 → Qc σ2 h2 tb2 st1.data d2 → ∃ (s'' : SegMem GPow)
      (ret : SegHdrs → MachineData → Prop),
      SegCallPost X.d.rt X.d.S σ2 X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 s''
        (fun _ ↦ False) ret st1.data d2 ∧
      ∀ σ3 h3 tb3, SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h X.d.s X.d.pg X.d.pgt X.d.ga
        X.d.n X.d.gh X.d.tb (WP X fr) σ3 h3 s'' tb3 X.d.m0 d2 → ret h3 d2 → d2.df = false →
        Gh X (gC σ res resM (A.envAt k g st.data) d2) ∧
        (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) d2) d2) =
          (B.envAt k (gC σ res resM (A.envAt k g st.data) d2) d2).base q.2.1 +
            BitVec.ofInt 64 q.2.2) ∧
        P' (gC σ res resM (A.envAt k g st.data) d2) d2) :
    Eventually E.tr (fun st2 ↦ At2 k X.d.m0 8 (Out X.d) NoH B P'
      (gC σ res resM (A.envAt k g st.data) st2.data) st2 ∨ E.Stp st2) st1 := by
  have hwf := hA.wf
  have hreg := regions_eq (k := k) (B := A) (rest := restA) hArs hg (d := st.data)
  have hb0 : (A.envAt k g st.data).base 0 = X.d.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hr1 : rspOf st1.data = X.d.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hnwF : NoWrap (X.d.R - 8#64) 2808 := H.frame.noWrap
  have hk1 := hm.kept_ro hwf
  have hw1 : SameOutside st.data.dmem st1.data.dmem (InRange (X.d.R - 8#64) 8) := fun p hp ↦
    hm.sameOutside_within hwf hlim p fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ hp (by
      simp only [limCall, List.mem_singleton] at hq
      subst hq
      rw [hreg] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      unfold NoWrap at hnwF
      exact (ProverX64V3Clmul.Runtime.inRange_iff (by omega)).2 ⟨by omega, h2⟩)
  obtain ⟨σ2, h2, tb2, hq2, hsE, hPc2, hpost⟩ :=
    stepped_callW hF hI (W' := fun _ ↦ False) H hfr hst hr0 hA.kept hdf ho hr1 (hm.df.trans hdf) hk1 hw1
      (fun p h ↦ ⟨slot_frame H h, .inr (.inl h)⟩) fun _ h ↦ h.elim
  have hmap0 : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        (X.d.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
    intro r b n hb i hi
    have hb' := hb
    rw [hreg] at hb
    rcases r with _ | _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact H.frame.mapped i hi
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact H.on.held.mapped _ List.mem_cons_self i hi
    · exact hmapA _ b n hb' (by omega) i hi
  refine At2.callSR hA (Stp := E.Stp) (B := B) (σ := σ) (res := res) (resM := resM) (p := B.rs.length)
    (cp := []) (H' := NoH) (P' := P') (lim := limCall) (clim := clim)
    (Rc := FrameAddress.RcIns (A.envAt k g st.data) X.d) hm hpc (hspec σ2 h2 tb2)
    (hPc σ2 h2 tb2 hq2 hPc2 hr1 hsE.empty) hi hok ?_
  intro st2 hq
  obtain ⟨s'', ret, hcp, hB2⟩ := hB σ2 h2 tb2 st2.data hq2 hq
  obtain ⟨hsv, hdf2, ⟨σ3, h3, tb3, hs3, hret⟩, hchg⟩ := hpost hcp
  obtain ⟨hg2, hBal, hP'⟩ := hB2 σ3 h3 tb3 hs3 hret hdf2
  have chg : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
      InLim (A.envAt k g st.data) clim a ∨ Out X.d a ∨ Unm X.d.m0 a := fun a hne ↦ by
    rcases hchg a hne with (h | h | h) | h
    · exact .inl (hclS a h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact h.elim
  refine ⟨⟨FrameAddress.rc_frame (c := X.d) hA hAb hmap0 chg, fun a h ↦ h.out,
    fun r b n hb i hi ↦ FrameAddress.RcIns.apart hb hi, hsv.2, fun r hr ↦ hsv.1 r hr⟩,
    (fun _ h ↦ by cases h), fresh2_none le_rfl, hBal, hBbd st2.data hg2,
    fun a ha ↦ Or.inl (covered_all (gC_gok _ _ _ _ _) hcov (ha.elim id False.elim)), hP'⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
