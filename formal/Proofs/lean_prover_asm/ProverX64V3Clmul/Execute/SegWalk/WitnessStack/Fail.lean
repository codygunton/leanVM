module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Pop
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s witness hints (x86-64): `Stream::pop` failing

- `ErrBodyS.opStep`: an error exit's body, its error's blocks `E`, is a step handing out `E`;
- `faultTag_pop`, `popStream_err`: a stream's pop fails with a `Witness` fault (tag `5`);
- `EntryVecAt.transfer`: an entry's `Vec<F192>` on more reads, in memory that agrees on the reads;
- `pop_fail`: over a `PopCode`, the model's pop failing with `f`, the call (`PopFailE`, on the
  shared reads and the stream's 40 bytes: the entry at the cursor, the stream's name, the three
  templates) returns at `popRet` with `PFail`: the fault in the result at `ro(%rsp)` (`FaultAt`),
  the machine stepped from the entry handing out the blocks of its message;
- `fail_err`: from there `ExecError::new` of the fault (`ErrStep.err_callCore`), back at `errP`;
- `pop_exit`, `fail_exit`: `WitnessStack`'s error exit 9849 from its `errP` (9734).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessStack

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells Run Stream Fault popStream)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt isNone_of_kept
  not_isNone_of_isSome)
open FrameAddress (Out NoH frameBytes frame_sub frame_byte RcIns rc_frame scratch_W)

@[expose] public section

/-- **After the pop, failing**: the pop's ghosts, the direction flag, the run within `MAX_CELLS`;
the model's pop failing with `f`; the machine stepped from the entry to `s0` handing out the blocks
`ef`, the fault in the result at `ro(%rsp)` (`FaultAt`, `ef` its message's). -/
def PFail [Kraken.Labels] (c : HCtx) (r : Run) (sp : BitVec 64) (b len ro : Nat)
    (s0 : SegMem GPow) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GhP c r sp b len g ∧ d.df = false ∧ b + len ≤ maxCells ∧
    ∃ f, popStream r.streams c.sid len = .error f ∧ ∃ σ1 h1 tb1 ef,
      OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W [] σ1 h1 s0 tb1 ef
        c.m0 d ∧ FaultAt d.dmem (c.R + BitVec.ofNat 64 ro) (faultTag f) ef

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {rd : BitVec 64 → Prop} {r : Run} {sp : BitVec 64}
  {es : Nat → BitVec 64 × Nat} {base len b : Nat} {s0 : SegMem GPow}

/-! ## The model -/

omit [Host] in
/-- **A stream's pop fails with a `Witness` fault.** -/
theorem faultTag_pop {s : Stream} {len : Nat} {f : Fault} (h : s.pop len = .error f) :
    faultTag f = 5 := by
  unfold Stream.pop at h
  cases he : s.entries with
  | none => rw [he] at h; cases h; rfl
  | some ents =>
    rw [he] at h
    simp only at h
    cases hn : ents[s.next]? with
    | none => rw [hn] at h; cases h; rfl
    | some e =>
      rw [hn] at h
      by_cases hl : e.length = len
      · simp only [hl, ne_eq, not_true_eq_false, ↓reduceIte, pure, Except.pure] at h
        cases h
      · simp only [ne_eq, hl, not_false_eq_true, ↓reduceIte] at h
        cases h
        rfl

omit [Host] in
/-- **The model's pop of stream `sid` failing** is the stream's pop failing. -/
theorem popStream_err {streams : Array Stream} {sid len : Nat} {f : Fault}
    (hi : sid < streams.size) (h : popStream streams sid len = .error f) :
    streams[sid].pop len = .error f := by
  unfold popStream at h
  rw [Array.getElem?_eq_getElem hi] at h
  simp only [bind, Except.bind] at h
  cases hp : streams[sid].pop len with
  | error e => rw [hp] at h; cases h; rfl
  | ok p => rw [hp] at h; cases h

omit [Host] in
/-- **An entry's `Vec<F192>` stays** on more reads, in memory that agrees on the reads. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.EntryVecAt.transfer {R R' : BitVec 64 → Prop}
    {d d' : DataMem} {a : BitVec 64} {vs : List LeanVM.Parameters.E} (h : EntryVecAt R d a vs)
    (hR : ∀ p, R p → R' p) (hag : ∀ p, R p → d'.get? p = d.get? p) : EntryVecAt R' d' a vs := by
  obtain ⟨hd, hhdr, hnw, hrd, hnwP, hvals⟩ := h
  refine ⟨hd, ProverX64V3Clmul.Hints.VecHdrAt.of_agree hhdr fun p hp ↦ ?_, hnw,
    fun q hq ↦ hR _ (hrd q hq), hnwP,
    fun v hv ↦ ⟨wordE_of_agree (hvals v hv).1 fun q hq ↦ hag _ ((hvals v hv).2 q hq),
      fun q hq ↦ hR _ ((hvals v hv).2 q hq)⟩⟩
  obtain ⟨i, hi, rfl⟩ := byte_of hp
  exact hag _ (hrd i hi)

/-! ## A step handing out blocks -/

/-- **An error exit's body is a step** handing out the error's blocks `E`: live after it, apart
from the machine's and `TABLE`'s new blocks. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.ErrBodyS.opStep {s' : SegMem GPow}
    {E : List Region} {m : MachineData} (hb : ErrBodyS c s' (fun eb _ ↦ eb = E) m) :
    ∃ σ' h' tb', OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W [] σ'
      h' s' tb' E c.m0 m := by
  obtain ⟨σ', h', tb', eb, hf, hH, hg, hts, hls, hhd, hth, hem, hnot, hhk, rfl⟩ := hb
  have hlive : ∀ b ∈ h'.blocks ++ tableNew c.tb tb' ++ eb, b ∈ σ'.live := fun b hb ↦
    (hls b).2 (.inr hb)
  refine ⟨σ', h', tb', ⟨hf.mono (fun _ hp ↦ hp.imp_right (Or.imp_right .inl)) fun _ hp ↦ .inl hp,
    hH, hg.1, hts, fun b ↦ ?_, fun b hb ↦ ?_,
    fun b hb ↦ (hth b hb).mono_gift fun _ h ↦ .inl h, hem, fun b hb x hx ↦ ?_, hhk⟩⟩
  · rw [hls b]
    simp only [List.mem_append, List.not_mem_nil, or_false]
    tauto
  · rcases hhd b hb with h | hd
    · exact .inl (List.mem_append_left _ h)
    · exact .inr (hd.mono_gift fun _ h ↦ .inl h)
  · have hne : b ≠ x := fun h ↦ hnot b hb (h ▸ hx)
    have hp := hf.2.2.1.2.1
    have h2 : σ'.live.Pairwise fun a b : Region ↦ a ≠ b → Apart a.1 a.2 b.1 b.2 :=
      List.Pairwise.imp (R := fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
        (S := fun a b : Region ↦ a ≠ b → Apart a.1 a.2 b.1 b.2) (fun h _ ↦ h) hp
    have h3 : σ'.live.Pairwise (flip fun a b : Region ↦ a ≠ b → Apart a.1 a.2 b.1 b.2) :=
      List.Pairwise.imp (R := fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
        (S := flip fun a b : Region ↦ a ≠ b → Apart a.1 a.2 b.1 b.2) (fun h _ ↦ Or.symm h) hp
    exact List.Pairwise.forall_of_forall_of_flip (fun _ _ h ↦ absurd rfl h) h2 h3
      (hlive b (List.mem_append_right _ hb)) (hlive x (List.mem_append_left _ hx)) hne

/-- **A callee's stack and return slot at `R - 8`** are the handler's to write. -/
theorem scratchRet_W (H : HFrame c) {m1 : MachineData} (hr1 : rspOf m1 = c.R - 8#64)
    {p : BitVec 64} (h : scratchRet m1 c.S p) : c.W p := by
  refine .inl ?_
  have e : rspOf c.m0 - BitVec.ofNat 64 (c.S + 8) = c.R - 8#64 - BitVec.ofNat 64 c.S := by
    rw [H.rsp, BitVec.sub_sub, Nat.add_comm, BitVec.ofNat_add]
  unfold scratchRet at h ⊢
  rw [e, ← hr1]
  exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ 8)

/-! ## The call, failing -/

/-- **The pop's call, failing**: the model's pop failing with `f`; `Stream::pop`'s failing call
(`PopFailE`, on the shared reads and the stream's 40 bytes) returns at `popRet` with `PFail`,
or stops. Its precondition's entry, name and templates come from `WitnessPre` (`entries`, `names`)
and the strings `ExecError::new` reads beside them (`PieceCore.errConsts`, `popTemplates`). -/
theorem pop_fail (hp : WOn ρ k c rd sp) (hfail : PopFailE ρ c.rt c.S) (H : WitnessPre c rd r sp es) (Q : PopCode)
    (hl : len < 2 ^ 32) {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH Q.chk (PC c r sp b len s0) g st)
    (hsid : c.sid < r.streams.size) {f : Fault} (hmod : popStream r.streams c.sid len = .error f)
    {S : SState} (hm : Match (Q.chk.envAt k g st.data) S st1.data) (hL : ChkPop Q.toPopAt S)
    (hpc : Stop.Ok (Q.chk.envAt k g st.data) k st1 (.call popLabel Q.pr))
    (ho : s0.seg.own = c.s.seg.own) :
    Eventually ρ.tr (fun st2 ↦
      At2 k c.m0 8 (Out c) NoH Q.popRet (PFail c r sp b len Q.ro s0)
        (gC [] [] (resPopAt Q.ro) (Q.chk.envAt k g st.data) st2.data) st2 ∨ ρ.Stp st2) st1 := by
  obtain ⟨hg, hdf, hrun, σ0, h0, tb0, hsB⟩ := hA.p
  obtain ⟨hr0, hr1, hk1, hw1, hk, hP, hrdi, hrsi, hrdx, hdf1, hag⟩ :=
    call_setup H Q hl hsid hA hsB hm hL
  have hro := Q.roOk
  have HF := H.toHFrame
  have hreg := regions_gh3 (k := k) (B := Q.chk) rfl hg.toGhR (d := st.data)
  have hT1 := H.on.rt.1.1
  have hT2 := H.on.rt.1.2.1
  rw [H.rsp] at hT1 hT2
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  -- The result's 72 bytes in the frame; the error's body takes 104 of them.
  have hF72 := frame_sub HF (j := Q.ro + 8) (n := faultBytes) (by omega)
    (by show Q.ro + 8 + 72 ≤ 2808; omega) (by decide)
  have hF104 := frame_sub HF (j := Q.ro + 8) (n := errBytes) (by omega)
    (by show Q.ro + 8 + 104 ≤ 2808; omega) (by decide)
  rw [show Q.ro + 8 - 8 = Q.ro by omega] at hF72 hF104
  obtain ⟨hnwO, hO, inO⟩ := hF72
  obtain ⟨-, -, inO104⟩ := hF104
  have sub : ∀ p, InRange (c.R + BitVec.ofNat 64 Q.ro) faultBytes p →
      InRange (c.R + BitVec.ofNat 64 Q.ro) errBytes p :=
    fun p h ↦ Nat.lt_of_lt_of_le h (by decide)
  -- The call's precondition, the stream's 40 bytes the reads.
  have hagB : ∀ q < 40, st1.data.dmem.get? (blk sp c.sid + BitVec.ofNat 64 q) =
      c.m0.dmem.get? (blk sp c.sid + BitVec.ofNat 64 q) := fun q hq ↦ hag _ (.inr (inRange_off0 hq))
  have hpe := popStream_err hsid hmod
  -- The step to the call: the base step, then the walk's frame writes.
  have hop1 := hsB.toOpStep.extend hk1 hw1 (fun _ hp ↦ .inr hp)
    (fun p hp ↦ frame_not_own0 HF hsB hp) (fun l hl i hi hp ↦ H.frame.got l hl i hi hp) hP.held
    (HoleKept.of_sameOutside hw1 fun p hp ↦ hA.kept _ (frame_byte HF hp).1)
  have hPre : PopFailPre c.rt c.S σ0 r.streams[c.sid] (es c.sid) len
      (fun p ↦ rd p ∨ InRange (blk sp c.sid) 40 p) st1.data := by
    unfold PopFailPre
    rw [hrdi, hrsi]
    refine ⟨hP.rt, hdf1, hP.align, ⟨fun i hi ↦ hk _ (frame_byte HF (inO _ (inRange_off0 hi))).1,
      hnwO, fun p ⟨x, hx, hin⟩ ho ↦ ?_, fun l hl i hi hin ↦ H.frame.got l hl i hi (inO _ hin), ?_⟩,
      streamAt_of_agree (H.streams.stream c.sid hsid) hagB, ?_, fun q hq ↦ .inr (inRange_off0 hq),
      fun ents he hn ↦ (H.entries c.sid hsid ents he _ hn).transfer (fun _ h ↦ .inl h)
        fun p hp ↦ hag p (.inl hp),
      (H.names c.sid hsid).transfer (fun _ h ↦ .inl h)
        fun i hi ↦ hag _ (.inr (inRange_off0 (show i < 40 by omega))),
      (H.toPieceCore.errConstsAt_stepO hop1 hr1 fun _ _ ↦ rfl).popTemplatesAt, (H.block hsid).noWrap,
      fun p hp ↦ ?_⟩
    · rw [List.mem_singleton.1 hx] at hin
      exact frame_not_own0 HF hsB (inO p hin) ho
    · rw [hr1]
      have e2 : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
        rw [KeccakGkr.toNat_sub_of_le (by rw [hR8]; omega), hR8]
      unfold Apart
      right
      rw [e2, hO]
      omega
    · show ((reg st1.data .rdx).setWidth 32).toNat = len
      rw [BitVec.toNat_setWidth]
      exact hrdx
    · rcases hp with hp | hp
      · obtain ⟨ho, hmp, hseg, -, hW⟩ := H.rdOk p hp
        exact ⟨hk _ hmp, hsB.not_own_entry hmp ho hseg, fun h ↦ hW (scratchRet_W HF hr1 h),
          fun h ↦ hW (.inr (inO _ h))⟩
      obtain ⟨i, hi, rfl⟩ := byte_of hp
      obtain ⟨hmp, ho, hseg, -, hW⟩ := (H.block hsid).keep HF i hi
      exact ⟨hk _ hmp, hsB.not_own_entry hmp ho hseg, fun h ↦ hW (scratchRet_W HF hr1 h),
        fun h ↦ hW (.inr (inO _ h))⟩
  have hIn : PopIn ρ c.S σ0 (fun p ↦ rd p ∨ InRange (blk sp c.sid) 40 p) st1.data :=
    ⟨hp.hin.onStk hr1, fun d q hq ↦ hp.ok.stk d q (hp.hin.frame q (inO q (hrdi ▸ hq))),
      fun q hq ↦ hq.elim (fun h ↦ .inl fun d ↦ hp.shared d q h) fun h ↦
        .inr (hp.stream_live (fun b hb hn ↦ (hsB.live b).2 (.inl ⟨hb, hn⟩)) h),
      hp.hin.errConsts, SegOn.thaw (hsB.g ▸ hp.hin.frozen) hP.toSegOn fun _ h ↦ h.elim⟩
  have hSh : PopShort ρ st1.data := hp.name.imp_right fun hn sl hw ↦
    hn.agree (d' := st1.data.dmem) (fun i hi ↦ hag _ (.inr (inRange_off0 (show i < 40 by omega)))) sl (by rwa [hrsi] at hw)
  refine Eventually.bindR (At2.callSR hA (Stp := ρ.Stp) (B := Q.popRet) (σ := []) (res := [])
    (resM := resPopAt Q.ro) (p := 3) (cp := []) (H' := NoH)
    (P' := PFail c r sp b len Q.ro s0)
    (Rc := RcOut (Q.chk.envAt k g st.data) c) hm hpc
    (hfail σ0 r.streams[c.sid] (es c.sid) len (fun p ↦ rd p ∨ InRange (blk sp c.sid) 40 p) f
      hpe) ⟨⟨hPre, hIn⟩, hSh⟩ rfl
    hL.1 ?_) fun st2 h2 ↦ .done _ h2
  intro st2 hQ
  obtain ⟨⟨hdf2, σ', eb, hrt, hno, htagW, hstr, hls, hha⟩, hhk⟩ := hQ
  have hk12 : Kept st1.data.dmem st2.data.dmem := hp.hin.kept hp.full hP.rt hrt
  rw [hrdi] at hrt hno htagW hstr
  -- What the call changes: the runtime's memory, its stack, the result, unmapped bytes.
  have chg : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
      InLim (Q.chk.envAt k g st.data) (climPopAt Q.ro) a ∨ Out c a ∨ Unm c.m0 a ∨ False :=
      fun a hne ↦ by
    have hc : σ0.own a ∨ scratch st1.data c.S a ∨
        InRange (c.R + BitVec.ofNat 64 Q.ro) faultBytes a ∨ (st1.data.dmem.get? a).isNone := by
      by_contra hn
      exact hne (hrt.2.2.2.1 a hn)
    rcases hc with h | h | h | h
    · rcases hsB.own h with h | h | h
      · exact .inr (.inl (.inl h))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inl (.inr (.inr (.inl h))))
    · unfold scratch at h
      rw [hr1] at h
      exact .inr (.inl (.inr (.inl h)))
    · rw [ProverX64V3Clmul.Runtime.inRange_iff hnwO, hO] at h
      refine .inl ⟨(0, Q.ro + 8, Q.ro + 80), by simp [climPopAt], c.R - 8#64, frameBytes + 8,
        by rw [hreg]; rfl, ?_, ?_⟩ <;> dsimp only <;> rw [hR8] <;> simp only [faultBytes] at h <;>
        omega
    · exact .inr (.inr (.inl (isNone_of_kept hk h)))
  have hF1 := (FrameOk.of_opStep H.on H.frame H.lookupsOff hop1 (fun _ _ ↦ not_inRegions_nil)
    (fun _ _ ↦ not_inRegions_nil)).1
  -- The call's postcondition for the error's body: the result inside 104 bytes of the frame.
  have hrt' : RtPost c.rt c.S σ0 σ' (InRange (c.R + BitVec.ofNat 64 Q.ro) errBytes) st1.data
      st2.data :=
    ⟨hrt.1, hrt.2.1, hrt.2.2.1,
      fun p hp ↦ hrt.2.2.2.1 p fun h ↦ hp (h.imp_right (Or.imp_right (Or.imp_left (sub p)))),
      fun p ho ↦ (hrt.2.2.2.2.1 p ho).imp_right (Or.imp_right (sub p)), hrt.2.2.2.2.2⟩
  have hno' : NotOwned σ' [(c.R + BitVec.ofNat 64 Q.ro, errBytes)] := fun p ⟨x, hx, hin⟩ ho ↦ by
    rw [List.mem_singleton.1 hx] at hin
    obtain ⟨hmp, -, -⟩ := frame_byte HF (inO104 p hin)
    rcases hrt.2.2.2.2.1 p ho with h | h | h
    · exact frame_not_own0 HF hsB (inO104 p hin) h
    · exact not_isNone_of_isSome (hk _ hmp) h
    · exact hno p ⟨_, List.mem_singleton_self _, h⟩ ho
  obtain ⟨cap, ptr, hcapW, -, hptrW, heb⟩ := hstr
  have hpos : ∀ b ∈ eb, 0 < b.2 := fun b hb ↦ by
    rcases heb with ⟨-, rfl⟩ | ⟨hc, rfl⟩ <;> simp_all
    omega
  have hbody := errBody_callO HF (eo := Q.ro) (by show Q.ro + 8 + 104 ≤ 2808; omega) hop1
    (fun _ h ↦ h) (fun b hb ↦ by cases hb) hP.toSegOn hF1 hr1 hrt' hno' hls hha hpos hhk ho hk hk12
  obtain ⟨σ2, h2, tb2, hop⟩ := hbody.opStep
  -- The fault: tag `5`, its message the new `String`.
  have hfault : FaultAt st2.data.dmem (c.R + BitVec.ofNat 64 Q.ro) (faultTag f) (eb ++ []) := by
    refine ⟨htagW, fun _ ↦ ⟨cap, ptr, hcapW, ?_, ?_⟩, fun h ↦ absurd (faultTag_pop hpe) h⟩
    · have e : c.R + BitVec.ofNat 64 Q.ro + 8#64 + 8#64 = c.R + BitVec.ofNat 64 Q.ro + 16#64 := by
        rw [BitVec.add_assoc (c.R + BitVec.ofNat 64 Q.ro)]
        rfl
      rw [← e]
      exact hptrW
    · rcases heb with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;> simp [hc]
  have hgp := hg.pop (k := k) (ro := Q.ro) (B := Q.chk) (d := st.data) (d' := st2.data)
  exact ⟨⟨(rc_frameN hA rfl (rs_mapped H rfl (Or.inl rfl) hg.toGhR) chg).mono
        fun a h ↦ h.imp_right (Or.imp_right False.elim), fun a h ↦ h.1,
      fun _ _ _ hb _ hi h ↦ h.2 _ _ _ hb _ hi rfl, hk12, fun r hr ↦ hrt.1.1 r hr⟩,
    (fun _ h ↦ by cases h), fresh_blk H hsid rfl rfl hgp.toGhR (hk.trans hk12),
    (fun q hq ↦ by cases hq),
    (fun q hq ↦ by cases hq),
    fun a ha ↦ .inl (covered_all (gC_gok [] [] (resPopAt Q.ro) _ _) hL.2.2.1
      (ha.elim id False.elim)),
    hgp, hdf2, hrun, f, hmod, σ2, h2, tb2, _, hop, hfault⟩

/-! ## `ExecError::new` of the fault -/

/-- **`WitnessStack`'s error exit 9849** from the cut after the fault's `ExecError::new`. -/
theorem pop_exit (hp : WOn ρ k c rd sp) (H : WitnessPre c rd r sp es)
    (hsid : c.sid < r.streams.size) {tag : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterErrP (PErr c c.s tag (GhP c r sp b len)) g st) :
    Eventually ρ.tr (fun st' ↦ st'.pc = Host.addrOf (k + 9849) ∧
      ErrOut c (fw c) kept c.s (ErrStored c tag) st'.data) st := by
  obtain ⟨hg, -, -, _, _, _, _, hfr, hhd, -, hts, hlv, -, hth, -⟩ := hA.p
  refine hp.walk hA (hp.cut4 hg.toGhR rfl rfl (hp.stream_has H hsid hfr.2.1 hfr.2.2.1 hhd.table (fun b hb hn ↦ (hlv b).2 (.inl ⟨hb, hn⟩)) hts (fun _ h ↦ h) hth)) wAfterErrP ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hg' : GhP c r sp b len (gOf [] (afterErrP.envAt k g st.data)) := hg.over (by decide)
  obtain ⟨h0, hd⟩ := exit_conds (k := k) (B := exitPop) (d := st'.data) H rfl (Or.inr ⟨rfl, hsid⟩)
    rfl hg'.toGhR
  obtain ⟨-, hE⟩ := err_out (E := exitPop) (p := 4) (kept := kept) H.toHFrame hA hm hpc
    ok_popExit.1 ok_popExit.2 (by decide) rfl (fun _ h ↦ by cases h) hg' h0 rfl
    (fun x hx ↦ by simp only [kept, List.mem_singleton] at hx; subst hx; rfl) hd
  exact .done _ ⟨hpc, hE⟩

/-- The bytes of the pop's result are kept by a walk writing only the return slot. -/
theorem res_kept (H : WitnessPre c rd r sp es) (Q : PopCode) {g : Nat → BitVec 64}
    {d : MachineData} (hg : GhR c sp g) {p : BitVec 64}
    (hp : InRange (c.R + BitVec.ofNat 64 Q.ro) faultBytes p)
    (hq : InLim (Q.popRet.envAt k g d) limRet p) : False := by
  have hro := Q.roOk
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hq
  simp only [limRet, List.mem_singleton] at hq
  subst hq
  rw [regions_gh rfl hg] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  dsimp only at h1 h2
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  obtain ⟨hnwO, hO, -⟩ := frame_sub H.toHFrame (j := Q.ro + 8) (n := faultBytes) (by omega)
    (by show Q.ro + 8 + 72 ≤ 2808; omega) (by decide)
  rw [show Q.ro + 8 - 8 = Q.ro by omega] at hnwO hO
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnwO, hO] at hp
  rw [KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at h1 h2
  omega

omit [Host] in
/-- **The model's pop failing** fails with a `Witness` fault (tag `5`). -/
theorem faultTag_popStream {streams : Array Stream} {sid len : Nat} {f : Fault}
    (h : popStream streams sid len = .error f) : faultTag f = 5 := by
  unfold popStream at h
  cases hs : streams[sid]? with
  | none => rw [hs] at h; cases h; rfl
  | some s =>
    rw [hs] at h
    simp only [bind, Except.bind] at h
    cases hp : s.pop len with
    | error e =>
      rw [hp] at h
      simp only [Except.error.injEq] at h
      subst h
      exact faultTag_pop hp
    | ok q => rw [hp] at h; simp at h

omit [Host] in
/-- The fault where memory reads the same on its first 24 bytes. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.FaultAt.of_agree {d d' : DataMem} {a : BitVec 64}
    {tag : Nat} {ef : List Region} (h : FaultAt d a tag ef)
    (he : ∀ i < 24, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    FaultAt d' a tag ef := by
  obtain ⟨h0, h5, hn5⟩ := h
  have ag : ∀ {o n v : Nat}, o + n ≤ 24 → WordAt d (a + BitVec.ofNat 64 o) n v →
      WordAt d' (a + BitVec.ofNat 64 o) n v := fun hon hw ↦ hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact he _ (by omega)
  refine ⟨h0.of_agree fun i hi ↦ he i (by omega), fun ht ↦ ?_, hn5⟩
  obtain ⟨cap, ptr, hc, hp, hef⟩ := h5 ht
  exact ⟨cap, ptr, ag (o := 8) (by decide) hc, ag (o := 16) (by decide) hp, hef⟩

omit [Host] in
/-- A word of `n + n'` bytes is its first `n` and then its next `n'`. -/
theorem wordOf_add4 (d : DataMem) (a : BitVec 64) (n n' : Nat) :
    wordOf d a (n + n') = wordOf d a n + 256 ^ n * wordOf d (a + BitVec.ofNat 64 n) n' := by
  unfold wordOf
  rw [List.range_add, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.pow_add]
  ring

omit [Host] in
/-- **A result's tag test**: not `-1` (an `Err`), the tag's `u32` `t` the low half of ghost `j`. -/
theorem tagT_eval [Kraken.Labels] {env : Env} {j t : Nat} (h : (env.vars j).toNat % 2 ^ 32 = t) :
    (SBool.not (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var j))
      (.lit 18446744073709551615))).eval env = !decide (t = 2 ^ 32 - 1) := by
  have ht : t < 2 ^ 32 := h ▸ Nat.mod_lt _ (by decide)
  have e : ((Sym.un (.bytes 0 4) .W64 (.var j)).eval env).toNat = t := by
    simp only [Sym.eval, UnOp.apply]
    unfold Sym.bytesOf
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]
    omega
  have hb : (Sym.un (.bytes 0 4) .W64 (.var j)).eval env = BitVec.ofNat 64 t :=
    BitVec.eq_of_toNat_eq (by rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hc : CmpOp.apply .eq .W32 (BitVec.ofNat 64 t) (BitVec.ofNat 64 18446744073709551615) =
      decide (t = 2 ^ 32 - 1) := by
    simp only [CmpOp.apply, low, Width.bits]
    by_cases htt : t = 2 ^ 32 - 1
    · subst htt; decide
    · have hne : ¬ ((BitVec.ofNat 64 t).setWidth 32 =
          (BitVec.ofNat 64 18446744073709551615).setWidth 32) := fun he ↦ htt (by
        have := congrArg BitVec.toNat he
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
        omega)
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun he ↦ absurd he hne, fun h ↦ absurd h htt⟩
  show (!(CmpOp.apply .eq .W32 ((Sym.un (.bytes 0 4) .W64 (.var j)).eval env)
    (BitVec.ofNat 64 18446744073709551615))) = _
  rw [hb, hc]

/-- **The result's tag at `popRet`**: ghost 44's low half is the `u32` at `2312(%rsp)`. -/
theorem tag_word (Q : PopCode) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH Q.popRet P g st)
    (hg : GhR c sp g) {t : Nat}
    (ht : WordAt st.data.dmem (c.R + BitVec.ofNat 64 Q.ro) 4 t) :
    ((Q.popRet.envAt k g st.data).vars 44).toNat % 2 ^ 32 = t := by
  have hro := Q.roOk
  have hw := PutKit.cut_word hA (r := 0) (off := Q.ro + 8) (n := 8) (v := .var 44)
    (by simp [PopAt.popRet, mkCutD, popWordsAt]) (x := (g 44).toNat) rfl (g 44).isLt
  have e : c.R - 8#64 + BitVec.ofNat 64 (Q.ro + 8) = c.R + BitVec.ofNat 64 Q.ro := by
    rw [FrameAddress.sub8_add _ _ (by omega), Nat.add_sub_cancel]
  rw [(base_gh (k := k) (B := Q.popRet) rfl hg).1, e] at hw
  have hs := wordOf_add4 st.data.dmem (c.R + BitVec.ofNat 64 Q.ro) 4 4
  rw [show (4 + 4 : Nat) = 8 from rfl, hw.2, ht.2] at hs
  show (g 44).toNat % 2 ^ 32 = t
  rw [hs, show (2 : Nat) ^ 32 = 256 ^ 4 from rfl, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (ht.2 ▸ FrameAddress.wordOfN_lt _ _ 4)]

/-- RSP at a cut over `rsH` with RSP `R - 8 + 8`: `R`. -/
theorem cut_rsp {B : Cut2} {ex : List (Nat × Nat)} (hrs : B.rs = rsH3 ++ ex)
    (hS : B.S.reg .rsp = some (.ptr 0 8))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH B P g st)
    (hg : GhR c sp g) : rspOf st.data = c.R := by
  show st.data.regs.get64 .rsp = _
  rw [hA.m.regs .rsp _ hS]
  show (B.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
  rw [(base_gh (k := k) hrs hg).1]
  exact BitVec.sub_add_cancel _ _

/-- **The pop failing, from its return**: `ExecError::new` of the fault at `ro(%rsp)`
(`err_callCore`), back at `errP` with the error stored, or a stop entry in the call. The walk's
other leaves test the result's tag for `-1` (an `Ok`): the fault's is `5`. -/
theorem fail_err (hp : WOn ρ k c rd sp) (hE : ExecErrorNewE ρ c.rt c.S)
    (H : WitnessPre c rd r sp es) (Q : PopCode) (ho : s0.seg.own = c.s.seg.own)
    (hsid : c.sid < r.streams.size) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH Q.popRet (PFail c r sp b len Q.ro s0) g st) :
    Eventually ρ.tr (fun st' ↦ (b + len ≤ maxCells ∧
      ∃ f, popStream r.streams c.sid len = .error f ∧
        At2 k c.m0 8 (Out c) NoH Q.errP (PErr c s0 (faultTag f) (GhP c r sp b len))
          (gC [] [] errRes (Q.popRet.envAt k g st.data) st'.data) st') ∨ ρ.Stp st') st := by
  obtain ⟨hg, hdf, hrun, f, hmod, σ1, h1, tb1, ef, hop, hfault⟩ := hA.p
  have hro := Q.roOk
  have HF := H.toHFrame
  have hreg := regions_gh (k := k) (B := Q.popRet) rfl hg.toGhR (d := st.data)
  have hb0 : (Q.popRet.envAt k g st.data).base 0 = c.R - 8#64 :=
    (base_gh (k := k) (B := Q.popRet) rfl hg.toGhR).1
  -- The tag is `5`, not `-1`.
  have hT : tagC.eval (Q.popRet.envAt k g st.data) = true := by
    rw [tagC, tagT_eval (tag_word Q hA hg.toGhR hfault.1), faultTag_popStream hmod]
    decide
  obtain ⟨cs, lv, hw, hlv⟩ := Q.popW
  refine hp.walk hA (hp.cut4 hg.toGhR rfl rfl (hp.stream_has H hsid hop.frame.2.1 hop.frame.2.2.1 hop.held.table (fun b hb hn ↦ (hop.live b).2 (.inl ⟨hb, by rwa [List.append_nil]⟩))
    hop.table (fun _ h ↦ h.elim id fun ⟨_, h, _⟩ ↦ nomatch h) hop.tableHanded)) hw (allOf_of_forall fun lf hlf ↦ ?_)
    (allOf_of_forall fun lf hlf st1 ⟨hm, hcd, hpc⟩ ↦ ?_)
  · rcases hlv lf hlf with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs] <;> trivial
  rcases hlv lf hlf with ⟨hs, -, hL⟩ | ⟨-, hc, -⟩ | ⟨-, hc, -⟩
  rotate_left
  · have h0 := PutKit.allOf_mem
      (P := fun p : SBool × Bool ↦ p.1.eval (Q.popRet.envAt k g st.data) = p.2) hcd hc
    rw [hT] at h0
    cases h0
  · have h0 := PutKit.allOf_mem
      (P := fun p : SBool × Bool ↦ p.1.eval (Q.popRet.envAt k g st.data) = p.2) hcd hc
    rw [hT] at h0
    cases h0
  rw [hs] at hpc
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi⟩ := hL
  have hwf := hA.wf
  have hrsp0 : rspOf st.data = c.R := cut_rsp rfl rfl hA hg.toGhR
  have hr1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (Q.popRet.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hwf
  have hw1 : SameOutside st.data.dmem st1.data.dmem
      (InRange (frameReg c.R).1 (frameReg c.R).2) := fun p hp ↦
    hm.sameOutside_within hwf hlim p fun hq ↦ hp (lim_frame H rfl hg.toGhR (by decide) p hq)
  -- The machine at the pop's return, on its segment; the call's precondition.
  have O := H.on.of_opStep hop (hrsp0.trans H.rsp.symm) hdf (fun p hp ↦ W_ro HF hp)
    (fun _ _ ↦ not_inRegions_nil) (fun _ h ↦ absurd h not_inRegions_nil)
  have F := (FrameOk.of_opStep H.on H.frame H.lookupsOff hop (fun _ _ ↦ not_inRegions_nil)
    (fun _ _ ↦ not_inRegions_nil)).1
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  have hPc := SegOn.call O F hrsp0 H.align hr1 hdf1 hk1 hw1
  have hnoF : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ σ1.own p := fun p hp ho ↦ by
    obtain ⟨hmp, hno, hnb⟩ := frame_byte HF hp
    rcases hop.own0 ho with h | h | h
    · exact hno h
    · exact not_isNone_of_isSome hmp h
    · exact hnb h
  have hs1 := hop.extend hk1 hw1 (fun _ hp ↦ .inr hp) hnoF
    (fun l hl i hi hp ↦ H.frame.got l hl i hi hp) hPc.held
    (HoleKept.of_sameOutside hw1 fun p hp ↦ mapped_byte F.mapped hp)
  -- The fault, kept by the walk to the call.
  have hfault1 : FaultAt st1.data.dmem (c.R + BitVec.ofNat 64 Q.ro) (faultTag f) ef :=
    hfault.of_agree fun i hi ↦ hm.sameOutside_within hwf hlim _ fun hq ↦
      res_kept H Q hg.toGhR (inRange_off0 (show i < faultBytes by simp only [faultBytes]; omega)) hq
  refine (err_callCore (eo := 192) (fo := Q.ro) (gc := 40) (gp := 42) (tag := faultTag f)
    (Q := GhP c r sp b len) hp.ok hp.full hp.hin hE H.toPieceCore (by decide)
    ⟨by omega, by show Q.ro + 8 + 72 ≤ 2808; omega⟩ (.inl (by show 192 + 104 ≤ Q.ro; omega)) hA rfl
    (by rw [hreg]; rfl) (rs_mapped H rfl (Or.inr ⟨rfl, hsid⟩) hg.toGhR) hm hpc rfl hok hcov hrsp hrdi
    hrcx
    ((hm.regs .rsi _ hrsi).trans hg.prog) hs1 ho hPc
    (FrameOk.of_opStep H.on H.frame H.lookupsOff hs1 (fun _ _ ↦ not_inRegions_nil)
      (fun _ _ ↦ not_inRegions_nil)).1
    (H.toPieceCore.sitesOff_stepO hs1 hr1 fun _ _ ↦ rfl)
    (H.toPieceCore.errConstsAt_stepO hs1 hr1 fun _ _ ↦ rfl) (hA.kept.trans hk1)
    (H.toPieceCore.sitesRead hp.hin hs1 fun _ _ ↦ rfl) hfault1
    (by simp [PopAt.errP, mkCutD, rsH3]) rfl
    (fun _ q hq ↦ by cases hq) (fun _ ↦ hg.err)).monoR fun st2 h2 ↦ ?_
  rcases h2 with h2 | h2
  · exact .inl ⟨hrun, f, hmod, h2⟩
  · exact .inr h2

/-- **`WitnessStack`'s pop failing, from its return**: `fail_err`, then the error exit 9849. -/
theorem fail_exit (hp : WOn ρ k c rd sp) (hE : ExecErrorNewE ρ c.rt c.S)
    (H : WitnessPre c rd r sp es) (hsid : c.sid < r.streams.size) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH popRet (PFail c r sp b len 2312 c.s) g st) :
    Eventually ρ.tr (fun st' ↦ (st'.pc = Host.addrOf (k + 9849) ∧
      b + len ≤ maxCells ∧ ∃ f, popStream r.streams c.sid len = .error f ∧
        ErrOut c (fw c) kept c.s (ErrStored c (faultTag f)) st'.data) ∨ ρ.Stp st') st :=
  (fail_err hp hE H popCode rfl hsid hA).bindR fun _ h ↦ h.elim
    (fun ⟨hrun, f, hmod, hA1⟩ ↦ (pop_exit hp H hsid hA1).monoR fun _ h ↦ .inl ⟨h.1, hrun, f, hmod, h.2⟩)
    fun h ↦ .done _ (.inr h)

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessStack
