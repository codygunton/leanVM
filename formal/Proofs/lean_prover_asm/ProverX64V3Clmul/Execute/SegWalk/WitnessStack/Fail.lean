module

public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Pop
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `WitnessStack` handler (x86-64): `Stream::pop` failing

- `ErrBodyS.opStep`: an error exit's body, its error's blocks `E`, is a step handing out `E`;
- `faultTag_pop`, `popStream_err`: a stream's pop fails with a `Witness` fault (tag `5`);
- `pop_fail`: the model's pop failing with `f`, the call (`PopFailOk`) returns at `popRet` (915)
  with `PFail`: the fault in the result at `2312(%rsp)` (`FaultAt`), the machine stepped from the
  entry handing out the blocks of its message;
- `fail_exit`: from there `ExecError::new` of the fault (`ErrStep.err_callCore`, back at 9734),
  then the error exit 9849 (`ErrStep.err_outAt`).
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

/-- **After the pop, failing**: the ghosts, the direction flag, the run within `MAX_CELLS`; the
model's pop failing with `f`; the machine stepped from the entry (to the same machine) handing out
the blocks `ef`, the fault in the result at `2312(%rsp)` (`FaultAt`, `ef` its message's). -/
def PFail [Kraken.Labels] (c : HCtx) (r : Run) (sp : BitVec 64) (base len : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh c r sp base len g ∧ d.df = false ∧ c.fp + base + len ≤ maxCells ∧
    ∃ f, popStream r.streams c.sid len = .error f ∧ ∃ σ1 h1 tb1 ef,
      OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W [] σ1 h1 c.s tb1 ef
        c.m0 d ∧ FaultAt d.dmem (c.R + BitVec.ofNat 64 2312) (faultTag f) ef

end

public section

variable [Host] {k : Nat} {c : HCtx} {rd : BitVec 64 → Prop} {r : Run} {sp : BitVec 64}
  {es : Nat → BitVec 64 × Nat} {base len : Nat}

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

/-! ## A step handing out blocks -/

/-- **An error exit's body is a step** handing out the error's blocks `E`: live after it, apart
from the machine's and `TABLE`'s new blocks. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.ErrBodyS.opStep {s' : SegMem GPow}
    {E : List Region} {m : MachineData} (hb : ErrBodyS c s' (fun eb _ ↦ eb = E) m) :
    ∃ σ' h' tb', OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W [] σ'
      h' s' tb' E c.m0 m := by
  obtain ⟨σ', h', tb', eb, hf, hH, hg, hts, hls, hhd, hth, hem, hnot, rfl⟩ := hb
  have hlive : ∀ b ∈ h'.blocks ++ tableNew c.tb tb' ++ eb, b ∈ σ'.live := fun b hb ↦
    (hls b).2 (.inr hb)
  refine ⟨σ', h', tb', ⟨hf.mono (fun _ hp ↦ hp.imp_right (Or.imp_right .inl)) fun _ hp ↦ .inl hp,
    hH, hg, hts, fun b ↦ ?_, fun b hb ↦ ?_,
    fun b hb ↦ (hth b hb).mono_gift fun _ h ↦ .inl h, hem, fun b hb x hx ↦ ?_⟩⟩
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
(`PopFailOk`, on the stream's 40 bytes) returns at `popRet` with `PFail`, or stops. -/
theorem pop_fail (hfail : PopFailOk c.rt c.S) (H : WitnessPre c rd r sp es)
    (hh : HintAt c.m0.dmem c.q base len) {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH chk (PC c r sp base len) g st)
    (hsid : c.sid < r.streams.size) {f : Fault} (hmod : popStream r.streams c.sid len = .error f)
    (hm : Match (chk.envAt k g st.data) wChk.S1 st1.data)
    (hpc : Stop.Ok (chk.envAt k g st.data) k st1 (.call popLabel 915)) :
    Eventually (step1 Host.exe) (fun st2 ↦
      At2 k c.m0 8 (Out c) NoH popRet (PFail c r sp base len)
        (gC [] [] resPop (chk.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 := by
  obtain ⟨⟨hg, -, -⟩, hrun⟩ := hA.p
  obtain ⟨hr1, hk, hw, hP, hrdi, hrsi, hrdx, hdf1⟩ := call_setup H hh hA hm
  have HF := H.toHFrame
  have hreg := regions_gh (k := k) (B := chk) rfl hg (d := st.data)
  have hnwB : NoWrap (blk sp c.sid) 40 := H.block.noWrap
  have hnwF : NoWrap (frameReg c.R).1 (frameReg c.R).2 := H.frame.noWrap
  have hT1 := H.on.rt.1.1
  have hT2 := H.on.rt.1.2.1
  rw [H.rsp] at hT1 hT2
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  -- The result's 72 bytes in the frame; the error's body takes 104 of them.
  have hF72 := frame_sub HF (j := 2320) (n := faultBytes) (by decide) (by decide) (by decide)
  have hF104 := frame_sub HF (j := 2320) (n := errBytes) (by decide) (by decide) (by decide)
  rw [show 2320 - 8 = 2312 from rfl] at hF72 hF104
  obtain ⟨hnwO, hO, inO⟩ := hF72
  obtain ⟨-, -, inO104⟩ := hF104
  have sub : ∀ p, InRange (c.R + 2312#64) faultBytes p →
      InRange (c.R + BitVec.ofNat 64 2312) errBytes p :=
    fun p h ↦ Nat.lt_of_lt_of_le h (by decide)
  -- The call's precondition, the stream's 40 bytes the reads.
  have hagB : ∀ q < 40, st1.data.dmem.get? (blk sp c.sid + BitVec.ofNat 64 q) =
      c.m0.dmem.get? (blk sp c.sid + BitVec.ofNat 64 q) := fun q hq ↦
    hw _ fun hf ↦ not_inRange_of_apart' hnwF hnwB H.block.frame.symm hf (inRange_off0 hq)
  have hpe := popStream_err hsid hmod
  have hPre : PopFailPre c.rt c.S c.σ r.streams[c.sid] (es c.sid) len
      (InRange (blk sp c.sid) 40) st1.data := by
    unfold PopFailPre
    rw [hrdi, hrsi]
    refine ⟨hP.rt, hdf1, hP.align, ⟨fun i hi ↦ hk _ (frame_byte HF (inO _ (inRange_off0 hi))).1,
      hnwO, fun p ⟨x, hx, hin⟩ ho ↦ ?_, fun l hl i hi hin ↦ H.frame.got l hl i hi (inO _ hin), ?_⟩,
      streamAt_of_agree (H.streams.stream c.sid hsid) hagB, ?_, fun q hq ↦ inRange_off0 hq,
      fun p hp ↦ ?_⟩
    · rw [List.mem_singleton.1 hx] at hin
      exact (frame_byte HF (inO p hin)).2.1 ho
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
    · obtain ⟨i, hi, rfl⟩ := byte_of hp
      obtain ⟨hmp, ho, -, -, hW⟩ := H.block.keep HF i hi
      exact ⟨hk _ hmp, ho, fun h ↦ hW (scratchRet_W HF hr1 h),
        fun h ↦ hW (.inr (inO _ h))⟩
  refine Eventually.bind (hA.callS (Stp := AtStop) (B := popRet) (σ := []) (res := [])
    (resM := resPop) (p := 4) (cp := []) (H' := NoH) (P' := PFail c r sp base len)
    (Rc := RcIns (chk.envAt k g st.data) c) hm hpc
    (hfail c.σ r.streams[c.sid] (es c.sid) len (InRange (blk sp c.sid) 40) f hpe) hPre rfl
    ok_pop.1 ?_) fun st2 h2 ↦ .done _ h2
  intro st2 hQ
  obtain ⟨hdf2, σ', eb, hrt, hno, htagW, hstr, hls, hha⟩ := hQ
  rw [hrdi] at hrt hno htagW hstr
  -- What the call changes: the runtime's memory, its stack, the result, unmapped bytes.
  have chg : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
      InLim (chk.envAt k g st.data) climPop a ∨ Out c a ∨ Unm c.m0 a := fun a hne ↦ by
    have hc : c.σ.own a ∨ scratch st1.data c.S a ∨ InRange (c.R + 2312#64) faultBytes a ∨
        (st1.data.dmem.get? a).isNone := by
      by_contra hn
      exact hne (hrt.2.2.2.1 a hn)
    rcases hc with h | h | h | h
    · exact .inr (.inl (.inl h))
    · unfold scratch at h
      rw [hr1] at h
      exact .inr (.inl (.inr (.inl h)))
    · rw [ProverX64V3Clmul.Runtime.inRange_iff hnwO, hO] at h
      refine .inl ⟨(0, 2320, 2392), by simp [climPop], c.R - 8#64, frameBytes + 8,
        by rw [hreg]; rfl, ?_, ?_⟩ <;> dsimp only <;> rw [hR8] <;> simp only [faultBytes] at h <;>
        omega
    · exact .inr (.inr (isNone_of_kept hk h))
  -- The step to the call: the frame's writes.
  have hs0 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W c.σ c.h c.s
      c.tb c.m0 st1.data :=
    SegStep.of_writes H.on.rt.2.1 H.on.rt.2.2.1 H.on.rt.2.2.2.2.1 H.on.held.live hk hw
      (fun _ hp ↦ .inr (.inr hp)) (fun p hp ↦ (frame_byte HF hp).2.1)
      (fun l hl i hi hp ↦ H.frame.got l hl i hi hp) hP.held rfl
  have hF1 := (FrameOk.of_step H.on H.frame H.lookupsOff hs0).1
  -- The call's postcondition for the error's body: the result inside 104 bytes of the frame.
  have hrt' : RtPost c.rt c.S c.σ σ' (InRange (c.R + BitVec.ofNat 64 2312) errBytes) st1.data
      st2.data :=
    ⟨hrt.1, hrt.2.1, hrt.2.2.1,
      fun p hp ↦ hrt.2.2.2.1 p fun h ↦ hp (h.imp_right (Or.imp_right (Or.imp_left (sub p)))),
      fun p ho ↦ (hrt.2.2.2.2.1 p ho).imp_right (Or.imp_right (sub p)), hrt.2.2.2.2.2⟩
  have hno' : NotOwned σ' [(c.R + BitVec.ofNat 64 2312, errBytes)] := fun p ⟨x, hx, hin⟩ ho ↦ by
    rw [List.mem_singleton.1 hx] at hin
    obtain ⟨hmp, hno0, -⟩ := frame_byte HF (inO104 p hin)
    rcases hrt.2.2.2.2.1 p ho with h | h | h
    · exact hno0 h
    · exact not_isNone_of_isSome (hk _ hmp) h
    · exact hno p ⟨_, List.mem_singleton_self _, h⟩ ho
  obtain ⟨cap, ptr, hcapW, -, hptrW, heb⟩ := hstr
  have hpos : ∀ b ∈ eb, 0 < b.2 := fun b hb ↦ by
    rcases heb with ⟨-, rfl⟩ | ⟨hc, rfl⟩ <;> simp_all
    omega
  have hbody := errBody_callO HF (eo := 2312) (by decide) hs0.toOpStep (fun _ h ↦ h)
    (fun b hb ↦ by cases hb) hP.toSegOn hF1 hr1 hrt' hno' hls hha hpos
  obtain ⟨σ2, h2, tb2, hop⟩ := hbody.opStep
  -- The fault: tag `5`, its message the new `String`.
  have hfault : FaultAt st2.data.dmem (c.R + BitVec.ofNat 64 2312) (faultTag f) (eb ++ []) := by
    refine ⟨htagW, fun _ ↦ ⟨cap, ptr, hcapW, ?_, ?_⟩, fun h ↦ absurd (faultTag_pop hpe) h⟩
    · have e : c.R + 2312#64 + 8#64 + 8#64 = c.R + BitVec.ofNat 64 2312 + 16#64 := by
        rw [BitVec.add_assoc (c.R + 2312#64)]
        rfl
      rw [← e]
      exact hptrW
    · rcases heb with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;> simp [hc]
  exact ⟨⟨rc_frame hA rfl (rs_mapped H rfl hg) chg, fun a h ↦ h.out,
      fun _ _ _ hb _ hi ↦ RcIns.apart hb hi, hrt.1.2, fun r hr ↦ hrt.1.1 r hr⟩,
    (fun _ h ↦ by cases h), fresh2_none (by decide), (fun q hq ↦ by cases hq),
    (fun q hq ↦ by cases hq),
    fun a ha ↦ .inl (covered_all (gC_gok [] [] resPop _ _) ok_pop.2.2.1 (ha.elim id False.elim)),
    hg.pop, hdf2, hrun, f, hmod, σ2, h2, tb2, _, hop, hfault⟩

/-! ## `ExecError::new` of the fault -/

/-- **The error exit 9849** from the cut after the fault's `ExecError::new`. -/
theorem pop_exit (hp : Placed code k) (H : WitnessPre c rd r sp es) {tag : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterErrP (PErr c c.s tag (Gh c r sp base len)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 9849) ∧
      ErrOut c (fw c) kept c.s (ErrStored c tag) st'.data) st := by
  obtain ⟨hg, -, -, -⟩ := hA.p
  refine hA.walk hp wAfterErrP ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hg' : Gh c r sp base len (gOf [] (afterErrP.envAt k g st.data)) := hg.over (by decide)
  obtain ⟨h0, hd⟩ := exit_conds (k := k) (B := exitPop) (d := st'.data) H rfl rfl hg'
  obtain ⟨-, hE⟩ := err_out (E := exitPop) (p := 4) (kept := kept) H.toHFrame hA hm hpc
    ok_popExit.1 ok_popExit.2 (by decide) rfl (fun _ h ↦ by cases h) hg' h0 rfl
    (fun x hx ↦ by simp only [kept, List.mem_singleton] at hx; subst hx; rfl) hd
  exact .done _ ⟨hpc, hE⟩

/-- The bytes of the pop's result are kept by a walk writing only the return slot. -/
theorem res_kept (H : WitnessPre c rd r sp es) {g : Nat → BitVec 64} {d : MachineData}
    (hg : Gh c r sp base len g) {p : BitVec 64}
    (hp : InRange (c.R + BitVec.ofNat 64 2312) faultBytes p)
    (hq : InLim (popRet.envAt k g d) limRet p) : False := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hq
  simp only [limRet, List.mem_singleton] at hq
  subst hq
  rw [regions_gh rfl hg] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  dsimp only at h1 h2
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  obtain ⟨hnwO, hO, -⟩ := frame_sub H.toHFrame (j := 2320) (n := faultBytes) (by decide)
    (by decide) (by decide)
  rw [show 2320 - 8 = 2312 from rfl] at hnwO hO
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
private theorem wordOf_add4 (d : DataMem) (a : BitVec 64) (n n' : Nat) :
    wordOf d a (n + n') = wordOf d a n + 256 ^ n * wordOf d (a + BitVec.ofNat 64 n) n' := by
  unfold wordOf
  rw [List.range_add, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.pow_add]
  ring

omit [Host] in
/-- **The result's tag test**: not `-1` (an `Err`), the tag's `u32` `t` the low half of ghost 44. -/
theorem tagT_eval [Kraken.Labels] {env : Env} {t : Nat} (h : (env.vars 44).toNat % 2 ^ 32 = t) :
    (SBool.not (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 44))
      (.lit 18446744073709551615))).eval env = !decide (t = 2 ^ 32 - 1) := by
  have ht : t < 2 ^ 32 := h ▸ Nat.mod_lt _ (by decide)
  have e : ((Sym.un (.bytes 0 4) .W64 (.var 44)).eval env).toNat = t := by
    simp only [Sym.eval, UnOp.apply]
    unfold Sym.bytesOf
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]
    omega
  have hb : (Sym.un (.bytes 0 4) .W64 (.var 44)).eval env = BitVec.ofNat 64 t :=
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
  show (!(CmpOp.apply .eq .W32 ((Sym.un (.bytes 0 4) .W64 (.var 44)).eval env)
    (BitVec.ofNat 64 18446744073709551615))) = _
  rw [hb, hc]

/-- **The result's tag at `popRet`**: ghost 44's low half is the `u32` at `2312(%rsp)`. -/
theorem tag_word {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH popRet P g st)
    (hg : Gh c r sp base len g) {t : Nat}
    (ht : WordAt st.data.dmem (c.R + BitVec.ofNat 64 2312) 4 t) :
    ((popRet.envAt k g st.data).vars 44).toNat % 2 ^ 32 = t := by
  have hw := PutKit.cut_word hA (r := 0) (off := 2320) (n := 8) (v := .var 44)
    (by simp [popRet, mkCutH, wordsH, popWords]) (x := (g 44).toNat) rfl (g 44).isLt
  have e : c.R - 8#64 + BitVec.ofNat 64 2320 = c.R + BitVec.ofNat 64 2312 :=
    FrameAddress.sub8_add _ _ (by decide)
  rw [(base_gh (k := k) (B := popRet) rfl hg).1, e] at hw
  have hs := wordOf_add4 st.data.dmem (c.R + BitVec.ofNat 64 2312) 4 4
  rw [show (4 + 4 : Nat) = 8 from rfl, hw.2, ht.2] at hs
  show (g 44).toNat % 2 ^ 32 = t
  rw [hs, show (2 : Nat) ^ 32 = 256 ^ 4 from rfl, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (ht.2 ▸ FrameAddress.wordOfN_lt _ _ 4)]

/-- RSP at `popRet`: `R`. -/
theorem popRet_rsp {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH popRet P g st)
    (hg : Gh c r sp base len g) : rspOf st.data = c.R := by
  show st.data.regs.get64 .rsp = _
  rw [hA.m.regs .rsp _ (show popRet.S.reg .rsp = some (.ptr 0 8) from rfl)]
  show (popRet.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
  rw [(base_gh (k := k) (B := popRet) rfl hg).1]
  exact BitVec.sub_add_cancel _ _

/-- **The pop failing, from its return**: `ExecError::new` of the fault at `2312(%rsp)`
(`err_callCore`), then the error exit 9849, or a stop entry in the call. The walk's other leaves
test the result's tag for `-1` (an `Ok`): the fault's is `5`. -/
theorem fail_exit (hp : Placed code k) (hE : ExecErrorNewSpec c.rt c.S)
    (H : WitnessPre c rd r sp es) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH popRet (PFail c r sp base len) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 9849) ∧
      c.fp + base + len ≤ maxCells ∧ ∃ f, popStream r.streams c.sid len = .error f ∧
        ErrOut c (fw c) kept c.s (ErrStored c (faultTag f)) st'.data) ∨ AtStop st') st := by
  obtain ⟨hg, hdf, hrun, f, hmod, σ1, h1, tb1, ef, hop, hfault⟩ := hA.p
  have HF := H.toHFrame
  have hreg := regions_gh (k := k) (B := popRet) rfl hg (d := st.data)
  have hb0 : (popRet.envAt k g st.data).base 0 = c.R - 8#64 :=
    (base_gh (k := k) (B := popRet) rfl hg).1
  -- The tag is `5`, not `-1`.
  have hT : (SBool.not (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 44))
      (.lit 18446744073709551615))).eval (popRet.envAt k g st.data) = true := by
    rw [tagT_eval (tag_word hA hg hfault.1), faultTag_popStream hmod]
    decide
  refine hA.walk hp wPopRet ⟨rfl, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  rotate_left
  · obtain ⟨-, hc, -⟩ := hl
    have h0 : (SBool.not (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 44))
      (.lit 18446744073709551615))).eval (popRet.envAt k g st.data) = false := hc.2.1
    rw [hT] at h0
    cases h0
  · obtain ⟨-, hc, -⟩ := hl
    have h0 : (SBool.not (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 44))
      (.lit 18446744073709551615))).eval (popRet.envAt k g st.data) = false := hc.2.1
    rw [hT] at h0
    cases h0
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, -⟩ := ok_popErr
  have hwf := hA.wf
  have hrsp0 : rspOf st.data = c.R := popRet_rsp hA hg
  have hr1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (popRet.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hwf
  have hw1 : SameOutside st.data.dmem st1.data.dmem
      (InRange (frameReg c.R).1 (frameReg c.R).2) := fun p hp ↦
    hm.sameOutside_within hwf hlim p fun hq ↦ hp (lim_frame H rfl hg (by decide) p hq)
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
  -- The fault, kept by the walk to the call.
  have hfault1 : FaultAt st1.data.dmem (c.R + BitVec.ofNat 64 2312) (faultTag f) ef :=
    hfault.of_agree fun i hi ↦ hm.sameOutside_within hwf hlim _ fun hq ↦
      res_kept H hg (inRange_off0 (show i < faultBytes by simp only [faultBytes]; omega)) hq
  refine (err_callCore (eo := 192) (fo := 2312) (gc := 40) (gp := 42) (tag := faultTag f)
    (Q := Gh c r sp base len) hE H.toPieceCore (by decide) (by decide) (by decide) hA rfl
    (by rw [hreg]; rfl) (rs_mapped H rfl hg) hm hpc rfl hok hcov hrsp hrdi hrcx
    ((hm.regs .rsi _ hrsi).trans hg.prog) hs1 hPc
    (FrameOk.of_opStep H.on H.frame H.lookupsOff hs1 (fun _ _ ↦ not_inRegions_nil)
      (fun _ _ ↦ not_inRegions_nil)).1
    (H.toPieceCore.sitesOff_stepO hs1 hr1 fun _ _ ↦ rfl)
    (H.toPieceCore.errConstsAt_stepO hs1 hr1 fun _ _ ↦ rfl) hfault1 (by decide) rfl
    (fun _ q hq ↦ by cases hq) (fun _ ↦ hg.err)).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | h2
  · exact (pop_exit hp H h2).mono fun _ h ↦ .inl ⟨h.1, hrun, f, hmod, h.2⟩
  · exact .done _ (.inr h2)

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessStack
