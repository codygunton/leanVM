module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Steps35

/-!
# The segment worker (x86-64): the error's and the cursors' blocks freed (nodes 40 to 44)

- `dropE_step` (40): after the out's drop, `Ok(false)` to `fr1` or `free2`, an error to `fE1`
  (its site's `String` freed if of capacity not `0`);
- `fE1_step` (41): a `Witness` fault's message's `String` freed, else to `fr1` or `free2`;
- `fE2_step` (42): to `fr1` or `free2`;
- `fr1_step` (43), `free1_step` (44): the cursors' blocks freed, the output's decision kept
  (`Decided.keep`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region VecHdrAt)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell ExecError)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable segOut segMachine)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

variable {T : Type}

/-! ## The segment's blocks in another order -/

section
variable [Kraken.Labels]

/-- `RtNow` depends on its blocks' membership only. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Fr.RtNow.perm {f : Fr} {σ' : RtState} {bl bl' : List Region} {d : MachineData}
    (h : f.RtNow σ' bl d) (hp : bl.Perm bl') : f.RtNow σ' bl' d :=
  ⟨h.at', h.own, fun b ↦ by rw [h.live b, hp.mem_iff], fun b hb ↦ h.handed b (hp.mem_iff.mpr hb),
    h.hole, h.threads⟩

variable [GPowTable T] [SharedGPowTable T] {c : Call T}

/-- `Mid` depends on the segment's blocks' membership only. -/
theorem Mid.perm {cc : Nat} {σ' : RtState} {bl : Nat → List Region} {xb xb' : List Region}
    {F : Option (Nat → Cell)} {d : MachineData} (h : Mid c cc σ' bl xb F d) (hp : xb.Perm xb') :
    Mid c cc σ' bl xb' F d :=
  { h with
    rt := Fr.RtNow.perm h.rt (hp.append_right _)
    xbFoot := fun b hb ↦ h.xbFoot b (hp.mem_iff.mpr hb)
    xbDisj := ⟨⟨fun r hr ↦ h.xbDisj.1.1 r (hp.mem_iff.mpr hr),
      (hp.pairwise_iff fun h ↦ Or.symm h).mp h.xbDisj.1.2⟩,
      fun b hb ↦ h.xbDisj.2 b (hp.mem_iff.mpr hb)⟩ }

/-- `InSeg` depends on the segment's blocks' membership only. -/
theorem InSeg.perm {g : Nat → BitVec 64} {cc : Nat} {xb xb' : List Region} {F : Option (Nat → Cell)}
    {d : MachineData} (h : InSeg c g cc xb F d) (hp : xb.Perm xb') : InSeg c g cc xb' F d :=
  let ⟨σ', bl, hm⟩ := h.mid
  ⟨h.lo, h.hi, h.gh, h.df, σ', bl, hm.perm hp⟩

end

/-! ## Bytes a `free` from a later cut keeps -/

section
variable [Kraken.Labels] {c : Call T}

omit [Kraken.Labels] in
/-- **The worker's frame and the shared reads are not what the runtime may hand out.** -/
theorem reads_not_heapish [Kraken.Labels] (he : c.Entry) {q : BitVec 64} (h : c.K.reads q) :
    ¬c.fr.Heapish q := by
  have hr := he.rOk q (.inr (.inl h))
  rintro (ho | hu)
  · exact hr.2.1 ho
  · have := hr.1
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

/-- A byte of the frame is not what the runtime may hand out. -/
theorem fb_not_heapish (he : c.Entry) {o : Nat} (ho : o < frameSize + 8) : ¬c.fr.Heapish (c.fb o) :=
  fun hh ↦ Fr.heapish_not_clean hh he.ok.frame_clean (i := o) (by simpa [workerFrame] using ho) rfl

/-- **The bytes a `free` from a later cut keeps** (`free_call`'s): the segment's other blocks
`bo`, the shared reads, the frame past the call's return address. -/
theorem free_keeps (he : c.Entry) {E : Env} (h0 : E.regions[0]? = some (c.fr.base, frameSize + 8))
    {d1 : MachineData} {p : BitVec 64} {n : Nat} {rest bo : List Region}
    (hbo : ∀ b ∈ bo, b ∈ rest) (hap : ∀ b ∈ bo, Apart p n b.1 b.2) (hnw : NoWrap p n)
    (hnwb : ∀ b ∈ bo, NoWrap b.1 b.2) (hpn : ∀ i < n, c.fr.Heapish (p + BitVec.ofNat 64 i))
    (hxb : ∀ b ∈ bo, ∀ i < b.2, ¬FrameW c d1 (b.1 + BitVec.ofNat 64 i)) {q : BitVec 64}
    (hq : (∃ b ∈ bo, InRange b.1 b.2 q) ∨ c.K.reads q ∨
      (∃ o, 8 ≤ o ∧ o < frameSize ∧ q = c.fb o)) :
    ¬(InLim E retLim q ∨ InRange p n q ∨ (rspOf d1 = c.fr.base ∧ scratch d1 c.S q) ∨
      (c.fr.Heapish q ∧ ¬InRegions rest q)) := by
  have limF : ∀ {a}, InLim E retLim a → InRange c.fr.base frameSize a := fun {a} h ↦
    inLim_frame he h0 (by decide) h
  have pnot : ∀ {a}, InRange p n a → c.fr.Heapish a := fun {a} h ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_addr h
    exact hpn i hi
  rcases hq with ⟨b, hb, hin⟩ | hq | ⟨o, ho8, ho, rfl⟩
  · rintro (h | h | h | ⟨-, h⟩)
    · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
      exact hxb b hb i hi (FrameW.of_frame (limF h))
    · have ha := hap b hb
      have h1 := hnw
      have h2 := hnwb b hb
      unfold NoWrap at h1 h2
      rw [inRange_iff h1] at h
      rw [inRange_iff h2] at hin
      unfold Apart at ha
      omega
    · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
      exact hxb b hb i hi (FrameW.of_scratch h.1 h.2)
    · exact h ⟨b, hbo b hb, hin⟩
  · rintro (h | h | h | ⟨h, -⟩)
    · exact FrameW.not_reads he (d := d1) hq (FrameW.of_frame (limF h))
    · exact reads_not_heapish he hq (pnot h)
    · exact FrameW.not_reads he (d := d1) hq (FrameW.of_scratch h.1 h.2)
    · exact reads_not_heapish he hq h
  · have ho' : o < frameSize + 8 := by simp only [frameSize] at ho ⊢; omega
    rintro (h | h | ⟨hd, h⟩ | ⟨h, -⟩)
    · obtain ⟨w, hw, h1, h2⟩ := inLim_fb he h0 (by decide) ho' h
      simp only [retLim, List.mem_singleton] at hw
      subst hw
      dsimp only at h1 h2
      omega
    · exact fb_not_heapish he ho' (pnot h)
    · exact he.ok.not_scratch_clean hd he.ok.frame_clean (i := o)
        (by simp only [workerFrame, frameSize] at ho ⊢; omega) h
    · exact fb_not_heapish he ho' h

end

section
variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

omit [Kraken.Labels] in
/-- **The output's decision across writes** off its blocks, the shared reads and the frame's copy
of the out's rest. -/
theorem Decided.keep {g : Nat → BitVec 64} {cc : Nat}
    {r : Except ExecError (Bool × (WalkState T × SegOut))} {y : WalkState T × SegOut}
    {bo : List Region} {dw : DataMem} {d d' : MachineData} (h : Decided c g cc r y bo dw d)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hbo : ∀ q, InRegions bo q → ¬R q) (hrd : ∀ q, c.K.reads q → ¬R q)
    (himg : ∀ o, 8 ≤ o → o < frameSize → ¬R (c.fb o)) : Decided c g cc r y bo dw d' := by
  refine ⟨h.walk, ?_⟩
  have ho := h.out
  revert ho
  generalize (segOut (segMachine c.plan) r).map (·.2) = o
  cases o with
  | none => exact id
  | some _ =>
    rintro ⟨hb, hob, hdj, hk, hro, hi, h165, hrk⟩
    refine ⟨hb, hob, hdj, fun p hp ↦ ?_, hro, fun i h1 h2 ↦ ?_, h165, hrk⟩
    · exact (hs p (hp.elim (hbo p) (hrd p))).trans (hk p hp)
    · have e : c.fr.base + 1464#64 + BitVec.ofNat 64 i = c.fb (1464 + i) := by
        rw [addr_add]
      rw [← hi i h1 h2, e]
      exact hs _ (himg _ (by omega) (by simp only [frameSize]; omega))

end

/-! ## The steps -/

section
variable [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- An `Ok` result has ghost 150 `-1`; an error's is below `2 ^ 63`. -/
theorem res_ok_iff {g : Nat → BitVec 64} {r : Except ExecError (Bool × (WalkState T × SegOut))}
    {y : WalkState T × SegOut} {eb : List Region} (h : ResG g r y eb) :
    g 150 = BitVec.ofNat 64 (2 ^ 64 - 1) ↔ ∃ v, r = .ok v := by
  match r, h with
  | .ok (b, y'), h => exact ⟨fun _ ↦ ⟨_, rfl⟩, fun _ ↦ h.2.2.1⟩
  | .error e, h =>
    refine ⟨fun h1 ↦ ?_, fun ⟨_, h2⟩ ↦ nomatch h2⟩
    have := h.1
    rw [h1] at this
    exact absurd this (by decide)

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- `Ok`'s error blocks: none. -/
theorem res_ok_eb {g : Nat → BitVec 64} {r : Except ExecError (Bool × (WalkState T × SegOut))}
    {y : WalkState T × SegOut} {eb : List Region} (h : ResG g r y eb)
    (h150 : g 150 = BitVec.ofNat 64 (2 ^ 64 - 1)) : eb = [] := by
  match r, h with
  | .ok (b, y'), h => exact h.2.1
  | .error e, h =>
    have := h.1
    rw [h150] at this
    exact absurd this (by decide)

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- An error's blocks: its site's and its message's. -/
theorem resG_err {g : Nat → BitVec 64} {r : Except ExecError (Bool × (WalkState T × SegOut))}
    {y : WalkState T × SegOut} {eb : List Region} (h : ResG g r y eb)
    (h150 : g 150 ≠ BitVec.ofNat 64 (2 ^ 64 - 1)) :
    (∃ e, r = .error e) ∧ eb = errSite g ++ errMsg g := by
  match r, h with
  | .ok (b, y'), h => exact absurd h.2.2.1 h150
  | .error e, h => exact ⟨⟨e, rfl⟩, h.2⟩

/-- **After the out's drop** (`dropE`, node 40): `Ok(false)` to `fr1` or `free2`; an error to
`fE1`, its site's `String` freed if of capacity not `0`. -/
theorem dropE_step (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 40) dropE (Pdrop c) g st) : Goal k ρ c 40 g st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ok14, ok15, ok16, ok17, -⟩ := ok_outs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, r0, r1, -⟩ :=
    ok_outs_regs
  obtain ⟨cc, cb, r, y, eb, hseg, hpost, hgone⟩ := hA.p
  set E := dropE.envAt k g st.data with hE
  have h0 := region0 (B := dropE) rfl hA
  have hg : gOf [(165, noneTag)] E 26 = g 26 := by rw [gOf_none (by simp)]; rfl
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hseg.gh hseg.hi) wDropE ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `Ok(false)`, `n ≠ 0`: to `fr1`
    have h150 := (cond_ok (E := E) rfl hc.2.1).mpr rfl
    have hseg' : InSeg c g cc cb (cellsOf y) st.data := by
      rw [res_ok_eb hgone.res h150, List.nil_append] at hseg; exact hseg
    have hnn : 0 < c.nn := Nat.pos_of_ne_zero fun h0 ↦
      absurd ((cond_nn hpost.n hpost.nlt hc.1).mp h0) (by decide)
    exact .done _ (.inr ⟨43, _, At2.withP (B := fr1) (P := Pdec cbAll c) (P' := PdecN cbAll c) (none_dec he hA hm hpc ok14 rfl rfl rfl hseg' hpost hgone
      rfl) fun h ↦ ⟨h, hnn⟩,
      μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) hg⟩)
  · -- `Ok(false)`, `n = 0`: to `free2`
    have h150 := (cond_ok (E := E) rfl hc.2.1).mpr rfl
    have hseg' : InSeg c g cc cb (cellsOf y) st.data := by
      rw [res_ok_eb hgone.res h150, List.nil_append] at hseg; exact hseg
    have hn : c.nn = 0 := (cond_nn hpost.n hpost.nlt hc.1).mpr rfl
    exact .done _ (.inr ⟨45, _, none_dec he hA hm hpc ok15 rfl rfl rfl hseg' hpost hgone
      (by rw [hpost.curs.nil hn]; rfl),
      μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) hg⟩)
  · -- an error whose site has capacity `0`: to `fE1`
    have h150 : g 150 ≠ BitVec.ofNat 64 (2 ^ 64 - 1) := fun h ↦
      absurd ((cond_ok (E := E) rfl hc.2.1).mp h) (by decide)
    have hz : g 150 = 0 := (cond_zero (E := E) rfl hc.1).mpr rfl
    obtain ⟨⟨e, hr⟩, heb⟩ := resG_err hgone.res h150
    have hs0 : errSite g = [] := by simp only [errSite, hz, ↓reduceIte]
    have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf (mem_nil_of_edgeL ok16)
    have hseg' : InSeg c g cc (errMsg g ++ cb) (cellsOf y) st'.data := by
      rw [heb, hs0, List.nil_append] at hseg
      exact hseg.same he hd (hm.df.trans hseg.df) fun _ _ ↦ rfl
    exact .done _ (.inr ⟨41, _, seg_nextN (B := fE1) (j' := 41) (P' := PfE1 c) hA hm hpc ok16 rfl rfl rfl hseg.gh hpost.n hpost.nlt
      ⟨cc, cb, r, y, hseg', hpost, (heb ▸ hgone : Gone c g cc r y (errSite g ++ errMsg g)), e, hr⟩,
      μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) rfl⟩)
  · -- an error whose site has a block: freed, to `fE1`
    have h150 : g 150 ≠ BitVec.ofNat 64 (2 ^ 64 - 1) := fun h ↦
      absurd ((cond_ok (E := E) rfl hc.2.1).mp h) (by decide)
    have hz : g 150 ≠ 0 := fun h ↦ absurd ((cond_zero (E := E) rfl hc.1).mp h) (by decide)
    obtain ⟨⟨e, hr⟩, heb⟩ := resG_err hgone.res h150
    have hs1 : errSite g = [(g 151, (g 150).toNat)] := by simp only [errSite, hz, ↓reduceIte]
    have hseg' : InSeg c g cc ((g 151, (g 150).toNat) :: (errMsg g ++ cb)) (cellsOf y) st.data := by
      rw [heb, hs1] at hseg; exact hseg
    have hp0 : g 151 ≠ 0 := hseg'.ne_zero (List.mem_cons_self ..)
    exact (free_call (B := fE1) (j' := 41) (P' := PfE1 c) he hρ hA rfl rfl rfl rfl rfl hm hpc
      ok17 (fun a h ↦ inLim_frame he h0 (by decide) h) r0 r1 rfl hp0 hseg' hseg.gh hpost.n
      hpost.nlt fun st2 hseg2 _ ↦ ⟨cc, cb, r, y, hseg2, hpost, (heb ▸ hgone : Gone c g cc r y (errSite g ++ errMsg g)), e, hr⟩).monoR
      fun st2 h ↦ .inr ⟨41, _, h, μ_lt (by decide) (by decide) (by decide) (by decide)
        (by decide) rfl⟩

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- No message's block if the fault is not a `Witness`. -/
theorem msg_none_tag {g : Nat → BitVec 64} (h : ¬(g 153).toNat % 2 ^ 32 = 5) : errMsg g = [] := by
  unfold errMsg
  exact ite_eq_right fun h' ↦ absurd h'.1 h

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- No message's block if its capacity is `0`. -/
theorem msg_none_cap {g : Nat → BitVec 64} (h : g 154 = 0) : errMsg g = [] := by
  unfold errMsg
  exact ite_eq_right fun h' ↦ absurd h h'.2

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- A `Witness` fault's message's block. -/
theorem msg_some {g : Nat → BitVec 64} (h1 : (g 153).toNat % 2 ^ 32 = 5) (h2 : g 154 ≠ 0) :
    errMsg g = [(g 155, (g 154).toNat)] := by
  unfold errMsg
  exact ite_eq_left ⟨h1, h2⟩

/-- **After the error's site** (`fE1`, node 41): a `Witness` fault's message's `String` freed if of
capacity not `0`; else to `fr1` or `free2`. -/
theorem fE1_step (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 41) fE1 (PfE1 c) g st) : Goal k ρ c 41 g st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ok18, ok19, ok20, -⟩ := ok_outs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, r0, r1, -⟩ :=
    ok_outs_regs
  obtain ⟨cc, cb, r, y, hseg, hpost, hgone, e, hr⟩ := hA.p
  set E := fE1.envAt k g st.data with hE
  have h0 := region0 (B := fE1) rfl hA
  have hg : gOf [(165, noneTag)] E 26 = g 26 := by rw [gOf_none (by simp)]; rfl
  have nomsg : errMsg g = [] → InSeg c g cc cb (cellsOf y) st.data := fun h ↦ by
    rw [h, List.nil_append] at hseg; exact hseg
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hseg.gh hseg.hi) wFE1 ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- not a `Witness` fault, `n = 0`: to `free2`
    have htag : ¬(g 153).toNat % 2 ^ 32 = 5 := fun h ↦ absurd ((cond_tag (E := E) rfl hc.2.1).mp h) (by decide)
    have hn : c.nn = 0 := (cond_n hpost.n hpost.nlt hc.1).mpr rfl
    exact .done _ (.inr ⟨45, _, none_dec he hA hm hpc ok19 rfl rfl rfl
      (nomsg (msg_none_tag htag)) hpost hgone (by rw [hpost.curs.nil hn]; rfl),
      μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) hg⟩)
  · -- not a `Witness` fault, `n ≠ 0`: to `fr1`
    have htag : ¬(g 153).toNat % 2 ^ 32 = 5 := fun h ↦ absurd ((cond_tag (E := E) rfl hc.2.1).mp h) (by decide)
    have hnn := nn_pos (cond_n hpost.n hpost.nlt hc.1) rfl
    exact .done _ (.inr ⟨43, _, At2.withP (B := fr1) (P := Pdec cbAll c) (P' := PdecN cbAll c) (none_dec he hA hm hpc ok18 rfl rfl rfl
      (nomsg (msg_none_tag htag)) hpost hgone rfl) fun h ↦ ⟨h, hnn⟩,
      μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) hg⟩)
  · -- a message of capacity `0`, `n = 0`: to `free2`
    have h154 : g 154 = 0 := (cond_zero' (E := E) rfl hc.2.1).mpr rfl
    have hn : c.nn = 0 := (cond_n hpost.n hpost.nlt hc.1).mpr rfl
    exact .done _ (.inr ⟨45, _, none_dec he hA hm hpc ok19 rfl rfl rfl
      (nomsg (msg_none_cap h154)) hpost hgone (by rw [hpost.curs.nil hn]; rfl),
      μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) hg⟩)
  · -- a message of capacity `0`, `n ≠ 0`: to `fr1`
    have h154 : g 154 = 0 := (cond_zero' (E := E) rfl hc.2.1).mpr rfl
    have hnn := nn_pos (cond_n hpost.n hpost.nlt hc.1) rfl
    exact .done _ (.inr ⟨43, _, At2.withP (B := fr1) (P := Pdec cbAll c) (P' := PdecN cbAll c) (none_dec he hA hm hpc ok18 rfl rfl rfl
      (nomsg (msg_none_cap h154)) hpost hgone rfl) fun h ↦ ⟨h, hnn⟩,
      μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) hg⟩)
  · -- a `Witness` fault's message with a block: freed, to `fE2`
    have htag : (g 153).toNat % 2 ^ 32 = 5 := (cond_tag (E := E) rfl hc.2.1).mpr rfl
    have h154 : g 154 ≠ 0 := fun h ↦ absurd ((cond_zero' (E := E) rfl hc.1).mp h) (by decide)
    have hm1 : errMsg g = [(g 155, (g 154).toNat)] := msg_some htag h154
    have hseg' : InSeg c g cc ((g 155, (g 154).toNat) :: cb) (cellsOf y) st.data := by
      rw [hm1] at hseg; exact hseg
    have hp0 : g 155 ≠ 0 := hseg'.ne_zero (List.mem_cons_self ..)
    exact (free_call (B := fE2) (j' := 42) (P' := PfE2 c) he hρ hA rfl rfl rfl rfl rfl hm hpc
      ok20 (fun a h ↦ inLim_frame he h0 (by decide) h) r0 r1 rfl hp0 hseg' hseg.gh hpost.n
      hpost.nlt fun st2 hseg2 _ ↦ ⟨cc, cb, r, y, hseg2, hpost, hgone, e, hr⟩).monoR
      fun st2 h ↦ .inr ⟨42, _, h, μ_lt (by decide) (by decide) (by decide) (by decide)
        (by decide) rfl⟩

/-- **After the error's message** (`fE2`, node 42): to `fr1` or `free2`. -/
theorem fE2_step (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 42) fE2 (PfE2 c) g st) : Goal k ρ c 42 g st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ok21, ok22, -⟩ := ok_outs
  obtain ⟨cc, cb, r, y, hseg, hpost, hgone, -⟩ := hA.p
  have hg : gOf [(165, noneTag)] (fE2.envAt k g st.data) 26 = g 26 := by
    rw [gOf_none (by simp)]; rfl
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hseg.gh hseg.hi) wFE2 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hnn : 0 < c.nn := Nat.pos_of_ne_zero fun h0 ↦
      absurd ((cond_nn hpost.n hpost.nlt hc.1).mp h0) (by decide)
    exact .done _ (.inr ⟨43, _, At2.withP (B := fr1) (P := Pdec cbAll c) (P' := PdecN cbAll c) (none_dec he hA hm hpc ok21 rfl rfl rfl hseg hpost hgone
      rfl) fun h ↦ ⟨h, hnn⟩,
      μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) hg⟩)
  · have hn : c.nn = 0 := (cond_nn hpost.n hpost.nlt hc.1).mpr rfl
    exact .done _ (.inr ⟨45, _, none_dec he hA hm hpc ok22 rfl rfl rfl hseg hpost hgone
      (by rw [hpost.curs.nil hn]; rfl),
      μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) hg⟩)

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- The cursors' blocks with `n ≠ 0`. -/
theorem CursB.pos {g : Nat → BitVec 64} {cb : List Region} (h : CursB c g cb) (hn : 0 < c.nn) :
    g 41 ≠ 0 ∧ g 42 ≠ 0 ∧ cb = [(g 42, c.blk), (g 41, c.blk)] :=
  h.elim (fun h ↦ absurd h.1 (by omega)) fun h ↦ h.2

/-- **`start(b)`'s cursors freed** (`fr1`, node 43), the output's decision kept. -/
theorem fr1_step (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 43) fr1 (PdecN cbAll c) g st) : Goal k ρ c 43 g st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ok23, -⟩ := ok_outs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, r0, r1,
    -⟩ := ok_outs_regs
  obtain ⟨⟨cc, cb, r, y, bo, dw, hseg, hpost, hdec⟩, hnn⟩ := hA.p
  obtain ⟨h41, h42, hcb⟩ := hpost.curs.pos hnn
  have h0 := region0 (B := fr1) rfl hA
  have hseg' : InSeg c g cc ((g 42, c.blk) :: (bo ++ [(g 41, c.blk)])) (cellsOf y) st.data := by
    have h : InSeg c g cc (bo ++ cb) (cellsOf y) st.data := hseg
    rw [hcb] at h
    exact h.perm List.perm_middle
  obtain ⟨σ', bl, hmid⟩ := hseg'.mid
  have hpw := List.pairwise_cons.mp hmid.xbDisj.1.2
  have keeps : ∀ {d1 : MachineData} {q : BitVec 64}, ((∃ b ∈ bo, InRange b.1 b.2 q) ∨ c.K.reads q ∨
      (∃ o, 8 ≤ o ∧ o < frameSize ∧ q = c.fb o)) →
      ¬(InLim (fr1.envAt k g st.data) retLim q ∨ InRange (g 42) c.blk q ∨
        (rspOf d1 = c.fr.base ∧ scratch d1 c.S q) ∨
        (c.fr.Heapish q ∧ ¬InRegions (bo ++ [(g 41, c.blk)]) q)) :=
    fun hq ↦ free_keeps he h0 (fun b hb ↦ List.mem_append_left _ hb)
      (fun b hb ↦ hpw.1 b (List.mem_append_left _ hb))
      (hmid.xbDisj.1.1 _ (List.mem_cons_self ..))
      (fun b hb ↦ hmid.xbDisj.1.1 b (List.mem_cons_of_mem _ (List.mem_append_left _ hb)))
      (fun i hi ↦ hmid.rt.heapish (List.mem_append_left _ (List.mem_cons_self ..)) i hi)
      (fun b hb i hi ↦ FrameW.not_xb he hmid
        (List.mem_cons_of_mem _ (List.mem_append_left _ hb)) hi) hq
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hseg.gh hseg.hi) wFr1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  refine (free_call (B := free1) (j' := 44) (P' := PdecN cbA c) he hρ hA rfl rfl rfl rfl rfl hm
    hpc ok23 (fun a h ↦ inLim_frame he h0 (by decide) h) r0 r1 rfl h42 hseg' hseg.gh hpost.n
    hpost.nlt fun st2 hseg2 hso ↦ ⟨⟨cc, cb, r, y, bo, dw, ?_, hpost,
      hdec.keep hso (fun q hq ↦ keeps (.inl (let ⟨b, hb, h⟩ := hq; ⟨b, hb, h⟩)))
        (fun q hq ↦ keeps (.inr (.inl hq))) fun o h1 h2 ↦ keeps (.inr (.inr ⟨o, h1, h2, rfl⟩))⟩,
      hnn⟩).monoR fun st2 h ↦ .inr ⟨44, _, h, μ_lt (by decide) (by decide) (by decide)
        (by decide) (by decide) rfl⟩
  have e : cbA c.nn (g 41) cb = [(g 41, c.blk)] :=
    by simp only [cbA, Nat.pos_iff_ne_zero.mp hnn, ↓reduceIte]
  change InSeg c g cc (bo ++ cbA c.nn (g 41) cb) (cellsOf y) st2.data
  rw [e]
  exact hseg2

/-- **`start(a)`'s cursors freed** (`free1`, node 44), the output's decision kept. -/
theorem free1_step (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 44) free1 (PdecN cbA c) g st) : Goal k ρ c 44 g st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ok24, -⟩ := ok_outs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    r0, r1, -⟩ := ok_outs_regs
  obtain ⟨⟨cc, cb, r, y, bo, dw, hseg, hpost, hdec⟩, hnn⟩ := hA.p
  obtain ⟨h41, -, -⟩ := hpost.curs.pos hnn
  have h0 := region0 (B := free1) rfl hA
  have hseg' : InSeg c g cc ((g 41, c.blk) :: bo) (cellsOf y) st.data := by
    rw [show cbA c.nn (g 41) cb = [(g 41, c.blk)] from
      by simp only [cbA, Nat.pos_iff_ne_zero.mp hnn, ↓reduceIte]] at hseg
    exact hseg.perm (List.perm_append_singleton _ _)
  obtain ⟨σ', bl, hmid⟩ := hseg'.mid
  have hpw := List.pairwise_cons.mp hmid.xbDisj.1.2
  have keeps : ∀ {d1 : MachineData} {q : BitVec 64}, ((∃ b ∈ bo, InRange b.1 b.2 q) ∨ c.K.reads q ∨
      (∃ o, 8 ≤ o ∧ o < frameSize ∧ q = c.fb o)) →
      ¬(InLim (free1.envAt k g st.data) retLim q ∨ InRange (g 41) c.blk q ∨
        (rspOf d1 = c.fr.base ∧ scratch d1 c.S q) ∨ (c.fr.Heapish q ∧ ¬InRegions bo q)) :=
    fun hq ↦ free_keeps he h0 (fun b hb ↦ hb) (fun b hb ↦ hpw.1 b hb)
      (hmid.xbDisj.1.1 _ (List.mem_cons_self ..))
      (fun b hb ↦ hmid.xbDisj.1.1 b (List.mem_cons_of_mem _ hb))
      (fun i hi ↦ hmid.rt.heapish (List.mem_append_left _ (List.mem_cons_self ..)) i hi)
      (fun b hb i hi ↦ FrameW.not_xb he hmid (List.mem_cons_of_mem _ hb) hi) hq
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hseg.gh hseg.hi) wFree1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  refine (free_call (B := free2) (j' := 45) (P' := Pdec cbNone c) he hρ hA rfl rfl rfl rfl rfl
    hm hpc ok24 (fun a h ↦ inLim_frame he h0 (by decide) h) r0 r1 rfl h41 hseg' hseg.gh hpost.n
    hpost.nlt fun st2 hseg2 hso ↦ ⟨cc, cb, r, y, bo, dw, ?_, hpost,
      hdec.keep hso (fun q hq ↦ keeps (.inl (let ⟨b, hb, h⟩ := hq; ⟨b, hb, h⟩)))
        (fun q hq ↦ keeps (.inr (.inl hq))) fun o h1 h2 ↦ keeps (.inr (.inr ⟨o, h1, h2, rfl⟩))⟩).monoR
    fun st2 h ↦ .inr ⟨45, _, h, μ_lt (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl⟩
  rw [show cbNone c.nn _ cb = [] from rfl, List.append_nil]
  exact hseg2

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
