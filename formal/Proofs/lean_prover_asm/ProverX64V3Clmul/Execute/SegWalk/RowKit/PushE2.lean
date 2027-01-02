module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushCert
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushE1
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: after `malloc`

- `mret_stop`: a null block, the allocation failure;
- `mret_pushed`: the chunks' `Vec` with room, to the new chunk's room (`pushedCut`);
- `mret_grow`: the chunks' `Vec` full, the chunks' `grow_one` (`Push.grow`, the old chunks'
  headers moved with its block), to `pushedCut`, or a stop entry in it.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (eq64)

public section

variable [Host] {k : Nat} {r : DC}

omit [Host] in
/-- The block of a `Vec` with a capacity. -/
private theorem block_of_cap {v : VecHdr} {size : Nat} (h : 0 < v.cap.toNat) : (v.ptr, size * v.cap.toNat) ∈ v.block size := by
  unfold VecHdr.block
  split
  · next h0 => rw [h0] at h; simp at h
  · exact List.mem_singleton_self _

namespace DC

variable {T : DT} {g : Nat → BitVec 64} {st : MachineState} {b : PB} {σc : RtState}
  {nb : List Region}

/-- The return slot below `R` is the callees' stack. -/
theorem ret_pw (P : r.Loc) {p : BitVec 64} (hp : InRange (r.c.R - 8#64) 8 p) : r.PW p := by
  refine .inl ?_
  have hT := P.on.rt.1.1
  have htop := P.on.rt.1.2.1
  rw [P.mid.rsp] at hT htop
  unfold scratchRet
  rw [P.mid.rsp]
  obtain ⟨w1, -, -⟩ := FrameAddress.window_iff (p := p) (S := r.c.S) (by omega) (by omega)
  have e8 : (r.c.R - 8#64).toNat = r.c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have := (ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega)).1 hp
  rw [e8] at this
  have e1 : (r.c.R - BitVec.ofNat 64 (r.c.S + 8)).toNat = r.c.R.toNat - (r.c.S + 8) :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1]
  omega

/-- A byte of table `t`'s or of the push's blocks is not the return slot. -/
theorem not_ret (P : r.Loc) (hb : r.BaseOk b) {d : MachineData} (H : r.Push b σc nb d)
    {p : BitVec 64} (hp : InRange r.tA 32 p ∨ InRegions nb p) : ¬ InRange (r.c.R - 8#64) 8 p := by
  intro hr
  have hf : InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p :=
    inRange_of_off (o := 0) (k := 8) P.fr.noWrap (by unfold frameReg frameRegBytes; omega)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hr)
  rcases hp with hp | ⟨y, hy, hin⟩
  · obtain ⟨hnw, e, h1, -, h8, -⟩ := tA_nums P
    have e8 : (r.c.R - 8#64).toNat = r.c.R.toNat - 8 :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
    have := (ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega)).1 hr
    have := (ProverX64V3Clmul.Runtime.inRange_iff hnw).1 hp
    omega
  · rcases H.byte hb hy hin with h | h
    · exact frame_not_O P hf h
    · exact not_isNone_of_isSome (mapped_byte P.fr.mapped hf) h

/-- **A byte a call left**: table `t`'s or of the push's blocks, not a gift. -/
theorem call_keep (P : r.Loc) (hb : r.BaseOk b) {d d' : MachineData} (H : r.Push b σc nb d)
    (hr : rspOf d = r.c.R - 8#64) {σ' : RtState} {G Gr : BitVec 64 → Prop}
    (hrt : RtPostRel r.c.rt r.c.S σc σ' G Gr d d') {p : BitVec 64}
    (hp : InRange r.tA 32 p ∨ InRegions nb p) (hG : ¬ G p) : d'.dmem.get? p = d.dmem.get? p := by
  obtain ⟨n1, n2, n3⟩ := H.stable P hb hr hp
  refine hrt.2.2.2.1 p fun hc ↦ ?_
  rcases hc with h | h | h | h
  · exact n1 h
  · exact n2 h
  · exact hG h
  · exact not_isNone_of_isSome n3 h

/-- The null test: ghost 48. -/
theorem nullC_eval {E : Env} (h : nullC.eval E = false) : E.vars 48 ≠ 0 := by
  intro h0
  have : nullC.eval E = true := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.vars 48) (E.vars 48)) (BitVec.ofNat 64 0) = _
    rw [h0, and64_self]; rfl
  rw [this] at h; cases h

/-- The null test that holds. -/
theorem nullC_true {E : Env} (h : nullC.eval E = true) : E.vars 48 = 0 := by
  have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.vars 48) (E.vars 48)) (BitVec.ofNat 64 0) = true := h
  rw [and64_self] at h
  simpa [CmpOp.apply, Sym.low] using h

/-- The full test: the chunks' `Vec`'s length and capacity. -/
theorem fullC_eval {E : Env} {len cap : Nat} (hl : (Sym.load 0 (T.off + 24) 8).eval E = BitVec.ofNat 64 len)
    (hc : (Sym.load 0 (T.off + 8) 8).eval E = BitVec.ofNat 64 cap) (h1 : len < 2 ^ 64)
    (h2 : cap < 2 ^ 64) : (fullC T).eval E = !decide (len = cap) := by
  show (!CmpOp.apply .eq .W64 ((Sym.load 0 (T.off + 24) 8).eval E)
    ((Sym.load 0 (T.off + 8) 8).eval E)) = _
  rw [hl, hc, eq64 h1 h2]

/-- **A null block**: the allocation failure. -/
theorem mret_stop {E : RunCfg} (hR : E.Ok) (hI : HIn E r.ctx) (hp : Placed code k) (W : DW T)
    {st' : MachineState} (hA : r.At k (mretCut T) r.qMret g st)
    (hm : Match ((mretCut T).envAt k g st.data) W.mret0 st'.data)
    (hc : CondsOk ((mretCut T).envAt k g st.data) [(nullC, true)])
    (hpc : st'.pc = Host.addrOf (k + 10657)) :
    Eventually E.tr E.Stp st' := by
  obtain ⟨hg, -, -, hnull, -⟩ := hA.p
  have hrs : (mretCut T).rs = rs0 ++ [] := rfl
  obtain ⟨h0, -⟩ := RC.env_gh (k := k) hrs hg (d := st.data)
  obtain ⟨d', pc'⟩ := st'
  simp only at hpc hm
  subst hpc
  exact RC.stop_at hI hA h0 hm W.rsp.1 fun m h1 h2 h3 ↦ stop10657 hR hp h1 h2 h3 (hnull (nullC_true hc.1))

omit [Host] in
theorem inR_mono {a p : BitVec 64} {n m : Nat} (h : n ≤ m) (hp : InRange a n p) : InRange a m p := by
  unfold InRange at *; omega

/-- A byte of table `t` at `j`. -/
theorem tA_byte (P : r.Loc) {j : Nat} (hj : j < 32) :
    InRange r.tA 32 (r.tA + BitVec.ofNat 64 j) ∧ (16 ≤ j → ¬ InRange r.tA 16 (r.tA + BitVec.ofNat 64 j)) := by
  obtain ⟨hnw, -⟩ := tA_nums P
  have e := toNat_off hnw hj
  unfold NoWrap at hnw
  refine ⟨(ProverX64V3Clmul.Runtime.inRange_iff hnw).2 ⟨by omega, by omega⟩, fun h16 h ↦ ?_⟩
  have := (ProverX64V3Clmul.Runtime.inRange_iff (by omega)).1 h
  omega

/-- **The chunks' `Vec` with room**: to the new chunk's room. -/
theorem mret_pushed (P : r.Loc) (hTr : r.T = T) (W : DW T)
    {st' : MachineState} (hA : r.At k (mretCut T) r.qMret g st)
    (hm : Match ((mretCut T).envAt k g st.data) W.mret1 st'.data)
    (hc : CondsOk ((mretCut T).envAt k g st.data) [(fullC T, true), (nullC, false)])
    (hpc : st'.pc = Host.addrOf (k + (pushedCut T).i)) :
    r.At k (pushedCut T) r.qPushed (gOf (σPushed T) ((mretCut T).envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, hmod, -, hnn⟩ := hA.p
  set E := (mretCut T).envAt k g st.data with hE
  have hrs : (mretCut T).rs = rs0 ++ [] := rfl
  have hchk := W.ok
  simp only [drainOk, drainChecks, drainDChecks, drainedChecks, newChecks, rowChecks,
    List.cons_append, List.nil_append, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨hok, hcov⟩, -⟩ := hchk
  have hp0 : g 48 ≠ 0 := nullC_eval hc.2.1
  obtain ⟨b, σc, hb, H, hTa, h48a⟩ := hnn hp0
  obtain ⟨hk, hso⟩ := RC.leaf_same hA hm hok
  have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a :=
    fun a ↦ hso a fun ⟨q, hq, _⟩ ↦ by cases hq
  have H' := H.write P hb hk (X := fun _ ↦ False) (fun a _ ↦ hsame a) (fun _ h ↦ h.elim)
    (fun _ h _ ↦ h.elim) (fun _ h _ ↦ h.elim)
  have hTa' : RowTableAl st'.data.dmem r.tA r.xT :=
    rowTableAt_agree (t := r.t) hTa fun p _ ↦ hsame p
  obtain ⟨RA, -⟩ := hb.rows P
  have hcnt : r.xT.count = r.nR := (RA.counts r.t r.Tok.ht).trans (by rw [r.sZ_rows])
  obtain ⟨w0, -, w16, hle⟩ := hTa.outer
  change r.L ≤ _ at hle
  have hlen := tA_load (k := k) hTr hrs hg (d := st.data) (o := T.off + 24) (j := 16) (by omega) w16
  have hcap := tA_load (k := k) hTr hrs hg (d := st.data) (o := T.off + 8) (j := 0) (by omega)
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact w0)
  have hfc : (fullC T).eval E = true := hc.1
  rw [fullC_eval hlen hcap (by have := r.xT.outer.cap.isLt; change r.L < _; omega)
    r.xT.outer.cap.isLt] at hfc
  have hne : r.L ≠ r.xT.outer.cap.toNat := by simpa using hfc
  have h48 : gOf (σPushed T) E 48 = g 48 := Arith.Reads.RC.gOf_keep rfl
  have h49 : gOf (σPushed T) E 49 = BitVec.ofNat 64 r.L := (gOf_of rfl).trans hlen
  have e : r.ob ++ [(g 48, r.cb)] = r.xT.outer.block 24 ++ (r.cBk ++ [(g 48, r.cb)]) :=
    List.append_assoc _ _ _
  refine RC.next hA hm hpc hok (by simpa using hcov) W.hb_mret (by rfl) (fresh2_none (by simp [pushedCut, mkCut, rs0]))
    (fun q hq ↦ by simp [pushedCut, mkCut] at hq) rfl
    ⟨hmod, b, σc, r.xT.outer, ⟨hb, by rw [h48, ← e]; exact H', by rw [h48]; exact hp0,
      by omega, hTa'.outer, hTa'.chunks, hcnt ▸ hTa'.count, hTa'.cap, hTa'.align.1, by rw [h48]; exact h48a⟩, h49⟩

/-- **The chunks' `Vec` full**: the chunks' `grow_one`, to the new chunk's room, or a stop
entry in it. `hrl`: the table's rows are fewer than `2 ^ 32`, so the new layout is valid. -/
theorem mret_grow {E : RunCfg} (hR : E.Ok) (hF : E.Full) (hI : HIn E r.ctx) (P : r.Loc) (hTr : r.T = T) (W : DW T)
    (hG : GrowOneE E T.chunksSym 24 8 r.c.rt r.c.S) (hrl : r.nR < 2 ^ 32) {st1 : MachineState}
    (hA : r.At k (mretCut T) r.qMret g st)
    (hm : Match ((mretCut T).envAt k g st.data) W.mret2 st1.data)
    (hc : CondsOk ((mretCut T).envAt k g st.data) [(fullC T, false), (nullC, false)])
    (hpc : Stop.Ok ((mretCut T).envAt k g st.data) k st1 (.call T.chunksSym T.pushed)) :
    Eventually E.tr (fun st2 ↦
      r.At k (pushedCut T) r.qPushed (gC (σPushed T) [] [] ((mretCut T).envAt k g st.data)
        st2.data) st2 ∨ E.Stp st2) st1 := by
  obtain ⟨hg, hdf, hmod, -, hnn⟩ := hA.p
  set V := (mretCut T).envAt k g st.data with hV
  have hrs : (mretCut T).rs = rs0 ++ [] := rfl
  obtain ⟨h0, -, -, -, -⟩ := RC.env_gh (k := k) hrs hg (d := st.data)
  have hchk := W.ok
  simp only [drainOk, drainChecks, drainDChecks, drainedChecks, newChecks, rowChecks,
    List.cons_append, List.nil_append, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨⟨⟨⟨hcall, hwl⟩, hcov⟩, hrdi⟩, hrsp1⟩, -⟩ := hchk
  have hp0 : g 48 ≠ 0 := nullC_eval hc.2.1
  obtain ⟨b, σc, hb, H, hTa, h48a⟩ := hnn hp0
  have hk1 := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf hwl
  have hret : ∀ a, InLim V [(0, 0, 8)] a → InRange (r.c.R - 8#64) 8 a := fun a ha ↦ by
    obtain ⟨q, hq, hin⟩ := inLim_range ha
    rw [List.mem_singleton.1 hq] at hin
    dsimp only at hin
    rwa [Env.base_eq h0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hin
  have e : r.ob ++ [(g 48, r.cb)] = r.xT.outer.block 24 ++ (r.cBk ++ [(g 48, r.cb)]) :=
    List.append_assoc _ _ _
  have H1 := H.write P hb hk1 (X := InLim V [(0, 0, 8)]) hso1
    (fun a ha ↦ .inl (ret_pw P (hret a ha)))
    (fun a ha ⟨y, hy, hin⟩ ↦ (not_ret P hb H (.inr ⟨y, H.chunks y hy, hin⟩) (hret a ha)).elim)
    (fun a ha _ ↦ .inl (hret a ha))
  rw [e] at H1
  have hr1 : rspOf st1.data = r.c.R - 8#64 := by
    rw [leaf_rsp hrs hg hm hrsp1]; exact BitVec.add_zero _
  have hTa1 : RowTableAl st1.data.dmem r.tA r.xT := rowTableAt_agree (t := r.t) hTa fun p hp ↦
    hso1 p fun ha ↦ not_ret P hb H (hp.imp id fun ⟨y, hy, hin⟩ ↦
      ⟨y, List.mem_append_left _ hy, hin⟩) (hret p ha)
  obtain ⟨w0, -, w16, hle⟩ := hTa.outer
  change r.L ≤ _ at hle
  have hlen := tA_load (k := k) hTr hrs hg (d := st.data) (o := T.off + 24) (j := 16) (by omega) w16
  have hcap := tA_load (k := k) hTr hrs hg (d := st.data) (o := T.off + 8) (j := 0) (by omega)
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact w0)
  have hfc : (fullC T).eval V = false := hc.1
  rw [fullC_eval hlen hcap (by have := r.xT.outer.cap.isLt; change r.L < _; omega)
    r.xT.outer.cap.isLt] at hfc
  have hfull : r.L = r.xT.outer.cap.toNat := by simpa using hfc
  have hfit : ProverX64V3Clmul.Runtime.GrowFits 24 r.xT.outer := by
    have hcnt : r.xT.count = r.nR := ((hb.rows P).1.counts r.t r.Tok.ht).trans (by rw [r.sZ_rows])
    have hL : r.L = (r.nR + chunkRows - 1) / chunkRows := hcnt ▸ hTa.nChunks
    refine .of_lt (by decide) ?_
    rw [← hfull, hL]
    unfold chunkRows
    omega
  have hrdi1 : reg st1.data .rdi = r.tA := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show V.base 0 + _ = _
    rw [Env.base_eq h0, ← BitVec.add_zero r.tA, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      ← tA_eq hTr 0, Nat.add_zero]
    rw [show ((T.off : Int) + 8) = ((T.off + 8 : Nat) : Int) by omega, BitVec.ofInt_natCast]
  obtain ⟨hnwA, eA, hoff1, hoff2, h8, htop⟩ := tA_nums P
  have hoffT : T.off = rowsOff r.t := by rw [← hTr]; exact r.Tok.hoff
  have hRP := H1.rtPre P hb hr1
  -- `grow_one`'s precondition
  have hPc : GrowOnePreFor 24 r.c.rt r.c.S σc r.xT.outer st1.data := by
    have hsk := stack_noWrap hRP.1
    have hS8 := hRP.1.1
    rw [hr1] at hS8 hsk
    have e8 : (r.c.R - 8#64).toNat = r.c.R.toNat - 8 :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
    have eS : (r.c.R - 8#64 - BitVec.ofNat 64 r.c.S).toNat = r.c.R.toNat - 8 - r.c.S := by
      rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]
    have hblk : ∀ y ∈ r.xT.outer.block 24, y ∈ r.xT.outer.block 24 ++ (r.cBk ++ [(g 48, r.cb)]) :=
      fun y hy ↦ List.mem_append_left _ hy
    refine ⟨.of_push P.align hr1 (hm.df.trans hdf), hRP, by rw [hrdi1]; exact ⟨hTa1.outer.1, hTa1.outer.2.1⟩, hTa1.cap,
      fun y hy ↦ ⟨H1.mem_live (hblk y hy), (H1.blk (hblk y hy)).1, (H1.blk (hblk y hy)).2.1⟩,
      ⟨fun x hx ↦ ?_, ?_⟩, fun p ⟨q, hq, hin⟩ ho ↦ ?_, fun l hl i hi hin ↦ ?_⟩
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · show NoWrap (reg st1.data .rdi) 16
        rw [hrdi1]; unfold NoWrap at hnwA ⊢; omega
      · exact stack_noWrap hRP.1
      · exact (H1.blk (hblk x hx)).2.1
    · have hyF : ∀ y ∈ r.xT.outer.block 24, Apart y.1 y.2 (frameReg r.c.R).1 (frameReg r.c.R).2 :=
        fun y hy ↦ P.rows.frame y (mem_ob (List.mem_append_left _ hy))
      have hyS : ∀ y ∈ r.xT.outer.block 24,
          Apart y.1 y.2 (r.c.R - 8#64 - BitVec.ofNat 64 r.c.S) (r.c.S + 16) :=
        fun y hy ↦ P.off.stack y (mem_ob (List.mem_append_left _ hy))
      refine List.pairwise_cons.2 ⟨fun z hz ↦ ?_, List.pairwise_cons.2 ⟨fun z hz ↦ ?_, ?_⟩⟩
      · rw [hrdi1]
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · unfold stackRegion Apart; rw [hr1, eS, eA]; omega
        · have := hyF z hz
          unfold frameReg frameRegBytes Apart at this; rw [e8] at this
          unfold Apart; rw [eA]; omega
      · have := hyS z hz
        unfold stackRegion Apart; rw [hr1, eS]; unfold Apart at this; rw [eS] at this; omega
      · unfold VecHdr.block; split <;> simp
    · rw [List.mem_singleton.1 hq, hrdi1] at hin
      exact H1.pw_not_own P hb (pw_tA P (inR_mono (by dsimp only; omega) hin)) ho
    · rw [hrdi1] at hin
      exact (hb.frameOk P).got l hl i hi (BaseOk.tA_frame P (inR_mono (by decide) hin))
  have hkeep : ∀ {σ' : RtState} {m2 : MachineData}, RtPostRel r.c.rt r.c.S σc σ'
      (fun q ↦ InRange (reg st1.data .rdi) 16 q ∨ InRegions (r.xT.outer.block 24) q) (InRegions (r.xT.outer.block 24)) st1.data m2 →
      ∀ j, 16 ≤ j → j < 32 →
        m2.dmem.get? (r.tA + BitVec.ofNat 64 j) = st1.data.dmem.get? (r.tA + BitVec.ofNat 64 j) :=
    fun hrt j h1 h2 ↦ call_keep P hb H1 hr1 hrt (.inl (tA_byte P h2).1) fun hG ↦ hG.elim
      (fun h ↦ (tA_byte P h2).2 h1 (hrdi1 ▸ h)) fun ⟨y, hy, hin⟩ ↦
        BaseOk.rb_not_frame P (mem_ob (List.mem_append_left _ hy)) hin
          (BaseOk.tA_frame P (tA_byte P h2).1)
  have hspec := hG σc r.xT.outer
  have hkg : ∀ {σ' : RtState} {G : BitVec 64 → Prop} {m2 : MachineData}, RtPostRel r.c.rt r.c.S σc σ' G (InRegions (r.xT.outer.block 24)) st1.data m2 →
      Kept st1.data.dmem m2.dmem := fun h ↦ hF.kept (hI.rt ▸ hRP.2.1) (hI.rt ▸ h.2.1) h.2.2.1 (G := InRegions (r.xT.outer.block 24))
    (fun _ ⟨y, hy, hin⟩ ↦ ⟨y, H1.mem_live (List.mem_append_left _ hy), hin⟩) h.1.2
  have hgi : GrowIn E σc r.c.S 24 r.xT.outer st1.data := ⟨hI.onStk hr1, fun d q hq ↦
    hR.stk d q (hI.frame q (BaseOk.tA_frame P (inR_mono (n := 16) (m := 32) (by decide) (by rwa [hrdi1] at hq)))), Push.thaw hI P hb H1 hr1 fun q hq ↦
      hq.imp (fun hq ↦ BaseOk.tA_frame P (inR_mono (n := 16) (m := 32) (by decide) (by rwa [hrdi1] at hq))) fun ⟨y, hy, hin⟩ ↦ ⟨y, List.mem_append_left _ hy, hin⟩, .inr hfit⟩
  refine callRt P (by rw [hrs]; rfl) hA hm hpc rfl hcall hspec ⟨hPc, hgi⟩ (fun m2 hq ↦ ?_) hcov
    W.hb_mretC (by rfl) rfl
    fun st2 hq ↦ ?_
  · obtain ⟨σ', h', hrt, -, -, -, -, -, -, -, -, -, -, hdf2⟩ := hq
    refine ⟨hdf2.2, ⟨hrt.1.1, hkg hrt⟩, fun a ha ↦ ?_⟩
    rcases Push.chg hb H1 hr1 hrt (X := InRange (reg st1.data .rdi) 16)
      (fun q hq ↦ hq.imp id fun ⟨y, hy, hin⟩ ↦ ⟨y, List.mem_append_left _ hy, hin⟩) ha
      with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr ⟨(0, T.off + 8, T.off + 24), List.mem_singleton_self _, _, _, h0, ?_⟩)
      rw [hrdi1] at h
      have := (ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwA; omega)).1 h
      have e8 : (r.c.R - 8#64).toNat = r.c.R.toNat - 8 :=
        ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
      dsimp only; rw [e8]; omega
  · obtain ⟨σ', h', hrt, hraw, hcapP, hcapB, hal8, hblL, hbytes, hlive, hmv, hno, -, hhk2, -⟩ := hq
    have hcapP' : h'.cap.toNat = max (2 * r.xT.outer.cap.toNat) 4 := hcapP
    have H2 := Push.grow P hb H1 hr1 (a := reg st1.data .rdi)
      (fun q hq ↦ by rw [hrdi1] at hq; exact inR_mono (by decide) hq) hrt (hkg hrt) hno hlive hmv hhk2
    have h48 : gC (σPushed T) [] [] V st2.data 48 = g 48 :=
      RC.gC_keep rfl rfl
    have h49 : gC (σPushed T) [] [] V st2.data 49 = BitVec.ofNat 64 r.L := by
      rw [← hlen]; simp [gC, sv, σPushed]; rfl
    have wl := hTa1.outer.2.2.1
    have wc := hTa1.count
    refine ⟨fresh2_none (by simp [pushedCut, mkCut, rs0]),
      fun q hq ↦ by simp [pushedCut, mkCut] at hq,
      hmod, b, σ', h', ⟨hb, by rw [h48]; exact H2, by rw [h48]; exact hp0, by omega,
        ⟨by rw [← hrdi1]; exact hraw.1, by rw [← hrdi1]; exact hraw.2,
          wl.of_agree fun i hi ↦ ?_, by omega⟩,
        fun i hi ↦ vecHdr_moved hbytes (by omega) (hTa1.chunks i hi), ?_, hcapB,
        ⟨(hrt.2.2.1.2.2 _ (hblL _ (block_of_cap (by omega))).1).2.2.1, hal8⟩, by rw [h48]; exact h48a⟩, h49⟩
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_lit_ofNat]
      exact hkeep hrt _ (by omega) (by omega)
    · obtain ⟨RA, -⟩ := hb.rows P
      have hcnt : r.xT.count = r.nR := (RA.counts r.t r.Tok.ht).trans (by rw [r.sZ_rows])
      rw [← hcnt]
      refine wc.of_agree fun i hi ↦ ?_
      rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, add_lit_ofNat]
      exact hkeep hrt _ (by omega) (by omega)

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
