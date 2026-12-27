module

public import ProverX64V3Clmul.Trace.Append.Body.DrowPoolDrop
public import ProverX64V3Clmul.Trace.Append.Body.XPoolWay

/-!
# The pool's way after the pooled publication, at the next table's entry (x86-64)

`XHead.wayOut` and `XHead.poolWay` for the table, for the runtime `σ2` and the lines `l2` that the pool contract's
`DrainEnd` returns from the view `md` of `drain`'s call:

- `drow_wayOut`: `PoolWay` at the wait's `out` for `σ2` and `l2`: the view's `PoolWay` (for the job's runtime `σ` and the
  loop's lines `l`), then the dispatch's step (`CallSince.dispatch`); the `Pool`'s `workers` and `len` words, the vtables' `call`
  slots, the statics, `WORKER_ID`, the words only the threads read and the dispatcher's entry of the array are the view's
  (`DrainEnd.run`: none is on `drain`'s stack, the counter or the counts, `LateFree`, `RtMem` or a row: a row's byte is `DSrc`,
  so `Loose` at the entry, and these are not);
- `drow_poolWay`: then the release (`PoolWay.of_release`), the fix-up (`PoolWay.of_writeL`: `IN_TASK`, the table's length, the
  chunks' entries) and the frees (`PoolWay.of_freeW`: `dst`'s and the tasks' blocks, their bytes `DSrc`, so `Loose` at the
  entry, no block live at the entry that `PoolWay` keeps live, and no line of `l2`) to the next table's entry, for the frees' last
  runtime `σF`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {D : DrowTab} {P : DrowPool D} {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}
  {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
  {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem}

/-- **`PoolWay` at the wait's `out`** (x86-64): from the view `md`'s `PoolWay` for the job's runtime `σ` and the loop's
lines `l`, the pool contract's `DrainEnd` to `dout` with the runtime `σ2` and the lines `l2`, and the workers' array as `Woken`
says. -/
theorem drow_wayOut (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    {st : MachineState} (r : JRaw D.t (tabKr D.t C m) rt S C m σT d0 σ hc cp dp dJ st.data) {md : MachineData}
    (w1 : PoolWay rt C m σ l md.dmem) (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p)
    {job : Job} (hjob : job.tasks = (tLayout D.t C hv dp cp).n) {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hD : DrainEnd Sd C.T job 0 (appendEff .drow cp (tLayout D.t C hv dp cp).bytes (tLayout D.t C hv dp cp).pos
      (tLayout D.t C hv dp cp).len (tLayout D.t C hv dp cp).n) (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l md
      { md with dmem := dout } σ2 l2)
    (hwk : Woken C.T C.wp σ.thr md.dmem dout) : PoolWay rt C m σ2 l2 dout := by
  have hP := h.toAppendCallPre
  have E := h.entry hT .xor
  have PP := h.pool hT
  obtain ⟨J, -⟩ := r.jobSt hX.tab.kind hP hE
  have hcon := (tabCtx hX.tab.kind hP J).hc
  have hthr : σ.thr = C.σ.thr := w1.since.threads.2
  have pnw : NoWrap C.p ProverAsm.Runtime.poolBytes := PP.pool.2.2.2.1
  have anw : NoWrap C.wp (workerBytes * C.T) := (PoolAt.array PP.pool).2
  have hlo := E.ready.2.2.1 hT
  obtain ⟨hrt2, htls2, -, hlive2, -, -, -⟩ := hD.step
  obtain ⟨cs, ht, hso⟩ := hD.run
  rw [hjob] at ht
  have e := appendEff_tiles (L := tLayout D.t C hv dp cp) ht md.dmem
  simp only [show (tLayout D.t C hv dp cp).chunkPtr = cp from rfl] at e
  rw [e] at hso
  have dsub : ∀ {q : BitVec 64}, scratch md (Sd + drainFrame) q → scratchRet m (S + 224) q := fun hq ↦
    (drain_sub hP hrsp (scratchRet_of_scratch hq)).1
  have late0 : ∀ {q : BitVec 64}, LateMem σ C.T C.tbs q → LateMem C.σ C.T C.tbs q := fun hq ↦ by
    unfold LateMem StartMem at hq ⊢
    rwa [hthr] at hq
  have arrIn : ∀ {i : Nat} {q : BitVec 64}, i < C.T → InRange (C.wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q →
      InRange C.wp (workerBytes * C.T) q := fun {i q} hi hq ↦ by
    have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
    have := anw
    unfold NoWrap workerBytes at this
    unfold InRange workerBytes at *
    bv_omega
  have poolArr : ∀ {q : BitVec 64}, InRange C.wp (workerBytes * C.T) q → ¬ InRange C.p ProverAsm.Runtime.poolBytes q :=
    fun ha hp ↦ ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers pnw anw ha hp
  have cntIn : ∀ {q : BitVec 64}, InRange (C.p + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts C.p q →
      InRange C.p ProverAsm.Runtime.poolBytes q := by
    rintro q (hx | hx | hx)
    · exact BarFix.sub hx (by unfold ProverAsm.Runtime.poolBytes poolCounter; omega) (by decide)
    · exact BarFix.sub hx (by unfold ProverAsm.Runtime.poolBytes poolEntry; omega) (by decide)
    · exact BarFix.sub hx (by unfold ProverAsm.Runtime.poolBytes poolExited; omega) (by decide)
  -- A byte not `Loose` at the entry is in no row (a row's byte is `DSrc`).
  have rowsOff : ∀ {q : BitVec 64}, ¬ Loose C.σ C.T C.lines C.regs m.dmem q → OffRows .drow (tLayout D.t C hv dp cp) q :=
    fun hn _ _ hi hr ↦ hn (tsrc_loose hT hE.jobLoop (drow_rowWhere hX hE r.a J hi hr).2)
  -- A byte that is none of the run's exceptions and not `Loose`: the view's.
  have outEq : ∀ q, ¬ scratchRet m (S + 224) q →
      ¬ (InRange (C.p + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts C.p q) → ¬ LateFree σ C.wp C.T C.tbs q →
      ¬ Loose C.σ C.T C.lines C.regs m.dmem q → dout.get? q = md.dmem.get? q := by
    intro q h1 h2 h3 h4
    refine (hso q fun hx ↦ ?_).trans (doneTo_out hcon (rowsOff h4) _ _ _ _)
    rcases hx with hx | hx | hx | ⟨hx, -⟩
    · exact h1 (dsub hx)
    · rw [hrdi] at hx
      exact h2 hx
    · exact h3 hx
    · exact h4 (w1.since.loose (.inl hx))
  have pbLoose : ∀ {q : BitVec 64}, PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q →
      ¬ Loose C.σ C.T C.lines C.regs m.dmem q := fun {q} hpb ↦ by
    have h' := E.shared.2.2.2.1 q hpb
    rintro ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨rg, hrg, hin⟩)
    · exact h'.2.1 h1
    · exact isSome_not_isNone (E.poolBytes_mapped hT hpb) h1
    · exact h'.2.2.2 ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
    · exact h'.2.2.2 ⟨rg, List.mem_append_right _ hrg, hin⟩
  -- The `Pool`'s words from `p + 576` (`workers`, `len`).
  have poolW : ∀ {o : Nat} {q : BitVec 64}, 576 ≤ o → o + 8 ≤ 592 → InRange (C.p + BitVec.ofNat 64 o) 8 q →
      dout.get? q = md.dmem.get? q := by
    intro o q ho1 ho2 hq
    have hp : InRange C.p ProverAsm.Runtime.poolBytes q :=
      BarFix.sub hq (show o + 8 ≤ ProverAsm.Runtime.poolBytes by unfold ProverAsm.Runtime.poolBytes; omega) (by decide)
    have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := Or.inl (Or.inl ⟨hT, .inl hp⟩)
    refine outEq q (E.shared.2.2.2.1 q hpb).1 (fun hx ↦ ?_) (fun hx ↦ ?_) (pbLoose hpb)
    · have := pnw
      unfold NoWrap ProverAsm.Runtime.poolBytes at this
      rcases hx with hx | hx | hx
      · unfold InRange at hx hq; unfold poolCounter at hx; bv_omega
      · unfold InRange at hx hq; unfold poolEntry at hx; bv_omega
      · unfold InRange at hx hq; unfold poolExited at hx; bv_omega
    · rcases hx with lm | ⟨i, -, hi, ha⟩
      · exact (hlo q (late0 lm)).1 hp
      · exact poolArr (arrIn hi ha) hp
  -- The dispatcher's entry of the workers' array.
  have arrEq : ∀ q, InRange C.wp workerBytes q → dout.get? q = md.dmem.get? q := by
    intro q ha0
    have ha : InRange C.wp (workerBytes * C.T) q := by
      have := hT
      unfold InRange workerBytes at ha0 ⊢
      omega
    have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := Or.inl (Or.inl ⟨hT, .inr (.inl ha)⟩)
    refine outEq q (E.shared.2.2.2.1 q hpb).1 (fun hx ↦ poolArr ha (cntIn hx)) (fun hx ↦ ?_) (pbLoose hpb)
    rcases hx with lm | ⟨i, h0, hi, hl'⟩
    · exact (hlo q (late0 lm)).2.1 ha
    · have h1' := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      have := anw
      unfold NoWrap workerBytes at this
      unfold InRange workerBytes at ha0 hl'
      unfold workerBytes at h1'
      bv_omega
  -- The vtables' `call` slots, the statics, `WORKER_ID`.
  have statEq : ∀ q, (∃ tb : Tbl, InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange C.cell 8 q →
      dout.get? q = md.dmem.get? q := by
    intro q hq
    have hF : (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange C.it 1 q ∨
        InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q :=
      hq.imp_right fun hq ↦ hq.imp_right fun hq ↦ .inr (.inl hq)
    obtain ⟨h1, h2, h3, h4, -⟩ := h.fixed q (.inl (CallG.fixed_of hF))
    have hit : ¬ InRange C.it 1 q := fun hit ↦ by
      obtain rfl := eq_of_inRange_one hit
      have hii : InRange C.it 1 C.it := by simp [InRange]
      rcases hq with ⟨t, ht⟩ | hs | hc
      · have hv := h.vtIt t _ ht
        rw [addr_of_sub'] at hv
        exact hv hii
      · exact h.pub.itStatics hs
      · exact h.pub.itCell hc
    have hn : ¬ Loose C.σ C.T C.lines C.regs m.dmem q := by
      rintro ((h5 | h5 | ⟨i, hi, h5⟩) | ⟨r, hr, hin⟩)
      · exact h2 h5
      · exact isSome_not_isNone h1 h5
      · exact h3 ⟨_, lineLiveE hP hT hi h5, h5⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · obtain ⟨tb, htb⟩ := rows_hdr h.sfNw hin
          exact h.noHdr hF tb htb
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hit hin
        · exact h3 ⟨r, h.blk_live hr, hin⟩
    have npm : ¬ PoolMem C.p C.wp C.T m.dmem q := fun hpm ↦ by
      rcases hq with ⟨t, ht⟩ | hq | hq
      · have hi : (q - (t.vt + BitVec.ofNat 64 vtableCall)).toNat < 8 := by unfold InRange at ht; exact ht
        have h6 := h.poolVt hT t _ hi
        rw [ProverX64V3Clmul.Runtime.addr_of_sub'] at h6
        exact h6 hpm
      · have h6 := PP.statics q hpm
        rcases hq with hq | hq | hq
        · exact h6.1 (Or.inl hq : DispatchStatics C.cell q)
        · exact h6.1 (Or.inr (Or.inl hq) : DispatchStatics C.cell q)
        · exact h6.2 hq
      · exact (PP.statics q hpm).1 (Or.inr (Or.inr hq) : DispatchStatics C.cell q)
    refine outEq q h4 (fun hx ↦ npm ⟨hT, .inl (cntIn hx)⟩) (fun hx ↦ ?_) hn
    rcases hx with lm | ⟨i, -, hi, ha⟩
    · have hl := hlo q (late0 lm)
      rcases hq with ⟨t, ht⟩ | hq | hq
      · have hi : (q - (t.vt + BitVec.ofNat 64 vtableCall)).toNat < 8 := by unfold InRange at ht; exact ht
        have h6 := h.lateVt hT t _ hi
        rw [ProverX64V3Clmul.Runtime.addr_of_sub'] at h6
        exact h6 (late0 lm)
      · rcases hq with hq | hq | hq
        · exact hl.2.2.1 (Or.inl hq : DispatchStatics C.cell q)
        · exact hl.2.2.1 (Or.inr (Or.inl hq) : DispatchStatics C.cell q)
        · exact hl.2.2.2 hq
      · exact hl.2.2.1 (Or.inr (Or.inr hq) : DispatchStatics C.cell q)
    · exact npm ⟨hT, .inr (.inl (arrIn hi ha))⟩
  -- The words that only the threads' code reads.
  have roEq : ∀ q, ThreadRo q → dout.get? q = md.dmem.get? q := by
    intro q hq
    have h' := E.shared.2.2.2.2.1 hT q hq
    have hm := (E.shared.2.2.2.2.2 hT).1 q (.inr hq)
    have rdy := (E.ready.2.2.2 hT).2.2 q hq
    have hn : ¬ Loose C.σ C.T C.lines C.regs m.dmem q := by
      rintro ((h5 | h5 | ⟨i, hi, h5⟩) | ⟨rg, hrg, hin⟩)
      · exact h'.2.1 h5
      · exact isSome_not_isNone hm h5
      · exact h'.2.2.2.1 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩, h5⟩
      · exact E.ro hT q hq ⟨rg, hrg, hin⟩
    refine outEq q h'.1 (fun hx ↦ rdy.1 ⟨hT, .inl (cntIn hx)⟩) (fun hx ↦ ?_) hn
    rcases hx with lm | ⟨i, -, hi, ha⟩
    · exact rdy.2 (late0 lm)
    · exact rdy.1 ⟨hT, .inr (.inl (arrIn hi ha))⟩
  -- The dispatch's step.
  have hw : wordOf dout (C.p + BitVec.ofNat 64 poolWorkers) 8 = wordOf md.dmem (C.p + BitVec.ofNat 64 poolWorkers) 8 :=
    wordOf_congr fun j hj ↦ poolW (by unfold poolWorkers; omega) (by unfold poolWorkers; omega)
      (NativeRustcX64.Sym.Cfg.inRange_base_add hj)
  have ds : CallSince C.T C.p C.wp C.regs σ l md.dmem σ2 l2 dout :=
    CallSince.dispatch hD.step hD.saved.2 hw fun i hi hs ↦ Woken.started hwk arrEq hi hs
  refine
    { since := w1.since.trans ds
      live := fun b hb hnl hnr ↦ hlive2 b (w1.live b hb hnl hnr) fun i hi e ↦ ?_
      workers := w1.workers.of_agree fun i hi ↦
        poolW (by unfold poolWorkers; omega) (by unfold poolWorkers; omega) (NativeRustcX64.Sym.Cfg.inRange_base_add hi)
      len := w1.len.of_agree fun i hi ↦
        poolW (by unfold poolWorkersLen; omega) (by unfold poolWorkersLen; omega) (NativeRustcX64.Sym.Cfg.inRange_base_add hi)
      stat := fun q hq ↦ (statEq q hq).trans (w1.stat q hq)
      ro := fun q hq ↦ (roEq q hq).trans (w1.ro q hq)
      rt := hrt2
      tls := htls2 }
  -- A block live at the entry that `PoolWay` keeps is no line of `l`: a line's bytes are `Loose`, the block's are not.
  have hla := h.la
  have hpos : 0 < b.2 := (hla.2.2 _ hb).2.2.2.2.1
  have hq0 : InRange b.1 b.2 b.1 := by unfold InRange; simp; omega
  have hin : InRange (lineBlock (l i)).1 (lineBlock (l i)).2 b.1 := e ▸ hq0
  rcases w1.since.lines i hi _ hin with ((h1 | h1 | ⟨j, hj, h1⟩) | ⟨rg, hrg, h1⟩)
  · exact InLive.not_own hla ⟨b, hb, hq0⟩ h1
  · exact isSome_not_isNone (InLive.mapped hla ⟨b, hb, hq0⟩) h1
  · exact inRange_live_apart hla (lineLiveE hP hT hj h1) hb (fun e' ↦ hnl j hj e'.symm) h1 hq0
  · rcases List.mem_cons.mp hrg with rfl | hrg'
    · obtain ⟨tb, htb⟩ := rows_hdr h.sfNw h1
      exact (hP.fixed _ (.inl (.inl ⟨tb, .inl htb⟩))).2.2.1 ⟨b, hb, hq0⟩
    rcases List.mem_cons.mp hrg' with rfl | hrg''
    · have hfx := hP.fixed _ (.inl (CallG.fixed_of (.inr (.inr (.inl h1)))))
      exact hfx.2.2.1 ⟨b, hb, hq0⟩
    · exact inRange_live_apart hla (h.blk_live hrg'') hb (fun e' ↦ hnr (e' ▸ hrg)) h1 hq0

/-- **A live block of `DSrc` bytes at the job's runtime `σ`**, for the view's `DrainEnd` to `σ2` and `l2`: live at `σ2`,
none of `l2`'s lines (a line of `l2` is `RtMem` at the view), and none of the blocks live at the entry that `PoolWay` keeps
(those are live at `σL`, where an `DSrc` byte is in no live block but the `RowSet`'s and the parts', which are regions). -/
theorem drow_srcBlk (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    {st : MachineState} (r : JRaw D.t (tabKr D.t C m) rt S C m σT d0 σ hc cp dp dJ st.data) {md : MachineData}
    (hKv : Kept st.data.dmem md.dmem) (w1 : PoolWay rt C m σ l md.dmem)
    {job : Job} {eff : Claim → DataMem → DataMem} {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hD : DrainEnd Sd C.T job 0 eff (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l md { md with dmem := dout } σ2 l2)
    {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (hf : ∀ q, InRange b.1 b.2 q → DSrc D.t C m0 σL q) :
    b ∈ σ2.live ∧ (∀ i < C.T, 0 < (l2 i).2 → lineBlock (l2 i) ≠ b) ∧
      ∀ b0 ∈ C.σ.live, (∀ i < C.T, b0 ≠ lineBlock (C.lines i)) → b0 ∉ C.regs → b0 ≠ b := by
  have hP := h.toAppendCallPre
  obtain ⟨J, -⟩ := r.jobSt hX.tab.kind hP hE
  have hlo : LinesOff C l D.t := (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT).2
  have w0 : PoolWay rt C m σL l m0.dmem := (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT).1
  have hl := hE.1
  obtain ⟨-, -, hlines2, hlive2, -, -, -⟩ := hD.step
  have hla := J.la
  have hpos : 0 < b.2 := (hla.2.2 _ hb).2.2.2.2.1
  have hq0 : InRange b.1 b.2 b.1 := by unfold InRange; simp; omega
  have off := fun {q} (hin : InRange b.1 b.2 q) ↦ src_off h hT hE.jobLoop hlo w1.rt hb hin (hf q hin)
  refine ⟨hlive2 b hb fun i hi e ↦ (off hq0).2.2 i hi (.inr (e ▸ hq0)), fun i hi _ e ↦ ?_, fun b0 hb0 hnl hnr e ↦ ?_⟩
  · have hin : InRange (lineBlock (l2 i)).1 (lineBlock (l2 i)).2 b.1 := e ▸ hq0
    rcases hlines2 i hi _ hin with h1 | h1 | ⟨j, hj, h1⟩
    · exact InLive.not_own hla ⟨b, hb, hq0⟩ h1
    · exact isSome_not_isNone (hKv _ (InLive.mapped hla ⟨b, hb, hq0⟩)) h1
    · exact (off hq0).2.2 j hj (.inr h1)
  · subst e
    have hbL : b0 ∈ σL.live := w0.live b0 hb0 hnl hnr
    rcases hf _ hq0 with h1 | h1 | ⟨b', hb', hin'⟩
    · exact InLive.not_own hl.laL ⟨b0, hbL, hq0⟩ h1
    · exact isSome_not_isNone (InLive.mapped hl.laL ⟨b0, hbL, hq0⟩) h1
    · have hreg : b' ∈ C.regs := by
        rcases List.mem_append.mp hb' with hb' | hb'
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (CallG.mem_sfBlks hb')))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb'))
      have hbl' : b' ∈ C.σ.live := by
        rcases List.mem_append.mp hb' with hb' | hb'
        · exact hP.blk_live (List.mem_append_left _ (CallG.mem_sfBlks hb'))
        · exact hP.blk_live (List.mem_append_right _ hb')
      exact inRange_live_apart hP.la hb0 hbl' (fun e' ↦ hnr (e' ▸ hreg)) hq0 hin'

/-- **`PoolWay` at the pooled frees' end** (x86-64): from the view's `DrainEnd` to `dout` returning `σ2` and `l2` and the
workers' array as `Woken` says, through the release (`XRelW` to `s`), the fix-up (`XJEndG` to `stE`) and the frees (`dst` from
`σ2` to `σ1`, the tasks from `σ1` to `σF`), `PoolWay` at the frees' end for `σF` and `l2`. -/
theorem drow_poolWay (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    {st : MachineState} (r : JRaw D.t (tabKr D.t C m) rt S C m σT d0 σ hc cp dp dJ st.data) {md : MachineData}
    (hKv : Kept st.data.dmem md.dmem) (w1 : PoolWay rt C m σ l md.dmem) (hrsp : rspOf md = C.F - 8#64)
    (hrdi : reg md .rdi = C.p)
    {job : Job} (hjob : job.tasks = (tLayout D.t C hv dp cp).n) {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hD : DrainEnd Sd C.T job 0 (appendEff .drow cp (tLayout D.t C hv dp cp).bytes (tLayout D.t C hv dp cp).pos
      (tLayout D.t C hv dp cp).len (tLayout D.t C hv dp cp).n) (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l md
      { md with dmem := dout } σ2 l2)
    (hwk : Woken C.T C.wp σ.thr md.dmem dout) {s stE stD : MachineState} {σ1 σF : RtState} {d1 : DataMem}
    (hR : XRelW C.p C.F dout s.data)
    (hx : XJEndG K0 C.F C.sf (C.sf + BitVec.ofNat 64 D.t.H) hc.ptr C.it
      (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) (C.start D.t)
      (chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0)) s.data.dmem (C.Q D.t).pp stE)
    (hdst : (chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) = 0 ∧ σ1 = σ2 ∧ d1 = stE.data.dmem) ∨
      (chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) ≠ 0 ∧
        XFree rt S C.F σ2 stE.data.dmem σ1 d1 (dp, 8 * chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0))))
    (htask : (hv.cap.toNat = 0 ∧ σF = σ1 ∧ stD.data.dmem = d1) ∨
      (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 d1 σF stD.data.dmem (hv.ptr, 32 * hv.cap.toNat))) :
    PoolWay rt C m σF l2 stD.data.dmem := by
  have hP := h.toAppendCallPre
  have PP := h.pool hT
  obtain ⟨J, -, -, -, c, -⟩ := r.jobSt hX.tab.kind hP hE
  have rT := r.toT hX.tab.kind hP hE
  have a := r.a
  have hlo : LinesOff C l D.t := (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT).2
  obtain ⟨hl, -, -, -, -, g, -, -, -, -, -, -, -, -, -, -, -⟩ := id hE
  obtain ⟨-, -, -, -, hown2, -, -⟩ := hD.step
  have pnw : NoWrap C.p ProverAsm.Runtime.poolBytes := PP.pool.2.2.2.1
  have w95 : PoolWay rt C m σ2 l2 s.data.dmem :=
    PoolWay.of_release h hT (drow_wayOut hX h hT hE r w1 hrsp hrdi hjob hD hwk) hR.kept hR.same fun q hq ↦ by
      unfold NoWrap ProverAsm.Runtime.poolBytes at pnw
      rcases hq with hq | hq | hq <;> (unfold InRange at hq ⊢; bv_omega)
  -- A line of `l`: a block live at `σ`.
  have lineLive : ∀ {i : Nat} {q : BitVec 64}, i < C.T → InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q → InLive σ q :=
    fun {i q} hi hq ↦ by
      have hp : 0 < (l i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
        simp only [lineBlock, lineBytes, InRange, h0] at hq
        omega
      exact ⟨_, (w1.tls i hi).2.1 hp, hq⟩
  -- The fix-up's writes: `IN_TASK`, the table's length, the chunks' entries.
  obtain ⟨⟨-, -, -, -, hkE, hsE, -, -, -⟩, -⟩ := hx
  have hcap : chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) ≤ hc.cap.toNat := a.capC
  have entBuf : ∀ {c' : Nat} {q : BitVec 64}, c' < chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) →
      InRange (centry hc.ptr c' + 16#64) 8 q → InRange hc.ptr (24 * hc.cap.toNat) q := by
    intro c' q hc' hq
    have hnw := c.entNw
    unfold InRange centry at *
    bv_omega
  have lenHdr : ∀ {q : BitVec 64}, InRange (C.sf + BitVec.ofNat 64 D.t.H + BitVec.ofNat 64 24) 8 q → C.Hdr D.t q :=
    fun hq ↦ show InRange (C.sf + BitVec.ofNat 64 D.t.H) 32 _ from inRange_of_add hq (by omega) (by omega)
  have fixRt : ∀ q, C.Hdr D.t q ∨ InRange C.it 1 q → ¬ RtMem σ C.T l md.dmem q := fun q hq ↦ by
    obtain ⟨f1, f2, -, -⟩ := rT.fixedOff hP hE hq
    have hm : (st.data.dmem.get? q).isSome := by
      rcases hq with hq | hq
      · exact BarFix.mapped c.hdrM (show InRange (C.sf + BitVec.ofNat 64 D.t.H) 32 q from hq)
      · obtain rfl := eq_of_inRange_one hq
        have := c.itM 0 (by decide)
        rwa [add_ofNat_zero] at this
    rintro (h1 | h1 | ⟨i, hi, h1⟩)
    · exact f1 h1
    · exact isSome_not_isNone (hKv q hm) h1
    · exact f2 (lineLive hi h1)
  have wE : PoolWay rt C m σ2 l2 stE.data.dmem := by
    refine PoolWay.of_writeL h hT D.t w95 hkE hsE fun q hq ↦ ?_
    rcases hq with hq | hq | ⟨c', -, hc', hq⟩
    · exact ⟨.inr (.inr (.inl hq)), fun ho ↦ fixRt q (.inr hq) (hown2 q ho),
        (hP.fixed q (.inl (.inr (.inr (.inl hq))))).2.2.2.2⟩
    · exact ⟨.inr (.inr (.inr (lenHdr hq))), fun ho ↦ fixRt q (.inl (lenHdr hq)) (hown2 q ho),
        (hP.fixed q (.inl (.inl ⟨D.t, .inl (lenHdr hq)⟩))).2.2.2.2⟩
    · have hin := entBuf hc' hq
      have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hin; unfold InRange at hin; simp at hin
      have hmem : (hc.ptr, 24 * hc.cap.toNat) ∈ hc.block 24 := by
        simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
      have hb := (a.live _ hmem).1
      have hm := buf_dsrc hE a hin
      have off := src_off h hT hE.jobLoop hlo w1.rt hb hin hm
      refine ⟨.inr (.inl (tsrc_loose hT hE.jobLoop hm)), fun ho ↦ ?_,
        GotApart.mono ((rT.rtAt hP hE).2.2.2.1 _ hb) fun p hp ↦ by rw [eq_of_inRange_one hp]; exact hin⟩
      rcases hown2 q ho with h1 | h1 | ⟨i, hi, h1⟩
      · exact off.1 h1
      · exact isSome_not_isNone (hKv q (InLive.mapped J.la ⟨_, hb, hin⟩)) h1
      · exact off.2.2 i hi (.inr h1)
  -- `dst`'s free.
  set N := chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) with hN
  have dstSrc : ∀ q, InRange dp (8 * N) q → DSrc D.t C m0 σL q := fun q hq ↦ src_of_fresh hE.jobLoop (r.dst.fresh q hq)
  have w1' : PoolWay rt C m σ1 l2 d1 := by
    rcases hdst with ⟨-, rfl, rfl⟩ | ⟨h0, x1⟩
    · exact wE
    · have hb := r.dst.live (Nat.pos_of_ne_zero h0)
      obtain ⟨hb2, hlb, hne⟩ := drow_srcBlk hX h hT hE r hKv w1 hD hb dstSrc
      exact PoolWay.of_freeW h hT wE x1 hb2 (fun q hq ↦ tsrc_loose hT hE.jobLoop (dstSrc q hq)) hne hlb
  -- The tasks' free.
  rcases htask with ⟨-, rfl, rfl⟩ | ⟨h0, x2⟩
  · exact w1'
  · have hc0 : hv.cap ≠ 0 := fun e ↦ h0 (by rw [e]; rfl)
    have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
      simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
    have tSrc : ∀ q, InRange hv.ptr (32 * hv.cap.toNat) q → DSrc D.t C m0 σL q :=
      fun q hq ↦ (hl.freshT q ⟨_, hmem, hq⟩).elim .inl fun h1 ↦ .inr (.inl h1)
    have hbT := (J.tlive _ hmem).1
    obtain ⟨hb2, hlb, hne⟩ := drow_srcBlk hX h hT hE r hKv w1 hD hbT tSrc
    -- The tasks' block is not `dst`'s.
    have tneD : (hv.ptr, 32 * hv.cap.toNat) ≠ (dp, 8 * N) := fun e ↦ by
      have h0' : InRange hv.ptr (32 * hv.cap.toNat) hv.ptr := by unfold InRange; simp; omega
      have hT1 : InLive σT hv.ptr := ⟨_, (hl.live _ hmem).1, h0'⟩
      have hT2 : ¬ InRegions ((C.hc0 D.t).block 24) hv.ptr := fun ⟨b, hb, hin⟩ ↦ by
        obtain ⟨e', ho⟩ := g.buf _ ⟨b, hb, hin⟩
        have hk0 := hP.live_ok (hP.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))) hin
        exact (hl.freshT _ ⟨_, hmem, h0'⟩).elim ho (isSome_not_isNone (by rw [e']; exact hk0.2.2))
      have hd : InRange dp (8 * N) hv.ptr := by
        have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        simp only at e1 e2
        rw [← e1, ← e2]
        exact h0'
      exact (r.dst.off _ hd).2 ⟨hT1, hT2⟩
    have hb1 : (hv.ptr, 32 * hv.cap.toNat) ∈ σ1.live := by
      rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x1⟩
      · exact hb2
      · rw [x1.live]; exact (List.mem_erase_of_ne tneD).mpr hb2
    exact PoolWay.of_freeW h hT w1' x2 hb1 (fun q hq ↦ tsrc_loose hT hE.jobLoop (tSrc q hq)) hne hlb

/-- **The lines `l2` that the pooled dispatch's `DrainEnd` returns are none of a later table `nx`'s blocks or those of the
tables after it, nor the parts'** (`LinesOff C l2 nx`): such a block is live at the loop's start `σL` (`TabGap`) and at the job's
runtime `σ`, so its bytes are not `σ`'s and mapped, and none of the loop's lines `l` (`LinesOff C l D.t`, apart at `σL`); a line
of `l2` is `RtMem` at the view (`RtStep`). -/
theorem drow_linesOff (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    {st : MachineState} (r : JRaw D.t (tabKr D.t C m) rt S C m σT d0 σ hc cp dp dJ st.data) {md : MachineData}
    (hKv : Kept st.data.dmem md.dmem)
    {job : Job} {eff : Claim → DataMem → DataMem} {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hD : DrainEnd Sd C.T job 0 eff (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l md { md with dmem := dout } σ2 l2)
    {nx : Tbl} (hnx : D.t.idx < nx.idx) : LinesOff C l2 nx := by
  have hP := h.toAppendCallPre
  obtain ⟨J, -⟩ := r.jobSt hX.tab.kind hP hE
  have hlo : LinesOff C l D.t := (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT).2
  have w0 : PoolWay rt C m σL l m0.dmem := (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT).1
  obtain ⟨hl, -, -, -, -, g, -⟩ := id hE
  obtain ⟨-, -, hlines2, -, -, -, -⟩ := hD.step
  -- A block of a later table or of the parts, live at `σL`, not the table's old buffer: no line of `l2`.
  have off : ∀ {b : BitVec 64 × Nat}, b ∈ C.σ.live → b ∈ σL.live → b ∉ (C.hc0 D.t).block 24 →
      (∀ j < C.T, 0 < (l j).2 → lineBlock (l j) ≠ b) → ∀ i < C.T, lineBlock (l2 i) ≠ b := by
    intro b hb0 hbL hnb hlb i hi e
    have hpos : 0 < b.2 := (hP.la.2.2 _ hb0).2.2.2.2.1
    have hq0 : InRange b.1 b.2 b.1 := by unfold InRange; simp; omega
    have hbσ : b ∈ σ.live := r.a.blk b (hl.liveL b hbL) hnb
    have hin : InRange (lineBlock (l2 i)).1 (lineBlock (l2 i)).2 b.1 := e ▸ hq0
    rcases hlines2 i hi _ hin with h1 | h1 | ⟨j, hj, h1⟩
    · exact InLive.not_own J.la ⟨b, hbσ, hq0⟩ h1
    · exact isSome_not_isNone (hKv _ (InLive.mapped J.la ⟨b, hbσ, hq0⟩)) h1
    · have hp : 0 < (l j).2 := Nat.pos_of_ne_zero fun h0 ↦ by
        simp only [lineBlock, lineBytes, InRange, h0] at h1
        omega
      exact inRange_live_apart hl.laL ((w0.tls j hj).2.1 hp) hbL (hlb j hj hp) h1 hq0
  intro i hi _
  refine ⟨fun t ht hb ↦ ?_, fun hb ↦ ?_⟩
  · have hlt : D.t.idx < t.idx := Nat.lt_of_lt_of_le hnx ht
    have hne : t ≠ D.t := fun e ↦ by subst e; exact Nat.lt_irrefl _ hlt
    exact off (hP.blk_live (List.mem_append_left _ (CallG.mem_sfBlks hb))) (g.later t hlt _ hb).1
      (fun hb' ↦ hP.sfApart t D.t hne _ hb (CallG.buf_sfBlk hb'))
      (fun j hj hp e ↦ (hlo j hj hp).1 t (Nat.le_of_lt hlt) (e ▸ hb)) i hi rfl
  · exact off (hP.blk_live (List.mem_append_right _ hb)) (g.parts _ hb).1
      (fun hb' ↦ h.bpOther _ hb (CallG.mem_sfBlks (CallG.buf_sfBlk hb'))) (fun j hj hp e ↦ (hlo j hj hp).2 (e ▸ hb)) i hi rfl

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_wayOut
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_srcBlk
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_poolWay
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_linesOff
