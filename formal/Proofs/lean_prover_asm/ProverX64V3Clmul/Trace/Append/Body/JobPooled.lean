module

public import ProverX64V3Clmul.Trace.Append.Body.JobDispatch
public import ProverX64V3Clmul.Trace.Append.Body.SetHead
public import ProverX64V3Clmul.Trace.Append.Body.XPoolFree
public import ProverX64V3Clmul.Trace.Append.Body.XPoolWay

/-!
# After a table's pooled dispatch: its rows, the pool's way, the pool free (x86-64)

ONE PROOF FOR EVERY TABLE of what the pool's contract's `DrainEnd` says, from the view `md` of `drain`'s call to the memory `dout` at the
wait's end (the runtime `σ2`, the lines `l2`), and after the release (`XRelL`):

- `job_poolKeep`: a byte off `DrainEnd.run`'s exceptions (`drain`'s stack, the `Pool`, `LateFree`, `RtMem` at the view) is as in `doneTo`
  of the view; `PoolWayNew.poolRt`: none of the `Pool`'s bytes is `RtMem`.
- `job_wayOut`: `PoolWayNew` at `dout` for `σ2` and `l2`: the view's, then the dispatch's step (`CallSince.dispatch`); the `Pool`'s `workers`
  and `len` words, the vtables' `call` slots, the statics, `WORKER_ID`, the words only the threads read and the dispatcher's entry of the
  array are the view's (none is an exception or a row: a row's byte is `DSrc`, so `Loose` at the entry, and these are not).
- `job_poolOut`: the `Pool`'s words from `p + 536` to `p + 560` at `dout` are the view's. `job_relFree`: so after the release the dispatch
  lock is free, `Pool::entry` closed, the result mutex free and no payload.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-- **A table's claims over a tiling are its tasks in order**, for rows of any kind `k` (`appendEff_tiles` is the `.drow` one):
`runClaims (appendEff …)` over the contract's tiling of tasks `0` to `n` is `doneTo k L 0 n 0`. -/
theorem appendEff_tilesK {k : RowKind} {L : AppendLayout} {T : Nat} {cs : List Claim} (ht : Tiles T 0 L.n cs) (d : DataMem) :
    runClaims (appendEff k L.chunkPtr L.bytes L.pos L.len L.n) cs d = doneTo k L 0 L.n 0 d := by
  have e : appendEff k L.chunkPtr L.bytes L.pos L.len L.n = loopEff (fun t d ↦ taskW k L t d) := by
    funext c d
    rfl
  rw [e, ht.runClaims_loop]
  rfl

section
variable [Host] {tb : Tbl} {K : BitVec 64 → Prop} {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}
  {σT σ σL : RtState} {d0 dJ : DataMem} {m0 : MachineData} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}
  {l : Nat → BitVec 64 × Nat} {job : Job} {pr : Reg64}

/-- **A byte of the `Pool` is not `RtMem`** where `PoolWayNew` holds, for its runtime `σ` and lines `l`: mapped there (`pool_mapped`),
and neither `σ`'s nor in a line of `l` (those are `Loose` at the entry, `PoolWayNew.since`; the `Pool`'s bytes are not). -/
theorem PoolWayNew.poolRt (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {d : DataMem} (hway : PoolWayNew rt C m σ l d)
    {q : BitVec 64} (hq : InRange C.p ProverAsm.Runtime.poolBytes q) : ¬ RtMem σ C.T l d q := by
  have E := h.entry hT .xor
  have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := Or.inl (Or.inl ⟨hT, .inl hq⟩)
  have h' := E.shared.2.2.2.1 q hpb
  have notLoose : ¬ Loose C.σ C.T C.lines C.regs m.dmem q := by
    rintro ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨rg, hrg, hin⟩)
    · exact h'.2.1 h1
    · exact isSome_not_isNone (E.poolBytes_mapped hT hpb) h1
    · exact h'.2.2.2 ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
    · exact h'.2.2.2 ⟨rg, List.mem_append_right _ hrg, hin⟩
  rintro (h1 | h1 | ⟨i, hi, h1⟩)
  · exact notLoose (hway.since.own q h1)
  · exact isSome_not_isNone (BarFix.mapped (pool_mapped h hT hway) hq) h1
  · exact notLoose (hway.since.lines i hi q h1)

/-- **A byte off `DrainEnd.run`'s exceptions and the release's writes** (`drain`'s stack, the `Pool`, `LateFree`, `RtMem` at the
view `md`) is, after the release, as in `doneTo` of the view. -/
theorem job_poolKeep {md : MachineData} (hrdi : reg md .rdi = C.p) (hjob : job.tasks = (tLayout tb C hv dp cp).n) {dout : DataMem} {σ2 : RtState}
    {l2 : Nat → BitVec 64 × Nat}
    (hD : DrainEnd Sd C.T job 0 (appendEff tb.kind cp (tLayout tb C hv dp cp).bytes (tLayout tb C hv dp cp).pos
      (tLayout tb C hv dp cp).len (tLayout tb C hv dp cp).n) (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l md
      { md with dmem := dout } σ2 l2)
    {s : MachineData} (hR : XRelL pr C.p C.F dout s) {q : BitVec 64} (hs : ¬ scratch md (Sd + drainFrame) q)
    (hp : ¬ InRange C.p ProverAsm.Runtime.poolBytes q) (hl : ¬ LateFree σ C.wp C.T C.tbs q)
    (hrm : ¬ RtMem σ C.T l md.dmem q) :
    s.dmem.get? q = (doneTo tb.kind (tLayout tb C hv dp cp) 0 (tLayout tb C hv dp cp).n 0 md.dmem).get? q := by
  obtain ⟨cs, ht, hso⟩ := hD.run
  rw [hjob] at ht
  have e := appendEff_tilesK (k := tb.kind) (L := tLayout tb C hv dp cp) ht md.dmem
  simp only [show (tLayout tb C hv dp cp).chunkPtr = cp from rfl] at e
  rw [e] at hso
  refine (hR.same q fun hw ↦ hp ?_).trans (hso q fun hx ↦ ?_)
  · rcases hw with hw | hw | hw <;> exact BarFix.sub hw (by unfold ProverAsm.Runtime.poolBytes; omega) (by decide)
  · rcases hx with hx | (hx | hx) | hx | ⟨hx, -⟩
    · exact hs hx
    · rw [hrdi] at hx
      exact hp (BarFix.sub hx (by unfold ProverAsm.Runtime.poolBytes poolCounter; omega) (by decide))
    · rw [hrdi] at hx
      rcases hx with hx | hx
      · exact hp (BarFix.sub hx (by unfold ProverAsm.Runtime.poolBytes poolEntry; omega) (by decide))
      · exact hp (BarFix.sub hx (by unfold ProverAsm.Runtime.poolBytes poolExited; omega) (by decide))
    · exact hl hx
    · exact hrm hx

/-- **`PoolWayNew` at the wait's `out`** (x86-64): from the view `md`'s `PoolWayNew` for the job's runtime `σ` and the loop's
lines `l`, the pool contract's `DrainEnd` to `dout` with the runtime `σ2` and the lines `l2`, and the workers' array as `Woken`
says. -/
theorem job_wayOut (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : JobLoop tb K rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m K (tblCtx C tb σT d0) σ hc cp (chunksOf (tblCtx C tb σT d0).E) (chunksOf (tblCtx C tb σT d0).E) dJ)
    {st : MachineData} (J : JobSt S C m tb hv dp cp σ st) {md : MachineData}
    (w1 : PoolWayNew rt C m σ l md.dmem) (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p) (hjob : job.tasks = (tLayout tb C hv dp cp).n) {dout : DataMem} {σ2 : RtState}
    {l2 : Nat → BitVec 64 × Nat}
    (hD : DrainEnd Sd C.T job 0 (appendEff tb.kind cp (tLayout tb C hv dp cp).bytes (tLayout tb C hv dp cp).pos
      (tLayout tb C hv dp cp).len (tLayout tb C hv dp cp).n) (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l md
      { md with dmem := dout } σ2 l2)
    (hwk : Woken C.T C.wp σ.thr md.dmem dout) : PoolWayNew rt C m σ2 l2 dout := by
  have hP := h.toAppendCallPre
  have E := h.entry hT .xor
  have PP := h.pool hT
  have hcon := (jobCtx hP J).hc
  have hthr : σ.thr = C.σ.thr := w1.since.threads.2
  have pnw : NoWrap C.p ProverAsm.Runtime.poolBytes := PP.pool.2.2.2.1
  have anw : NoWrap C.wp (workerBytes * C.T) := (PoolAt.array PP.pool).2
  have hlo := E.ready.2.2.1 hT
  obtain ⟨hrt2, htls2, -, hlive2, -, -, -⟩ := hD.step
  obtain ⟨cs, ht, hso⟩ := hD.run
  rw [hjob] at ht
  have e := appendEff_tilesK (k := tb.kind) (L := tLayout tb C hv dp cp) ht md.dmem
  simp only [show (tLayout tb C hv dp cp).chunkPtr = cp from rfl] at e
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
  have rowsOff : ∀ {q : BitVec 64}, ¬ Loose C.σ C.T C.lines C.regs m.dmem q → OffRows tb.kind (tLayout tb C hv dp cp) q :=
    fun hn _ _ hi hr ↦ hn (tsrc_loose hT hE (job_rowWhere hE hA J hi hr).2)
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
    have rdy := (E.ready.2.2.2.1 hT).2.2 q hq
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
    CallSince.dispatch hD.step hD.saved.2 hw (fun i hi hs ↦ Woken.started hwk arrEq hi hs)
      (w1.toPoolWay.dispatchIds hrdi hD.ids)
  refine
    { since := w1.since.trans ds
      live := fun b hb hnl hnr ↦ hlive2 b (w1.live b hb hnl hnr) fun i hi e ↦ ?_
      new := fun b hb hn q hq ↦ by
        by_cases hb' : b ∈ σ.live
        · exact w1.new b hb' hn q hq
        · exact w1.since.loose (.inl (hD.step.2.2.2.2.2.1 b hb hb' q hq))
      workers := w1.workers.of_agree fun i hi ↦
        poolW (by unfold poolWorkers; omega) (by unfold poolWorkers; omega) (NativeRustcX64.Sym.Cfg.inRange_base_add hi)
      len := w1.len.of_agree fun i hi ↦
        poolW (by unfold poolWorkersLen; omega) (by unfold poolWorkersLen; omega) (NativeRustcX64.Sym.Cfg.inRange_base_add hi)
      stat := fun q hq ↦ (statEq q hq).trans (w1.stat q hq)
      ro := fun q hq ↦ (roEq q hq).trans (w1.ro q hq)
      rt := hrt2
      tls := htls2 }
  -- A block live at the entry that `PoolWayNew` keeps is no line of `l`: a line's bytes are `Loose`, the block's are not.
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

/-- **The `Pool`'s words from `p + 536` at the wait's `out` are the view's.** -/
theorem job_poolOut (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : JobLoop tb K rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m K (tblCtx C tb σT d0) σ hc cp (chunksOf (tblCtx C tb σT d0).E) (chunksOf (tblCtx C tb σT d0).E) dJ)
    {st : MachineData} (J : JobSt S C m tb hv dp cp σ st) {md : MachineData}
    (hway : PoolWayNew rt C m σ l md.dmem) (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p) (hjob : job.tasks = (tLayout tb C hv dp cp).n) {dout : DataMem} {σ2 : RtState}
    {l2 : Nat → BitVec 64 × Nat}
    (hD : DrainEnd Sd C.T job 0 (appendEff tb.kind cp (tLayout tb C hv dp cp).bytes (tLayout tb C hv dp cp).pos
      (tLayout tb C hv dp cp).len (tLayout tb C hv dp cp).n) (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l md
      { md with dmem := dout } σ2 l2)
    {q : BitVec 64} (hq : InRange (C.p + BitVec.ofNat 64 536) 24 q) : dout.get? q = md.dmem.get? q := by
  have hP := h.toAppendCallPre
  have E := h.entry hT .xor
  have PP := h.pool hT
  have hcon := (jobCtx hP J).hc
  have hthr : σ.thr = C.σ.thr := hway.since.threads.2
  have pnw : NoWrap C.p ProverAsm.Runtime.poolBytes := PP.pool.2.2.2.1
  have anw : NoWrap C.wp (workerBytes * C.T) := (PoolAt.array PP.pool).2
  have hlo := E.ready.2.2.1 hT
  have hp : InRange C.p ProverAsm.Runtime.poolBytes q :=
    BarFix.sub hq (by unfold ProverAsm.Runtime.poolBytes; omega) (by decide)
  have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := Or.inl (Or.inl ⟨hT, .inl hp⟩)
  have h' := E.shared.2.2.2.1 q hpb
  have notLoose : ¬ Loose C.σ C.T C.lines C.regs m.dmem q := by
    rintro ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨rg, hrg, hin⟩)
    · exact h'.2.1 h1
    · exact isSome_not_isNone (E.poolBytes_mapped hT hpb) h1
    · exact h'.2.2.2 ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
    · exact h'.2.2.2 ⟨rg, List.mem_append_right _ hrg, hin⟩
  obtain ⟨cs, ht, hso⟩ := hD.run
  rw [hjob] at ht
  have e := appendEff_tilesK (k := tb.kind) (L := tLayout tb C hv dp cp) ht md.dmem
  simp only [show (tLayout tb C hv dp cp).chunkPtr = cp from rfl] at e
  rw [e] at hso
  refine (hso q fun hx ↦ ?_).trans
    (doneTo_out hcon (fun _ _ hi hr ↦ notLoose (tsrc_loose hT hE (job_rowWhere hE hA J hi hr).2)) _ _ _ _)
  rcases hx with hx | hx | hx | ⟨hx, -⟩
  · exact h'.1 (drain_sub hP hrsp (scratchRet_of_scratch hx)).1
  · rw [hrdi] at hx
    unfold NoWrap ProverAsm.Runtime.poolBytes at pnw
    rcases hx with hx | hx | hx
    · unfold InRange poolCounter at hx; unfold InRange at hq; bv_omega
    · unfold InRange poolEntry at hx; unfold InRange at hq; bv_omega
    · unfold InRange poolExited at hx; unfold InRange at hq; bv_omega
  · rcases hx with lm | ⟨i, -, hi, ha⟩
    · have lm' : LateMem C.σ C.T C.tbs q := by
        unfold LateMem StartMem at lm ⊢
        rwa [hthr] at lm
      exact (hlo q lm').1 hp
    · have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      have ha' : InRange C.wp (workerBytes * C.T) q := by
        unfold NoWrap workerBytes at anw
        unfold InRange workerBytes at *
        bv_omega
      exact ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers pnw anw ha' hp
  · exact hway.poolRt h hT hp hx

/-- **The dispatch lock and the result mutex free, `Pool::entry` closed, after the release** (x86-64): from the view `md` whose lock's and
mutex's poison bytes and payload are `0` (`hpz`, `hrf`), the dispatch's `DrainEnd` to `dout` with `Waited` there, the release. -/
theorem job_relFree (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : JobLoop tb K rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m K (tblCtx C tb σT d0) σ hc cp (chunksOf (tblCtx C tb σT d0).E) (chunksOf (tblCtx C tb σT d0).E) dJ)
    {st : MachineData} (J : JobSt S C m tb hv dp cp σ st) {md : MachineData}
    (hway : PoolWayNew rt C m σ l md.dmem) (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p)
    (hpz : WordAt md.dmem (C.p + BitVec.ofNat 64 540) 1 0) (hrf : ResultFree C md.dmem) (hjob : job.tasks = (tLayout tb C hv dp cp).n) {dout : DataMem} {σ2 : RtState}
    {l2 : Nat → BitVec 64 × Nat}
    (hD : DrainEnd Sd C.T job 0 (appendEff tb.kind cp (tLayout tb C hv dp cp).bytes (tLayout tb C hv dp cp).pos
      (tLayout tb C hv dp cp).len (tLayout tb C hv dp cp).n) (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l md
      { md with dmem := dout } σ2 l2)
    (hWt : ∃ j, Waited C.p j dout) {s : MachineData} (hR : XRelL pr C.p C.F dout s) :
    LockFree C s.dmem ∧ EntryClosed C s.dmem ∧ ResultFree C s.dmem := by
  have pnw : NoWrap C.p ProverAsm.Runtime.poolBytes := (h.pool hT).pool.2.2.2.1
  -- The release's poison bytes and the view's.
  have pois : ∀ {o' : Nat}, (o' = 540 ∨ o' = 548) →
      s.dmem.get? (C.p + BitVec.ofNat 64 o') = md.dmem.get? (C.p + BitVec.ofNat 64 o') := fun {o'} ho ↦ by
    refine (hR.same _ fun hw ↦ ?_).trans (job_poolOut h hT hE hA J hway hrsp hrdi hjob hD ?_)
    · unfold NoWrap ProverAsm.Runtime.poolBytes at pnw
      rcases hw with hw | hw | hw <;> (unfold InRange at hw; bv_omega)
    · unfold NoWrap ProverAsm.Runtime.poolBytes at pnw
      unfold InRange
      bv_omega
  have lf : LockFree C s.dmem := ⟨hR.lock, hpz.of_agree fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero]
    exact pois (.inl rfl)⟩
  have rf : ResultFree C s.dmem := by
    refine ⟨wordAt_of_digits (by decide) fun i hi ↦ ?_, hR.payload⟩
    rw [Nat.zero_div]
    by_cases h4 : i < 4
    · have := hR.mutex.byte h4
      rwa [Nat.zero_div] at this
    · obtain rfl : i = 4 := by omega
      have e := hrf.mutex.byte (i := 4) (by omega)
      rw [Nat.zero_div, add_ofNat_add_ofNat] at e
      rw [add_ofNat_add_ofNat, pois (.inr rfl)]
      exact e
  have cl : EntryClosed C s.dmem := hR.closed hWt.choose_spec
  exact ⟨lf, cl, rf⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PoolWayNew.poolRt
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.job_poolKeep
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.job_wayOut
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.job_poolOut
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.job_relFree
