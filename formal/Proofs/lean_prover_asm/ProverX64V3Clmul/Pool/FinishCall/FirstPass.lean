module

public import ProverX64V3Clmul.Pool.FinishCall.FixSite

/-!
# The first pass of `finish` in the pinned `segments::run` (x86-64)

`FinG.first_pass`: from `L567` (directive `3625`) the pinned code reaches a stop entry, or `L608` (`3847`) with `FixOut`: the state after the fixups
that `append_call_of_passes` takes. Two paths:
- two tasks and two threads or more: the pool's dispatch (`fix_pool`, under `DrainSpecMachine`), then the release of the locks (`pass_pool`);
- else the trampoline in place on the range `0 … nT` (`pass_inline`); without a segment the code calls nothing.

`FinPre` and `FixPre` are INPUT facts about `L567`'s memory, not a proved real entry.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Trace (apart_of_not_inRange)
open ProverX64V3Clmul.Pool.FinishCall.Fix (fixVt LockOut HeadOut SitePlace)

namespace FinG

@[expose] public section

variable [Kraken.Labels] (F : FinG)

/-- **What the first pass leaves in the state `m` at `L608`**: RSP, the direction flag clear, the frame's word at `64` (`IN_TASK`'s address), and
`FixOut` for some state of the runtime and lines of the workers' scratches. -/
def PassEnd (rt : Runtime) (m : MachineData) : Prop :=
  reg m .rsp = F.R ∧ m.df = false ∧ WordAt m.dmem (F.R + BitVec.ofNat 64 64) 8 F.it.toNat ∧ ∃ σ1 l1, F.FixOut rt σ1 l1 m.dmem

/-- The fixups run in order. -/
abbrev fixRun (d : DataMem) : DataMem := tasksRun (fixupsTask F.fx (Fix.chunkW F.L F.T) F.L) F.nT d

end

public section

variable [Kraken.Labels] {F : FinG} {rt : Runtime} {sb : BitVec 64 → Prop} {d d' : DataMem}

/-! ## The bytes -/

/-- The fixups write only their counts. -/
theorem fixRun_off (d : DataMem) {q : BitVec 64} (hq : ¬ F.FixWrites q) : (F.fixRun d).get? q = d.get? q := by
  rw [fixRun, ← regionsEff_whole _ F.nT 0]
  exact Fixups.tasks_same F.fx (F.fixF fun _ ↦ False) _ d q hq

/-- A byte of the pool or of its threads is none of the runtime's memory, of the stack's or of `IN_TASK`'s. -/
theorem FinPre.poolBytes_clean (h : F.FinPre rt) (hT : 2 ≤ F.T) {q : BitVec 64} (hq : PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q) :
    ¬ RtMem F.σ F.T F.lines F.d q ∧ ¬ stk F.R F.S q := by
  have E := h.pool.entry .xor
  obtain ⟨h1, h2, -, h4⟩ := E.shared.2.2.2.1 q hq
  have hc := h.clean (E.poolBytes_mapped hT hq) h1 h2 (fun ⟨r, hr, hin⟩ ↦ h4 ⟨r, List.mem_append_left _ hr, hin⟩)
    fun ⟨r, hr, hin⟩ ↦ h4 ⟨r, List.mem_append_right _ hr, hin⟩
  exact ⟨hc.1.1, hc.2.2.1⟩

/-- What the pool's threads may write at any time. -/
theorem lateFree_pool (h : F.FinPre rt) (hT : 2 ≤ F.T) {q : BitVec 64} (hq : LateFree F.σ F.wp F.T F.tbs q) :
    PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q ∧ (PoolMem F.p F.wp F.T F.d q ∨ LateMem F.σ F.T F.tbs q) := by
  rcases hq with (hq | ⟨i, h0, hi, hq⟩) | ⟨i, h0, hi, hq⟩
  · exact ⟨.inr (.inr ⟨hT, hq⟩), .inr (.inl hq)⟩
  · exact ⟨.inr (.inl ⟨i, hi, .inr hq⟩), .inr (.inr ⟨i, h0, hi, hq⟩)⟩
  · have hm : PoolMem F.p F.wp F.T F.d q := ⟨hT, .inr (.inl (inRange_sub hq (by
      have := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      rw [Nat.mul_succ] at this
      exact this) (by have := h.T59; unfold workerBytes; omega)))⟩
    exact ⟨.inl (.inl hm), .inl hm⟩

omit [Kraken.Labels] in
/-- An offset of the `Pool` in one of its words. -/
theorem pool_in (hnw : NoWrap F.p poolBytes) {o n i : Nat} (hi : i < poolBytes) (hon : o + n ≤ poolBytes) (hn : 0 < n) :
    InRange (F.p + BitVec.ofNat 64 o) n (F.p + BitVec.ofNat 64 i) ↔ o ≤ i ∧ i < o + n := by
  unfold NoWrap poolBytes at *
  have e1 : (F.p + BitVec.ofNat 64 i).toNat = F.p.toNat + i := toNat_add_ofNat _ _ (by omega)
  have e2 : (F.p + BitVec.ofNat 64 o).toNat = F.p.toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e1, e2]
  omega

/-- The runtime's memory and the scratches are off what the pass writes in all. -/
theorem FixPre.off (hx : F.FixPre sb) (h : F.FinPre rt) {q : BitVec 64} (hq : F.NearW q ∨ F.FixWrites q) :
    (F.d.get? q).isSome ∧ OffRt F.σ F.T F.tbs F.off F.lines q :=
  hq.elim h.near_off fun hq ↦ ⟨(hx.still q (.inr hq)).m, (hx.still q (.inr hq)).off⟩

/-! ## In place -/

/-- **The pass's end where the fixups ran in place**: `d` before them, `d'` after, which is `d` with the tasks run but for the stack below the frame. -/
theorem fixOut_local (h : F.FinPre rt) (hx : F.FixPre sb) (N : F.Near d) (hW : FWords (64 :: finOs) F.R F.d d)
    (hpool : 2 ≤ F.T → ∀ q, InRange F.p poolBytes q → d.get? q = F.d.get? q) (hk : Kept d d')
    (hs : ∀ q, ¬ (stk F.R F.S q ∧ q.toNat < F.R.toNat) → d'.get? q = (F.fixRun d).get? q) :
    WordAt d' (F.R + BitVec.ofNat 64 64) 8 F.it.toNat ∧ F.FixOut rt F.σ F.lines d' := by
  have hkd : Kept F.d d' := fun q hq ↦ hk q (N.kept q hq)
  have hsame : SameOutside F.d d' fun q ↦ F.NearW q ∨ F.FixWrites q := fun q hq ↦
    ((hs q fun hs' ↦ hq (.inl (.inl hs'.1))).trans (fixRun_off d fun hw ↦ hq (.inr hw))).trans (N.same q fun hn ↦ hq (.inl hn))
  have hfr : FWords (64 :: finOs) F.R F.d d' := hW.trans fun o ho i hi ↦ by
    obtain ⟨e, hst⟩ := h.frame_byte (o := o + i) (by simp only [finOs, List.mem_cons, List.not_mem_nil, or_false] at ho; omega)
    exact (hs _ fun hs' ↦ by omega).trans (fixRun_off d fun hw ↦ (hx.still _ (.inr hw)).stk hst)
  have hP : 2 ≤ F.T → ∀ q, PoolMem F.p F.wp F.T F.d q → d'.get? q = F.d.get? q := fun hT q hq ↦ by
    have hc := h.pool_clean hT hq
    refine ((hs q fun hs' ↦ hc.2.2.1 hs'.1).trans (fixRun_off d fun hw ↦ ((hx.still q (.inr hw)).pool hT).1 hq)).trans ?_
    by_cases hp : InRange F.p poolBytes q
    · exact hpool hT q hp
    · exact N.same q fun hn ↦ hn.elim hc.2.2.1 fun hn ↦ hn.elim hc.2.2.2 fun hn ↦ hp hn.2
  refine ⟨hfr.word (.head _) hx.wIt, ?_, ?_, ?_, fun o ho ↦ hfr o (.tail _ ho), ?_⟩
  · exact ⟨fun q _ hm ↦ hkd q hm, fun q hq ↦ .inl hq, fun i hi q hq ↦ .inr (.inr ⟨i, hi, hq⟩), fun b hb hn ↦ absurd hb hn, fun b hb _ ↦ hb, ⟨rfl, rfl⟩,
      fun hT ↦ ⟨.write hkd (PoolAt.array (h.poolPre hT).pool).2 fun q hq ↦ hP hT q (hq.elim (fun hq ↦ ⟨hT, .inl (BarFix.sub hq (by decide) (by decide))⟩)
        fun hq ↦ ⟨hT, .inr (.inl hq)⟩), (PoolIdle.of_pre (h.poolPre hT)).of_agree fun i hi ↦ hP hT _ ⟨hT, .inl (inRange_add (by decide) hi)⟩⟩⟩
  · exact RtAt.of_same h.rtAt hkd hsame (fun _ hq ↦ (hx.off h hq).2.1) fun l hl i hi hq ↦ (hx.off h hq).2.2.1 l hl i hi (BarFix.self _)
  · intro i hi
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.tls i hi
    exact ⟨scratchAt_keep h1 (fun q hq ↦ hsame q fun hn ↦ (hx.off h hn).2.2.2 i hi (.inl hq)) fun q hq ↦ hkd q (live_mapped h.live (h2 (linePos hq)) hq),
      h2, h3, h4, h5, fun q hq ↦ ⟨hkd q (h6 q hq).1, (h6 q hq).2⟩, h7⟩
  · exact N.bytes hx h.cell_fix (Fix.chunkW_pos F.L F.T) fun q hq ↦ hs q fun hs' ↦ hq (.inl hs'.1)

/-! ## After the dispatch -/

section
variable {m m' : MachineData} {σ' : RtState} {l' : Nat → BitVec 64 × Nat}

/-- **A byte after the claims.** -/
theorem Pub.byte (P : F.Pub sb m.dmem) (hrdi : reg m .rdi = F.p)
    (hE : DrainEnd F.Sd F.T (F.fixJob sb) 0 (regionsEff (fixupsTask F.fx (F.fixF sb).w (F.fixF sb).L) (Fixups.nTasks (F.fixF sb)))
      (LateFree F.σ F.wp F.T F.tbs) rt F.σ F.tbs F.off F.lines m m' σ' l') {q : BitVec 64} (h1 : ¬ scratchRet m (F.Sd + drainFrame) q)
    (h2 : ¬ (InRange (F.p + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts F.p q)) (h3 : ¬ LateFree F.σ F.wp F.T F.tbs q)
    (h4 : ¬ RtMem F.σ F.T F.lines F.d q) : m'.dmem.get? q = (F.fixRun m.dmem).get? q := by
  obtain ⟨cs, ht, hs⟩ := hE.run
  have hr : runClaims (regionsEff (fixupsTask F.fx (F.fixF sb).w (F.fixF sb).L) (Fixups.nTasks (F.fixF sb))) cs m.dmem = F.fixRun m.dmem :=
    runClaims_regions (n := F.nT) ht m.dmem
  rw [← hr]
  refine hs q fun hq ↦ ?_
  rw [hrdi] at hq
  rcases hq with hq | hq | hq | hq
  · exact h1 (BarFix.toRet hq)
  · exact h2 hq
  · exact h3 hq
  · exact h4 (P.near.rtMem hq.1)

end

end

public section

variable [Host] {k kt : Nat} {F : FinG} {rt : Runtime} {sb : BitVec 64 → Prop}

/-- **From the end of the wait to `L608`.** -/
theorem pass_pool (hp : NativeRustcX64.Placed code k) (h : F.FinPre rt) (hx : F.FixPre sb) (hT : 2 ≤ F.T) {st : MachineState} {m : MachineData}
    {σ' : RtState} {l' : Nat → BitVec 64 × Nat} (hpc : st.pc = Host.addrOf (k + 3793)) (hrsp : reg st.data .rsp = F.R) (hrbp : reg st.data .rbp = F.p)
    (hr13 : reg st.data .r13 = 0#64) (hdf : st.data.df = false) (P : F.Pub sb m.dmem) (hrspm : rspOf m = F.R - 8#64) (hrdi : reg m .rdi = F.p)
    (hwait : ∃ j, Waited F.p j st.data.dmem) (hwoken : Woken F.T F.wp F.σ.thr m.dmem st.data.dmem)
    (hE : DrainEnd F.Sd F.T (F.fixJob sb) 0 (regionsEff (fixupsTask F.fx (F.fixF sb).w (F.fixF sb).L) (Fixups.nTasks (F.fixF sb)))
      (LateFree F.σ F.wp F.T F.tbs) rt F.σ F.tbs F.off F.lines m { m with dmem := st.data.dmem } σ' l') :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 3847) ∧ F.PassEnd rt st'.data) st := by
  have hpp := h.poolPre hT
  have hnw := h.pool_nw hT
  have hanw := (PoolAt.array hpp.pool).2
  have hF := h.stack.frame
  have E := h.pool.entry .xor
  have hSP := h.sitePlace hT
  have hidle0 := PoolIdle.of_pre hpp
  obtain ⟨hrt2, htls2, hnl2, hlv2, hown2, hnew2, hthr2⟩ := id hE.step
  have hcnt : ∀ {q}, InRange (F.p + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts F.p q → InRange F.p poolBytes q := fun hq ↦ by
    rcases hq with hq | hq | hq
    · exact BarFix.sub hq (by decide) (by decide)
    · exact BarFix.sub hq (by decide) (by decide)
    · exact BarFix.sub hq (by decide) (by decide)
  have hlateP : ∀ {q}, LateMem F.σ F.T F.tbs q → ¬ InRange F.p poolBytes q := fun hq ↦ (E.ready.2.2.1 hT _ hq).1
  -- Memory at the end of the wait: a byte that no thread and no claim writes.
  have hbyte : ∀ {q}, ¬ scratchRet m (F.Sd + drainFrame) q → ¬ (InRange (F.p + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts F.p q) →
      ¬ LateFree F.σ F.wp F.T F.tbs q → ¬ RtMem F.σ F.T F.lines F.d q → ¬ F.FixWrites q → st.data.dmem.get? q = m.dmem.get? q :=
    fun h1 h2 h3 h4 h5 ↦ (P.byte hrdi hE h1 h2 h3 h4).trans (fixRun_off _ h5)
  have hstill : ∀ {q}, F.Still q → ¬ F.FixWrites q → st.data.dmem.get? q = F.d.get? q := fun {q} hq hw ↦
    (hbyte (fun hs ↦ hq.stk (h.drain_stk hrspm hs)) (fun hc ↦ (hq.pool hT).1 ⟨hT, .inl (hcnt hc)⟩)
      (fun hl ↦ (lateFree_pool h hT hl).2.elim (hq.pool hT).1 (hq.pool hT).2) hq.notRt hw).trans (P.near.still hq)
  have hfr : ∀ o < 2448, st.data.dmem.get? (F.R + BitVec.ofNat 64 o) = m.dmem.get? (F.R + BitVec.ofNat 64 o) := fun o ho ↦ by
    obtain ⟨e, hst⟩ := h.frame_byte ho
    exact hbyte (fun hs ↦ by have := h.drain_below hrspm hs; omega) (fun hc ↦ (hSP.pool _ (hcnt hc)).1 hst)
      (fun hl ↦ (h.poolBytes_clean hT (lateFree_pool h hT hl).1).2 hst) (offRt_not_rtMem (h.stk_off hst).2 (h.stk_off hst).1)
      fun hw ↦ (hx.still _ (.inr hw)).stk hst
  have hpb : ∀ i < poolBytes, ¬ (128 ≤ i ∧ i < 136 ∨ 256 ≤ i ∧ i < 264 ∨ 384 ≤ i ∧ i < 392) →
      st.data.dmem.get? (F.p + BitVec.ofNat 64 i) = m.dmem.get? (F.p + BitVec.ofNat 64 i) := fun i hi hn ↦ by
    have hin : InRange F.p poolBytes (F.p + BitVec.ofNat 64 i) := inRange_add (by decide) hi
    have hm : PoolMem F.p F.wp F.T F.d (F.p + BitVec.ofNat 64 i) := ⟨hT, .inl hin⟩
    refine hbyte (fun hs ↦ (hSP.pool _ hin).1 (h.drain_stk hrspm hs)) (fun hc ↦ hn ?_) (fun hl ↦ ?_) (h.pool_clean hT hm).1.1
      fun hw ↦ ((hx.still _ (.inr hw)).pool hT).1 hm
    · rcases hc with hc | hc | hc
      · have := (pool_in hnw hi (by decide) (by decide)).1 hc
        unfold poolCounter at this
        omega
      · have := (pool_in hnw hi (by decide) (by decide)).1 hc
        unfold poolEntry at this
        omega
      · have := (pool_in hnw hi (by decide) (by decide)).1 hc
        unfold poolExited at this
        omega
    · rcases hl with hl | ⟨w, h0, hw, hl⟩
      · exact hlateP hl hin
      · refine h.arr_not_pool hT (inRange_sub hl ?_ (by have := h.T59; unfold workerBytes; omega)) hin
        have := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hw)
        rw [Nat.mul_succ] at this
        exact this
  have hkm : ∀ {q}, ¬ RtMem F.σ F.T F.lines F.d q → (F.d.get? q).isSome → (st.data.dmem.get? q).isSome := fun {q} hn hq ↦
    hE.saved.2 q (fun hr ↦ hn (P.near.rtMem hr)) (P.near.kept q hq)
  -- The `Pool`'s words at `L567`, at the end of the wait.
  have hw0 : ∀ {o n v : Nat}, 540 ≤ o ∧ o + n ≤ poolBytes → WordAt F.d (F.p + BitVec.ofNat 64 o) n v →
      WordAt st.data.dmem (F.p + BitVec.ofNat 64 o) n v := fun ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact (hpb _ (by omega) (by omega)).trans (P.pool _ (by omega) (by unfold PubOff; omega))
  have hstk : ∀ {q}, stk F.R F.S q → (st.data.dmem.get? q).isSome := fun hq ↦
    hkm (offRt_not_rtMem (h.stk_off hq).2 (h.stk_off hq).1) (h.stk_off hq).1
  have hnp := PoolAt.noPanic hpp.pool
  refine (Fix.unlock hp hSP (P.lock.of_agree fun i hi ↦ ?_) (hw0 (by decide) hidle0.panicLock) (hw0 (by decide) hidle0.payload) (fun i hi ↦ ?_) hnw
    (hnp.of_agree fun i hi ↦ ?_) (P.lockAddr.of_agree fun i hi ↦ ?_) (fun i hi ↦ hstk (hF.frame_stk hi)) hpc hrsp hrbp hr13).mono fun st4 h4 ↦ ?_
  · rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact hpb _ (by unfold poolDispatchLock poolBytes; omega) (by unfold poolDispatchLock; omega)
  · have hm : PoolMem F.p F.wp F.T F.d (F.p + BitVec.ofNat 64 i) := ⟨hT, .inl (inRange_add (by decide) hi)⟩
    exact hkm (h.pool_clean hT hm).1.1 ((PoolAt.bytes hpp.pool).1 i hi)
  · have hs := h.stat (q := addrOf globalPanicCountLabel + BitVec.ofNat 64 i) (.inl (.inr (.inr (inRange_add (by decide) hi))))
    exact hstill hs.1.toStill fun hw ↦ hs.2 (.inl hw)
  · rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact hfr _ (by omega)
  obtain ⟨hpc4, hrsp4, hdf4, hk4, hs4, hpool4, hl4, hpl4, hpay4⟩ := h4
  have hfr4 : FWords (64 :: finOs) F.R F.d st4.data.dmem := P.words.trans fun o ho i hi ↦ by
    have ho' : o + i < 2448 := by simp only [finOs, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
    exact (hs4 _ fun hin ↦ (hSP.pool _ hin).1 (h.frame_byte ho').2).trans (hfr _ ho')
  have hrtm : ∀ {q}, RtMem F.σ F.T F.lines m.dmem q → RtMem F.σ F.T F.lines F.d q := fun hq ↦ P.near.rtMem hq
  have hp4 : ∀ {o n v : Nat}, 540 ≤ o ∧ o + n ≤ poolBytes ∧ (o + n ≤ 544 ∨ 548 ≤ o ∧ o + n ≤ 552 ∨ 560 ≤ o) → WordAt F.d (F.p + BitVec.ofNat 64 o) n v →
      WordAt st4.data.dmem (F.p + BitVec.ofNat 64 o) n v := fun ho hw ↦ (hw0 (by omega) hw).of_agree fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact hpool4 _ (by omega) (by omega)
  have hpd : ∀ {o : Nat}, WordAt st4.data.dmem (F.p + BitVec.ofNat 64 o) 4 0 → WordAt F.d (F.p + BitVec.ofNat 64 o) 5 0 →
      540 ≤ o + 4 ∧ (o + 5 ≤ 544 ∨ 548 ≤ o + 4 ∧ o + 5 ≤ 552) → WordAt st4.data.dmem (F.p + BitVec.ofNat 64 o) 5 0 := fun {o} h1 h2 ho ↦ by
    refine WordAt.zero_append (n := 4) (m := 1) h1 ?_
    have h3 := WordAt.zero_sub (o := 4) (m := 1) h2 (by decide)
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat] at h3 ⊢
    exact hp4 (by unfold poolBytes; omega) h3
  -- The workers' array: threads may have started.
  have hentry0 : ∀ q, InRange F.wp workerBytes q → st.data.dmem.get? q = m.dmem.get? q := fun q hq ↦ by
    have ha : InRange F.wp (workerBytes * F.T) q := Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ (by omega))
    have hm : PoolMem F.p F.wp F.T F.d q := ⟨hT, .inr (.inl ha)⟩
    refine hbyte (fun hs ↦ (h.pool_clean hT hm).2.2.1 (h.drain_stk hrspm hs)) (fun hc ↦ h.arr_not_pool hT ha (hcnt hc)) (fun hl ↦ ?_)
      (h.pool_clean hT hm).1.1 fun hw ↦ ((hx.still _ (.inr hw)).pool hT).1 hm
    rcases hl with hl | ⟨i, h0, hi, hl⟩
    · exact (E.ready.2.2.1 hT q hl).2.1 ha
    · have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      unfold NoWrap workerBytes at hanw
      unfold InRange workerBytes at hq hl
      unfold workerBytes at h1
      bv_omega
  have hwords : ∀ i < 8, st.data.dmem.get? (F.p + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i) =
      m.dmem.get? (F.p + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact hpb _ (by unfold poolWorkers poolBytes; omega) (by unfold poolWorkers; omega)
  have hsince : CallSince F.T F.p F.wp [] F.σ F.lines F.d σ' l' st4.data.dmem := by
    refine ((P.since h hT).trans (CallSince.dispatch hE.step hE.saved.2 (wordOf_congr hwords) fun i hi ho ↦ hwoken.started hentry0 hi ho)).trans
      (.write hk4 hanw fun q hq ↦ ?_)
    rcases hq with hq | hq
    · have e : q = F.p + BitVec.ofNat 64 (poolWorkers + (q - (F.p + BitVec.ofNat 64 poolWorkers)).toNat) := by
        rw [← ProverAsm.Runtime.add_ofNat_add_ofNat, BarFix.at_off]
      have hlt : (q - (F.p + BitVec.ofNat 64 poolWorkers)).toNat < 8 := hq
      rw [e]
      generalize (q - (F.p + BitVec.ofNat 64 poolWorkers)).toNat = j at hlt ⊢
      exact hpool4 _ (by unfold poolWorkers poolBytes; omega) (by unfold poolWorkers; omega)
    · exact hs4 q (h.arr_not_pool hT hq)
  have hidle : PoolIdle F.p F.wp F.T st4.data.dmem := by
    obtain ⟨j, hj, -⟩ := hwait
    refine ⟨hpd hl4 hidle0.lock (by decide), hpd hpl4 hidle0.panicLock (by decide), hpay4, ⟨_, Nat.le_add_right _ j, hj.of_agree fun i hi ↦ ?_⟩,
      hp4 (by decide) hidle0.workers, hp4 (by decide) hidle0.len⟩
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact hpool4 _ (by unfold poolEntry poolBytes; omega) (by unfold poolEntry; omega)
  have hpoff : ∀ q, InRange F.p poolBytes q → ¬ σ'.own q ∧ OffRt F.σ F.T F.tbs F.off F.lines q := fun q hq ↦
    ⟨fun ho ↦ (h.pool_clean hT ⟨hT, .inl hq⟩).1.1 (hrtm (hown2 q ho)), (h.near_off (.inr (.inr ⟨hT, hq⟩))).2⟩
  refine ⟨hpc4, hrsp4, hdf4.trans hdf, hfr4.word (.head _) hx.wIt, σ', l', ⟨fun q hn hm ↦ hk4 q (hkm hn hm), fun q hq ↦ hrtm (hown2 q hq),
    fun i hi q hq ↦ hrtm (hnl2 i hi q hq), fun b hb hn q hq ↦ hrtm (hnew2 b hb hn q hq), hlv2, hthr2, fun _ ↦ ⟨hsince, hidle⟩⟩, ?_, ?_,
    fun o ho ↦ hfr4 o (.tail _ ho), ?_⟩
  · exact RtAt.of_same hrt2 hk4 hs4 (fun q hq ↦ (hpoff q hq).1) fun l hl i hi hq ↦ (hpoff _ hq).2.2.1 l hl i hi (BarFix.self _)
  · intro i hi
    obtain ⟨h1, h2, h3, h5, h6, h7, h8⟩ := htls2 i hi
    exact ⟨scratchAt_keep h1 (fun q hq ↦ hs4 q fun hin ↦ (hpoff q hin).2.2.2 i hi (.inl hq))
      fun q hq ↦ hk4 q (live_mapped hrt2.2.1 (h2 (linePos hq)) hq), h2, h3, h5, h6, fun q hq ↦ ⟨hk4 q (h7 q hq).1, (h7 q hq).2⟩, h8⟩
  · refine P.near.bytes hx h.cell_fix (Fix.chunkW_pos F.L F.T) fun q hq ↦ ?_
    have hnp : ¬ InRange F.p poolBytes q := fun hin ↦ hq (.inr (.inr (.inl ⟨hT, .inl ⟨hT, .inl hin⟩⟩)))
    refine (hs4 q hnp).trans (P.byte hrdi hE (fun hs ↦ hq (.inl (h.drain_stk hrspm hs))) (fun hc ↦ hnp (hcnt hc))
      (fun hl ↦ hq (.inr (.inr (.inl ⟨hT, (lateFree_pool h hT hl).2⟩)))) fun hr ↦ hq (.inr (.inr (.inr ?_))))
    rcases hr with hr | hr | ⟨i, hi, hr⟩
    · exact .inr (.inl hr)
    · exact .inr (.inr hr)
    · exact .inl ⟨i, hi, .inr hr⟩

/-- **The fixups in place**, from the test at `3839` to `L608`. -/
theorem pass_inline (hp : NativeRustcX64.Placed code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt) (h208 : 208 ≤ F.Sd)
    (h : F.FinPre rt) (hx : F.FixPre sb) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3839)) (hrsp : reg st.data .rsp = F.R)
    (hdf : st.data.df = false) (hrbx : reg st.data .rbx = BitVec.ofNat 64 F.nT)
    (hr14 : reg st.data .r14 = BitVec.ofNat 64 (F.L + Fix.chunkW F.L F.T - 1)) (hr15 : reg st.data .r15 = BitVec.ofNat 64 (Fix.chunkW F.L F.T))
    (N : F.Near st.data.dmem) (henv : FinishFixupsEnvAt (F.fixF sb) st.data.dmem) (hW : FWords (64 :: finOs) F.R F.d st.data.dmem)
    (hpool : 2 ≤ F.T → ∀ q, InRange F.p poolBytes q → st.data.dmem.get? q = F.d.get? q) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + 3847) ∧ F.PassEnd rt st'.data)) st := by
  have hF := h.stack.frame
  have hlo := hF.lo
  have hhi := hF.hi
  have h1 := h.stack.sd
  have h2 := h.stack.sap
  have hL := h.stack.L55
  have hwp := Fix.chunkW_pos F.L F.T
  have hwl := Fix.chunkW_le F.L F.T
  refine (Fix.inline_call hp hF (n := F.nT) (M := F.L + Fix.chunkW F.L F.T - 1) (w := Fix.chunkW F.L F.T) (by omega) (by omega)
    (fun i hi ↦ N.kept _ (h.stk_off (hF.frame_stk hi)).1) hpc hrsp hrbx hr14 hr15).bind fun st1 hs1 ↦ ?_
  rcases hs1 with ⟨hlt, hpc1, hrsp1, hdf1, hm1⟩ | ⟨hle, hpc1, hrsp1, hret, hrdi, hrsi, hrdx, hdf1, hk1, hs1⟩
  · -- No segment.
    have hn : F.nT = 0 := Nat.div_eq_of_lt hlt
    obtain ⟨hw, ho⟩ := fixOut_local (d' := st1.data.dmem) h hx N hW hpool (by rw [hm1]; exact fun _ hq ↦ hq) fun q _ ↦ by
      rw [hm1, fixRun, hn]
      rfl
    exact .done _ (.inr ⟨hpc1, hrsp1, hdf1.trans hdf, hw, _, _, ho⟩)
  · have hn : 0 < F.nT := Nat.div_pos hle hwp
    have hnL : F.nT ≤ F.L := Fixups.nTasks_le (F.fixF sb)
    have hbelow : ∀ {q}, scratchRet st1.data 208 q → stk F.R F.S q ∧ q.toNat < F.R.toNat := fun {q} hq ↦ by
      have hq : wakeSt F.R 208 q := by
        unfold scratchRet at hq
        rwa [hrsp1] at hq
      refine ⟨wakeSt_stk hF (Sw := 208) (by omega) hq, ?_⟩
      have e := hF.wakeSt_toNat (Sw := 208) (by omega)
      unfold wakeSt at hq
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e] at hq
      omega
    have hret8 : ∀ {q}, InRange (F.R - 8#64) 8 q → stk F.R F.S q ∧ q.toNat < F.R.toNat := fun {q} hq ↦ by
      refine ⟨hF.stk_of_frame (by unfold InRange at hq ⊢; omega), ?_⟩
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF.fb]; omega), hF.fb] at hq
      omega
    have N1 : F.Near st1.data.dmem := N.trans hk1 fun q hq ↦ hs1 q fun hin ↦ hq (.inl (hret8 hin).1)
    have henv1 : FinishFixupsEnvAt (F.fixF sb) st1.data.dmem := env_keep henv fun q hq ↦ hs1 q fun hin ↦ by
      have := h.env_above hq
      have := (hret8 hin).2
      omega
    have hst : StackOk st1.data 208 := by
      refine ⟨by rw [hrsp1, hF.fb]; omega, by rw [hrsp1, hF.fb]; omega, fun i hi ↦ N1.kept _ (h.stk_off (hbelow ?_).1).1⟩
      exact inRange_add (by decide) hi
    have hrun := (Fixups.trampoline_run (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) hpT (S := 208) (by decide) (F := F.fixF sb) (fx := F.fx)
      (c := ⟨0, F.nT, 0⟩) hn (Nat.le_refl _) (m := st1.data) hrdi (by rw [hrsi]; rfl) (by rw [hrdx]; exact Nat.mod_eq_of_lt (by omega)) hst
      (fun q hq hj ↦ by
        obtain ⟨hs, hb⟩ := hbelow hq
        rcases fixF_J hj with hj | hj
        · have := h.env_above hj
          omega
        · exact (hx.still q hj).stk hs) (N1.inv h hx henv1)
      ⟨fun _ _ ↦ ⟨trivial, trivial⟩, fun _ _ ↦ trivial, fun _ _ _ _ _ _ _ _ ↦ ⟨trivial, trivial⟩⟩).step1
    have est : st1 = ⟨st1.data, Kraken.label! finishFixupsTrampoline⟩ := by rw [← hpc1]
    rw [est]
    refine hrun.mono fun st2 h2 ↦ ?_
    rcases h2 with h2 | ⟨hpc2, hrsp2, hso, hsv, hdf2⟩
    · exact .inl h2
    refine .inr ⟨hpc2.trans hret, ?_, hdf2.trans (hdf1.trans hdf), ?_⟩
    · show rspOf st2.data = _
      rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
    · obtain ⟨hw, ho⟩ := fixOut_local (d' := st2.data.dmem) h hx N1
        (hW.trans fun o ho i hi ↦ hs1 _ fun hin ↦ by
          have := (h.frame_byte (o := o + i) (by simp only [finOs, List.mem_cons, List.not_mem_nil, or_false] at ho; omega)).1
          have := (hret8 hin).2
          omega)
        (fun hT q hq ↦ (hs1 q fun hin ↦ ((h.sitePlace hT).pool q hq).1 (hret8 hin).1).trans (hpool hT q hq)) hsv.2 fun q hq ↦ by
          rw [fixRun, ← regionsEff_whole _ F.nT 0]
          exact hso q fun hs ↦ hq (hbelow (BarFix.toRet hs))
      exact ⟨hw, _, _, ho⟩

/-! ## The pass -/

/-- The head's precondition. -/
theorem FixPre.head (hx : F.FixPre sb) (h : F.FinPre rt) : Fix.HeadPre F.R F.it F.base F.L F.T F.d := by
  have hF := h.stack.frame
  have ht : ∀ i < topoBytes, F.Still (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi ↦ h.stat_still (.inl (.inl (inRange_add (by decide) hi)))
  refine ⟨fun i hi ↦ (h.stk_off (hF.frame_stk hi)).1, hF.noWrap, hF.apart (by decide) fun i hi ↦ (ht i hi).stk, hF.apart (by decide) fun i hi ↦ ?_,
    h.pool.pub.topo, h.pool.pub.topoNw, h.T59, h.pool.pub.inTask, by have := F.it.isLt; unfold NoWrap; omega,
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ (ht i hi).it hin, h.stack.wL, h.stack.wBase, hx.wIt, by have := h.stack.L55; omega⟩
  obtain rfl : i = 0 := by omega
  rw [BitVec.add_zero]
  exact h.it_stk

/-- **The first pass of `finish`.** From `L567` (directive `3625`) in the pinned `segments::run`, with `FinPre` and the fixups' job at its site
(`FixPre`), RSP the frame's address and the direction flag clear, the code reaches a stop entry (`AtStop`; nothing is said of why), or `L608` (`3847`)
with `FixOut` for some state of the runtime and lines of the workers' scratches (`PassEnd`).

Premises:
- `hp`, `hpT`: the linked image holds the pinned `segments::run` and trampoline; assumed of the host;
- `hd`: the pool's one contract on the machine, at this thread's `WORKER_ID` and the stack `F.Sd`;
- `h208`, `hbud`: that stack holds the trampoline's 208 bytes, and a call of the runtime;
- `h`, `hx`: INPUT facts about `L567`'s memory; their docstrings name the suppliers, or say that there is none on this base. -/
theorem first_pass (hp : NativeRustcX64.Placed code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hd : DrainSpecMachine rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd) (hbud : rt.budget ≤ F.Sd) (h : F.FinPre rt) (hx : F.FixPre sb)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625)) (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + 3847) ∧ F.PassEnd rt st'.data)) st := by
  have hF := h.stack.frame
  have hhi := hF.hi
  have ht : ∀ i < topoBytes, F.Still (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi ↦ h.stat_still (.inl (.inl (inRange_add (by decide) hi)))
  refine (Fix.head_spec hp hpc hrsp (hmem ▸ hx.head h)).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨hpc1, H⟩
  · exact .done _ (.inl h1)
  have hrsp1 : reg st1.data .rsp = F.R := H.rsp
  have hdf1 : st1.data.df = false := H.df.trans hdf
  have hkept1 : Kept F.d st1.data.dmem := hmem ▸ H.kept
  have hout : ∀ q, ¬ InRange (F.R + BitVec.ofNat 64 448) 600 q → ¬ InRange F.it 1 q → st1.data.dmem.get? q = F.d.get? q := fun q a b ↦
    (H.out q a b).trans (by rw [hmem])
  have N1 : F.Near st1.data.dmem := ⟨hkept1, fun q hq ↦
    hout q (fun hin ↦ hq (.inl (hF.win_stk (lo := 448) (n := 600) (by decide) (by decide) hin))) fun hin ↦ hq (.inr (.inl hin))⟩
  have hW1 : FWords (64 :: finOs) F.R F.d st1.data.dmem := fun o ho i hi ↦ by
    have hc : o + i < 2448 ∧ ((o + i < 448 ∨ 1048 ≤ o + i) ∨ (984 ≤ o + i ∧ o + i < 1000)) := by
      simp only [finOs, List.mem_cons, List.not_mem_nil, or_false] at ho
      omega
    obtain ⟨e, hst⟩ := h.frame_byte hc.1
    rcases hc.2 with hc' | hc'
    · refine hout _ (fun hin ↦ ?_) fun hin ↦ h.it_stk (BarFix.one hin ▸ hst)
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF.off_toNat (by decide)]; omega), e, hF.off_toNat (by decide)] at hin
      omega
    · refine (H.rm _ ?_).trans (by rw [hmem])
      show InRange (F.R + BitVec.ofNat 64 984) 16 _
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF.off_toNat (by decide)]; omega), e, hF.off_toNat (by decide)]
      omega
  have hpool1 : 2 ≤ F.T → ∀ q, PoolMem F.p F.wp F.T F.d q → st1.data.dmem.get? q = F.d.get? q := fun hT q hq ↦ by
    have hc := h.pool_clean hT hq
    exact hout q (fun hin ↦ hc.2.2.1 (hF.win_stk (lo := 448) (n := 600) (by decide) (by decide) hin)) hc.2.2.2
  have hfm : Mapped st1.data.dmem (F.R - 8#64) 2456 := H.frame
  have hnL : F.nT ≤ F.L := Fixups.nTasks_le (F.fixF sb)
  have hn64 : F.nT < 2 ^ 64 := by have := h.stack.L55; omega
  refine (Fix.pub_head hp hF hpc1 hrsp1 H.rbx hn64 hfm (N1.topo h) h.pool.pub.topoNw (hF.apart (by decide) fun i hi ↦ (ht i hi).stk)
    h.pool.tlt).bind fun st2 h2 ↦ ?_
  obtain ⟨hpc2, hm2, hrsp2, hdf2, hreg2⟩ := h2
  rcases hpc2 with ⟨hpc2, -, hT⟩ | ⟨hpc2, -⟩
  · -- The pool.
    have hpp1 : PoolPre F.p F.wp F.T F.it F.cell F.σ st2.data.dmem := by
      rw [hm2]
      refine (h.poolPre hT).of_agree hT (fun q hq ↦ hq.elim (hpool1 hT q) fun hq ↦ N1.still (h.stat_still (.inl hq))) fun q hq ho ↦
        (h.pool_clean hT hq).1.1 (.inl ho)
    refine (Fix.pub_lock hp (h.sitePlace hT) (n := F.nT) hn64 hpp1 (by rw [hm2]; exact hfm) hpc2 hrsp2 (hdf2.trans hdf1)
      ((hreg2 .rbx (by simp [Fix.pubKeep])).trans H.rbx)).bind fun st3 ⟨hpc3, L3⟩ ↦ ?_
    have P : F.Pub sb st3.data.dmem := .of_lock h hT hmem H (hm2 ▸ L3) N1
    have hshut : ∃ v, entryClosed ≤ v ∧ WordAt st3.data.dmem (F.p + BitVec.ofNat 64 poolEntry) 8 v := by
      obtain ⟨v, hv, hw⟩ := hpp1.closed
      refine ⟨v, hv, hw.of_agree fun i hi ↦ ?_⟩
      rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
      exact L3.pool _ (by unfold poolEntry poolBytes; omega) (.inr (by unfold poolEntry; omega))
    refine (fix_pool hp hpT hd h208 hbud h hx hT hpc3 L3.rsp L3.df L3.rbp L3.r13 P hshut).bind fun st4 h4 ↦ ?_
    rcases h4 with h4 | ⟨hpc4, hrsp4, hrbp4, hr134, hdf4, m, hPm, hrspm, hrdi, hwait, hwoken, σ', l', hE⟩
    · exact .done _ (.inl h4)
    · exact (pass_pool hp h hx hT hpc4 hrsp4 hrbp4 hr134 hdf4 hPm hrspm hrdi hwait hwoken hE).mono fun _ ↦ .inr
  · -- In place.
    exact pass_inline hp hpT h208 h hx hpc2 hrsp2 (hdf2.trans hdf1) ((hreg2 .rbx (by simp [Fix.pubKeep])).trans H.rbx)
      ((hreg2 .r14 (by simp [Fix.pubKeep])).trans H.r14)
      ((hreg2 .r15 (by simp [Fix.pubKeep])).trans H.r15) (hm2 ▸ N1) (hm2 ▸ H.env _) (hm2 ▸ hW1) fun hT q hq ↦ by
        rw [hm2]
        exact hpool1 hT q ⟨hT, .inl hq⟩

#guard_axioms first_pass

end

end FinG

end ProverX64V3Clmul.Pool.FinishCall
