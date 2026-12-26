module

public import ProverX64V3Clmul.Pool.FinishCall.Call
public import ProverX64V3Clmul.Pool.FinishCall.Out
public import ProverAsm.Runtime.ClaimTls

/-!
# A dispatch of `finish`, from the end of its wait to the end of its join (x86-64)

The pool's contract ends at `out`, the end of the site's wait: every claim is done (`DrainEnd`) and each worker that
joined has left. Other workers may still start (`LateFree`). The join then takes and frees both locks.

- `kept_off`: a byte that no claim, no worker and no part of the runtime writes is as at `drain`'s call.
- `callKeep`: so are the frame, the `Pool` but for its counters, and `GLOBAL_PANIC_COUNT`.
- `DispEnd`: what a dispatch leaves at the join's end; `disp_join`: it holds there, for either dispatch.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverX64V3Clmul.Execute.SegmentsRun (code)

@[expose] public section

section
variable [Kraken.Labels]

/-- **What a dispatch leaves at its join's end**, from the state `m` of `drain`'s call, the machine now at `m'`: at the
wait's end memory was `d1`, the job done and the runtime at `σ'` (`DrainEnd`), the workers' array changed only by late
starts (`Woken`); since then only the `Pool` changed, which is idle again (`PoolIdle`). No byte of the hole
was mapped (`HoleKept`). RSP is `R`, RAX `IN_TASK`'s address. -/
structure DispEnd (rt : Runtime) (Sd T : Nat) (job : Job) (eff : Claim → DataMem → DataMem) (tbs : Nat → BitVec 64)
    (off : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (R it p wp : BitVec 64) (m m' : MachineData)
    (d1 : DataMem) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) : Prop where
  rsp : reg m' .rsp = R
  rax : reg m' .rax = it
  df : m'.df = false
  drain : DrainEnd Sd T job 0 eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := d1 } σ' lines'
  woken : Woken T wp σ.thr m.dmem d1
  kept : Kept d1 m'.dmem
  same : SameOutside d1 m'.dmem (InRange p poolBytes)
  idle : PoolIdle p wp T m'.dmem
  hole : HoleKept m m'

end

end

public section

/-! ## Bytes that a dispatch leaves -/

section
variable [Kraken.Labels] {rt : Runtime} {Sd T : Nat} {job : Job} {eff : Claim → DataMem → DataMem}
  {W Rd : Claim → BitVec 64 → Prop} {Free Wr : BitVec 64 → Prop} {tbs : Nat → BitVec 64} {off c : Nat}
  {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {cell p : BitVec 64} {m m' : MachineData}

/-- **A byte that nobody writes** in a dispatch is as at `drain`'s call. -/
theorem kept_off (h : DrainEnd Sd T job c eff Free rt σ tbs off lines m m' σ' lines')
    (hc : Confined eff W Rd cell) (hW : ∀ c q, W c q → Wr q) (hp : reg m .rdi = p) {q : BitVec 64}
    (hrt : OffRt σ T tbs off lines q) (hm : (m.dmem.get? q).isSome) (h1 : ¬ scratch m (Sd + drainFrame) q)
    (h2 : ¬ InRange (p + BitVec.ofNat 64 poolCounter) 8 q) (h3 : ¬ Counts p q) (h4 : ¬ Free q) (h5 : ¬ Wr q) :
    m'.dmem.get? q = m.dmem.get? q := by
  obtain ⟨cs, -, hs⟩ := h.run
  rw [hs q ?_]
  · exact runClaims_off hc cs _ fun k _ hk ↦ h5 (hW k q hk)
  · rw [hp]
    rintro (h | (h | h) | h | ⟨h, -⟩)
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
    · rcases h with h | h | ⟨i, hi, h⟩
      · exact hrt.1 h
      · rw [Option.isNone_iff_eq_none.mp h] at hm
        cases hm
      · exact hrt.2.2 i hi (.inr h)

end

section
variable [Host] {k : Nat} {rt : Runtime} {vt tr : Label} {S Sw Sd S0 T n lo : Nat} {R it cell p wp : BitVec 64}
  {σ σ0 : RtState} {lines : Nat → BitVec 64 × Nat} {sc : Scratches} {rs : List (BitVec 64 × Nat)} {d d1 : DataMem}
  {m0 m : MachineData} {ret : Int64} {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
  {eff : Claim → DataMem → DataMem} {W Rd : Claim → BitVec 64 → Prop} {Wr : BitVec 64 → Prop}

omit [Host] in
/-- An offset of the `Pool` in the word at `k`. -/
theorem pool_word {i k : Nat} (hnw : NoWrap p poolBytes) (hi : i < poolBytes) (hk : k + 8 ≤ poolBytes)
    (h : InRange (p + BitVec.ofNat 64 k) 8 (p + BitVec.ofNat 64 i)) : k ≤ i ∧ i < k + 8 := by
  unfold NoWrap poolBytes at *
  have e1 : (p + BitVec.ofNat 64 k).toNat = p.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1, e2] at h
  omega

omit [Host] in
/-- The words of the `Pool` that `drain` and the workers write are its own. -/
theorem word_pool {k : Nat} (hk : k + 8 ≤ poolBytes) {q : BitVec 64} (h : InRange (p + BitVec.ofNat 64 k) 8 q) :
    InRange p poolBytes q :=
  BarFix.sub h hk (show poolBytes ≤ 2 ^ 32 by decide)

/-- **What a late worker writes** is, at the call, off the stack, the `Pool` and `GLOBAL_PANIC_COUNT`. -/
theorem DispIn.late_off (hI : DispIn vt tr rt S Sw Sd R it cell p wp T σ lines sc d S0 σ0 rs m0) {q : BitVec 64}
    (hq : LateFree σ wp T sc.tbs q) :
    ¬ stk R S q ∧ ¬ InRange p poolBytes q ∧ ¬ InRange (addrOf globalPanicCountLabel) 8 q := by
  have hT := hI.two
  have hpp := hI.pool
  rcases hq with hq | ⟨i, -, hi, hq⟩
  · have hq0 := lateMem_same hI.since.threads hq
    have F := since_facts hT hI.entry hI.since hI.live
    obtain ⟨h1, h2⟩ := F.late q hq0
    obtain ⟨h3, -, -, h4⟩ := hI.entry.ready.2.2.1 hT q hq0
    exact ⟨fun h ↦ (F.shared q h1 h2).2.1 (hI.stack q h), h3, h4⟩
  · have hanw := (PoolAt.array hpp.pre.pool).2
    have ha : InRange wp (workerBytes * T) q := by
      unfold InRange NoWrap workerBytes at *
      bv_omega
    have hm : PoolMem p wp T d q := ⟨hT, .inr (.inl ha)⟩
    exact ⟨hpp.lowPool q hm, not_inRange_of_apart hpp.pre.workers (PoolAt.bytes hpp.pre.pool).2 hanw ha,
      (hpp.pre.statics q hm).2⟩

/-- **The frame, the `Pool` but for its counters, and `GLOBAL_PANIC_COUNT`** are at the wait's end as at the call. -/
theorem callKeep (hI : DispIn vt tr rt S Sw Sd R it cell p wp T σ lines sc d S0 σ0 rs m0)
    (hC : CallAt lo vt S R p n ret d m)
    (hE : DrainEnd Sd T (siteJob vt tr R n) 0 eff (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off lines m
      { m with dmem := d1 } σ' lines')
    (hc : Confined eff W Rd cell) (hW : ∀ c q, W c q → Wr q)
    (hWr : ∀ q, Wr q → ¬ stk R S q ∧ ¬ InRange p poolBytes q ∧ ¬ InRange (addrOf globalPanicCountLabel) 8 q) :
    (∀ a < 2448, d1.get? (R + BitVec.ofNat 64 a) = m.dmem.get? (R + BitVec.ofNat 64 a)) ∧
      (∀ i < poolBytes, (i < 128 ∨ 136 ≤ i) → (i < 256 ∨ 264 ≤ i) → (i < 384 ∨ 392 ≤ i) →
        d1.get? (p + BitVec.ofNat 64 i) = m.dmem.get? (p + BitVec.ofNat 64 i)) ∧
      ∀ i < 8, d1.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) =
        m.dmem.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := by
  have hT := hI.two
  have hy := hI.hyp
  have hF := hy.frame
  have hpp := hI.pool
  have hnw := (PoolAt.bytes hpp.pre.pool).2
  have scr : ∀ {q}, scratch m (Sd + drainFrame) q → wakeSt R (Sd + drainFrame) q := fun {q} h ↦ by
    unfold scratch at h
    rw [hC.rsp] at h
    unfold wakeSt InRange at *
    omega
  have low : ∀ {q}, scratch m (Sd + drainFrame) q → stk R S q := fun h ↦ wakeSt_stk hF hy.sd (scr h)
  have cnt : ∀ {q}, Counts p q → InRange p poolBytes q := fun h ↦
    h.elim (word_pool (by decide)) (word_pool (by decide))
  refine ⟨fun a ha ↦ ?_, fun i hi h1 h2 h3 ↦ ?_, fun i hi ↦ ?_⟩
  · have hs : stk R S (R + BitVec.ofNat 64 a) := hF.win_stk (lo := a) (n := 1) (by omega) (by decide) (by
      have := inRange_add (a := R + BitVec.ofNat 64 a) (n := 1) (i := 0) (by decide) (by decide)
      rwa [BitVec.add_zero] at this)
    have hnp : ¬ InRange p poolBytes (R + BitVec.ofNat 64 a) := fun h ↦ hpp.lowPool _ ⟨hT, .inl h⟩ hs
    exact kept_off hE hc hW hC.rdi (hI.stkOff _ hs) (hC.kept _ (hy.lowOk _ hs).1)
      (fun h ↦ not_wakeSt_off hF hy.sd ha (scr h)) (fun h ↦ hnp (word_pool (by decide) h)) (fun h ↦ hnp (cnt h))
      (fun h ↦ (hI.late_off h).1 hs) fun h ↦ (hWr _ h).1 hs
  · have hq : InRange p poolBytes (p + BitVec.ofNat 64 i) := inRange_add (by decide) hi
    refine kept_off hE hc hW hC.rdi (hI.wrote_off (.inr hq)) (hC.join.mapped i hi)
      (fun h ↦ hpp.lowPool _ ⟨hT, .inl hq⟩ (low h)) (fun h ↦ ?_) (fun h ↦ ?_)
      (fun h ↦ (hI.late_off h).2.1 hq) fun h ↦ (hWr _ h).2.1 hq
    · have := pool_word hnw hi (by decide) h
      unfold poolCounter at this
      omega
    · rcases h with h | h
      · have := pool_word hnw hi (by decide) h
        unfold poolEntry at this
        omega
      · have := pool_word hnw hi (by decide) h
        unfold poolExited at this
        omega
  · have hq : InRange (addrOf globalPanicCountLabel) 8 (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
      inRange_add (by decide) hi
    have hnp : ¬ InRange p poolBytes (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun h ↦
      (hpp.pre.statics _ ⟨hT, .inl h⟩).2 hq
    have F := since_facts hT hI.entry (hC.since hI) hI.live
    have hoff := (F.shared _ (.inl (.inr (.inr (.inr (.inr hq))))) (hI.entry.ready.1.2.2.2.2.2.2.2.2.1 i hi)).1
    exact kept_off hE hc hW hC.rdi hoff (hC.join.noPanic.1 i hi)
      (fun h ↦ hy.statLow _ (.inr (.inr hq)) (low h)) (fun h ↦ hnp (word_pool (by decide) h)) (fun h ↦ hnp (cnt h))
      (fun h ↦ (hI.late_off h).2.2 hq) fun h ↦ (hWr _ h).2.2 hq

/-! ## The join -/

/-- **From the wait's end to the join's end**, for either dispatch: at `out` the wait is over (`Waited`, `Quiet.Inv`)
and the job done (`DrainEnd`); the join leaves `DispEnd`. `Wr` holds what the claims write. -/
theorem disp_join (hp : Placed code k) (V : WaitCode) (J : OutCode) (hJ : J.out = V.ret + 17)
    (hlo : 72 ≤ J.lo) (hI : DispIn vt tr rt S Sw Sd R it cell p wp T σ lines sc d S0 σ0 rs m0)
    (hit : WordAt d (R + 64#64) 8 it.toNat) (hC : CallAt J.lo vt S R p n ret d m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + (V.ret + 17)))
    (hQ : Quiet.Inv (waitCtx p m) (k + V.ret) (waitTable V.ret) st) {j : Nat} (hw : Waited p j st.data.dmem)
    (hE : DrainEnd Sd T (siteJob vt tr R n) 0 eff (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off lines m
      { m with dmem := st.data.dmem } σ' lines')
    (hwk : Woken T wp σ.thr m.dmem st.data.dmem) (hc : Confined eff W Rd cell) (hW : ∀ c q, W c q → Wr q)
    (hWr : ∀ q, Wr q → ¬ stk R S q ∧ ¬ InRange p poolBytes q ∧ ¬ InRange (addrOf globalPanicCountLabel) 8 q) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + J.fin) ∧
      DispEnd rt Sd T (siteJob vt tr R n) eff sc.tbs sc.off σ lines R it p wp m st'.data st.data.dmem σ' lines')
      st := by
  have hT := hI.two
  have hy := hI.hyp
  have hF := hy.frame
  have hpp := hI.pool
  have hpa := hpp.pre.pool
  obtain ⟨hrsp, hrbp, hr13, hdf⟩ := V.at_out hp hQ hpc
  obtain ⟨kF, kP, kG⟩ := callKeep hI hC hE hc hW hWr
  have hkE : Kept m.dmem st.data.dmem := hE.saved.2
  have hG : ∀ i < 8, InRange (addrOf globalPanicCountLabel) 8 (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
    fun i hi ↦ inRange_add (by decide) hi
  -- The `Pool`'s words past the counters, and the frame's.
  have wP : ∀ {a b v : Nat}, 392 ≤ a → a + b ≤ poolBytes → WordAt m.dmem (p + BitVec.ofNat 64 a) b v →
      WordAt st.data.dmem (p + BitVec.ofNat 64 a) b v := fun h1 h2 h ↦ h.of_agree fun i hi ↦ by
    rw [add_ofNat_add_ofNat]
    exact kP _ (by omega) (.inr (by omega)) (.inr (by omega)) (.inr (by omega))
  have wF : ∀ {a v : Nat}, a + 8 ≤ 2448 → WordAt m.dmem (R + BitVec.ofNat 64 a) 8 v →
      WordAt st.data.dmem (R + BitVec.ofNat 64 a) 8 v := fun h1 h ↦ h.of_agree fun i hi ↦ by
    rw [add_ofNat_add_ofNat]
    exact kF _ (by omega)
  have hjo := hC.join
  have hout : OutAt p st.data.dmem :=
    { lock := wP (by decide) (by decide) hjo.lock
      panicLock := wP (by decide) (by decide) hjo.panicLock
      payload := wP (by decide) (by decide) hjo.payload
      mapped := fun i hi ↦ hkE _ (hjo.mapped i hi)
      nw := hjo.nw
      noPanic := WordAt.of_agree hjo.noPanic kG
      panicNw := hjo.panicNw }
  have hitm : WordAt m.dmem (R + 64#64) 8 it.toNat := WordAt.of_agree hit fun i hi ↦ by
    show m.dmem.get? (R + BitVec.ofNat 64 64 + BitVec.ofNat 64 i) = d.get? (R + BitVec.ofNat 64 64 + BitVec.ofNat 64 i)
    rw [add_ofNat_add_ofNat]
    exact hC.frame _ (by omega) (.inl (by omega))
  have hlt := J.lo_lt
  refine (out_tail hp J hF hout (wF hlt hC.lockAddr) (wF (a := 64) (by decide) hitm)
    (fun i hi ↦ hkE _ (hC.kept _ (hy.lowOk _ (hF.frame_stk hi)).1))
    (hF.apart (by decide) fun i hi ↦ hpp.lowPool _ ⟨hT, .inl (inRange_add (by decide) hi)⟩)
    (hF.apart (by decide) fun i hi ↦ hy.statLow _ (.inr (.inr (hG i hi))))
    (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi h ↦
      (hpp.pre.statics _ ⟨hT, .inl h⟩).2 (hG i hi)) (hpc.trans (by rw [hJ])) ?_ (hrbp.trans hC.rbp)
    (hr13.trans hC.r13) rfl).mono fun st' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦ ⟨h1, ?_⟩
  · show rspOf st.data = R
    rw [hrsp, hC.rsp, BitVec.sub_add_cancel]
  -- The `Pool` at the join's end.
  have wO : ∀ {a b v : Nat}, a + b ≤ poolBytes → (∀ i < b, ¬ OutOff (a + i)) →
      WordAt st.data.dmem (p + BitVec.ofNat 64 a) b v → WordAt st'.data.dmem (p + BitVec.ofNat 64 a) b v :=
    fun ha ho h ↦ h.of_agree fun i hi ↦ by
      rw [add_ofNat_add_ofNat]
      exact h7 _ (by omega) (ho i hi)
  have hpw := PoolAt.workers hpa
  have wD : ∀ {a v : Nat}, 392 ≤ a → a + 8 ≤ poolBytes → (∀ i < 8, ¬ PubOff (a + i)) →
      (∀ i < 8, ¬ OutOff (a + i)) → WordAt d (p + BitVec.ofNat 64 a) 8 v →
      WordAt st'.data.dmem (p + BitVec.ofNat 64 a) 8 v := fun h1 h2 h3 h4 h ↦
    wO h2 h4 (wP h1 h2 (wordAt_pool hC.poolKeep h2 h3 h))
  have lock5 : ∀ {a : Nat}, a + 5 ≤ poolBytes → WordAt st'.data.dmem (p + BitVec.ofNat 64 a) 4 0 →
      WordAt st'.data.dmem (p + BitVec.ofNat 64 (a + 4)) 1 0 →
      WordAt st'.data.dmem (p + BitVec.ofNat 64 a) 5 0 := fun _ ha hb ↦
    WordAt.zero_append (n := 4) (m := 1) ha (by rwa [add_ofNat_add_ofNat])
  exact {
    rsp := h2
    rax := h3
    df := h4.trans hdf
    drain := hE
    woken := hwk
    kept := h5
    same := h6
    hole := fun q hq hn ↦ by
      have h1 : (st.data.dmem.get? q).isNone := hE.hole q hq hn
      rw [h6 q fun hx ↦ ?_]
      · exact h1
      · have h2 := hout.mapped (q - p).toNat hx
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel,
          Option.isNone_iff_eq_none.mp h1] at h2
        cases h2
    idle :=
      { lock := lock5 (by decide) h8 (wO (by decide) (fun i hi ↦ by unfold OutOff poolDispatchLock; omega)
          (wP (by decide) (by decide) hjo.poison))
        panicLock := lock5 (by decide) h9 (wO (by decide) (fun i hi ↦ by unfold OutOff poolPanicLock; omega)
          hout.panicPoison)
        payload := h10
        closed := ⟨_, Nat.le_add_right _ _, wO (by decide) (fun i hi ↦ by unfold OutOff poolEntry; omega) hw.1⟩
        workers := wD (by decide) (by decide) (fun i hi ↦ by unfold PubOff poolWorkers; omega)
          (fun i hi ↦ by unfold OutOff poolWorkers; omega) hpw.1
        len := wD (by decide) (by decide) (fun i hi ↦ by unfold PubOff poolWorkersLen; omega)
          (fun i hi ↦ by unfold OutOff poolWorkersLen; omega) hpw.2 } }

#guard_axioms callKeep
#guard_axioms disp_join

end

end

end ProverX64V3Clmul.Pool.FinishCall
