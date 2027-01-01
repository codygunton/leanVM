module

public import ProverX64V3Clmul.Trace.Append.Body.XJobBytes
public import ProverX64V3Clmul.Trace.Append.Body.XDrainK2
public import ProverX64V3Clmul.Trace.Append.Body.XDrainK1
public import ProverX64V3Clmul.Trace.Append.Body.XLock
import ProverAsm.Runtime.DispatchRt

/-!
# The `XOR` job's `JobOk` and invariant at `drain`'s call, from the head, the window and the wake (x86-64)

`XHead.viewJob`: for the view `md` of `drain`'s call that `AtXDrainEntry` names (its witnesses: the head `XHead` at `mL`, the
window `XWin` to `mW`, the wake `XWoken` to `md0`, then `Kept` and the return slot at `F - 8` only, RSP `F - 8`), and the site's
`priv` that the opening's certificate chooses (none: `fun _ ↦ False`, as `AtXOpen.quietOpen` takes it), `ClaimRunIn.dispatch`'s
`hJ` (`JobOk`, through `XHead.jobOk`) and `hInv` (`AppendInv`, through `XHead.invView` and `appendInv_agree`). The runtime's state
`σ'` and the scratches' lines `C.lines` are the head's, the same witnesses as `XHead.way`'s `PoolWayNew`.

- `XDrainEntry.arr` (`XDrainK1`): the workers' array at `mW` is the entry's (the pool's memory, which the head kept, `XHead.poolMem`, and the lock,
  the guard and the window do not write). The proof is XorPool's `XDrainEntry.arr` (c6-xlock), here without `XCall`.
- `XDrainEntry.parkPool` (`XDrainK2`): so each parker word that the wake may write (`Parkers` at `mW`, its address read from the array) is the pool's
  memory at the entry (`parkerOf_congr`, `once_congr`): `XHead.invView`'s `hpark`. XorPool's `XDrainEntry.parkPool`.
- `XHead.parkOff`: such a parker word is off the `Pool` and the workers' array (`PoolPre.parker`).
- `XHead.wayView`: `PoolWayNew rt C m σ' C.lines md.dmem` (`xor_dispatch`'s `hway`) from the head's (`XHead.way`'s witnesses): the
  lock, the guard, the window, the parker words, the wake's stack and the return slot are none of what `PoolWayNew` reads, off the
  runtime's memory and the GOT slots.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}
  {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}

/-- **A parker word that the wake may write is off the `Pool` and the workers' array** (`PoolPre.parker`, at the entry's
address, `XHead.arrWin`). -/
theorem XHead.parkOff (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {mL mW : MachineData} {n : Nat}
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL) (x : XWin C n mL mW) {q : BitVec 64}
    (hq : Parkers C.wp C.T mW.dmem q) :
    ¬ InRange C.p ProverAsm.Runtime.poolBytes q ∧ ¬ InRange C.wp (workerBytes * C.T) q := by
  have hArr := XDrainEntry.arr h hT r x
  obtain ⟨i, hi, ho, hin⟩ := hq
  have ho0 : WordAt m.dmem (onceAddr C.wp i) 4 0 := once_congr hi (fun q hq ↦ (hArr q hq).symm) ho
  have e : parkerOf mW.dmem C.wp i = parkerOf m.dmem C.wp i := parkerOf_congr hi hArr
  rw [e] at hin
  have hp := ((h.pool hT).parker i hi ho0).2 _ hin
  rwa [addr_of_sub'] at hp

/-- **The pool's way at `drain`'s call** (`PoolWayNew`, `xor_dispatch`'s `hway`), for the runtime's state `σ'` and the scratches'
lines `C.lines` of the head (`XHead.way`'s): the window, the wake and the call write the dispatch lock, the guard's slot, the
window, the started workers' parker words, the wake's stack and the return slot. None is the `Pool`'s word of the workers'
array or its count, a byte of the array, a static, a vtable's slot, `WORKER_ID`, a word the threads only read or a scratch's
cell; all are off the runtime's memory and the GOT slots. -/
theorem XHead.wayView (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {mL mW md0 md : MachineData} {n : Nat}
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL) (x : XWin C n mL mW) (w : XWoken C Sw mW md0)
    (hk : Kept md0.dmem md.dmem) (hsm : SameOutside md0.dmem md.dmem (InRange (C.F - 8#64) 8)) :
    PoolWayNew rt C m σ' C.lines md.dmem := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have PP := h.pool hT
  have w0 : PoolWayNew rt C m σ' C.lines mL.dmem :=
    (((EntrySince.of_resize hP r.start r.loop r.rsz).tls hP r.call r.rt2).head hP r.kept r.same r.rs.rt).way h hT
  have hE : EntrySince rt S C .xor m σ' mL.dmem :=
    ((EntrySince.of_resize hP r.start r.loop r.rsz).tls hP r.call r.rt2).head hP r.kept r.same r.rs.rt
  have hK := xview_kept x w hk
  have poolLow : ∀ q, PoolMem C.p C.wp C.T m.dmem q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl hq))).1 (hP.low_scr hl)
  -- From the wake loop's start to the view: off the parker words and the frame's stack.
  have fromWin : ∀ q, ¬ Parkers C.wp C.T mW.dmem q → ¬ low C.F S q → md.dmem.get? q = mW.dmem.get? q := fun q hp hl ↦
    (hsm q fun hc ↦ hl (low_of_frame hF (by unfold InRange at *; omega))).trans
      (w.woken.2 q fun hx ↦ hx.elim hp fun hst ↦ hl (wakeSt_low hF hP.sw hst))
  -- Off the pool's memory and the frame's stack: the head's.
  have keepLow : ∀ q, ¬ PoolMem C.p C.wp C.T m.dmem q → ¬ low C.F S q → md.dmem.get? q = mL.dmem.get? q :=
    fun q hpm hl ↦ (fromWin q (fun hx ↦ hpm ((XDrainEntry.parkPool h hT (XDrainEntry.arr h hT r x) hx).1)) hl).trans (x.same q fun hw ↦ by
      rcases hw with hl' | hs | hw
      · exact hpm ⟨hT, .inl (xlockIn hl')⟩
      · exact hl (slot_range_low hF (by omega) hs)
      · exact hpm ⟨hT, .inl (WinW.pool hw).1⟩)
  -- The `Pool`'s words of the workers' array and its count: the head's.
  have wkAgree : ∀ {o : Nat}, (o = poolWorkers ∨ o = poolWorkersLen) → ∀ q, InRange (C.p + BitVec.ofNat 64 o) 8 q →
      md.dmem.get? q = mL.dmem.get? q := fun {o} ho q hq ↦ by
    have hq' : InRange C.p ProverAsm.Runtime.poolBytes q := by
      rcases ho with rfl | rfl
      · exact BarFix.sub hq (show poolWorkers + 8 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)
      · exact BarFix.sub hq (show poolWorkersLen + 8 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)
    refine (fromWin q (fun hx ↦ (r.parkOff h hT x hx).1 hq') (poolLow q ⟨hT, .inl hq'⟩)).trans (x.same q fun hw ↦ ?_)
    rcases hw with hl | hs | hw
    · unfold InRange at hl hq
      rcases ho with rfl | rfl <;> simp only [poolDispatchLock, poolWorkers, poolWorkersLen] at hl hq <;> bv_omega
    · exact poolLow q ⟨hT, .inl hq'⟩ (slot_range_low hF (by omega) hs)
    · unfold WinW InRange at hw
      unfold InRange at hq
      rcases ho with rfl | rfl <;>
        simp only [poolCounter, poolEntry, poolExited, poolJob, poolWorkers, poolWorkersLen] at hw hq <;> bv_omega
  -- The workers' array: the entry's.
  have arrView : ∀ q, InRange C.wp (workerBytes * C.T) q → md.dmem.get? q = mL.dmem.get? q := fun q hq ↦
    ((fromWin q (fun hx ↦ (r.parkOff h hT x hx).2 hq) (poolLow q ⟨hT, .inr (.inl hq)⟩)).trans
      (XDrainEntry.arr h hT r x q hq)).trans (r.poolMem h hT q ⟨hT, .inr (.inl hq)⟩).symm
  have hs : SameOutside mL.dmem md.dmem (fun q ↦ PoolMem C.p C.wp C.T m.dmem q ∨ low C.F S q) := fun q hq ↦
    keepLow q (fun hp ↦ hq (.inl hp)) fun hl ↦ hq (.inr hl)
  have hdr : ∀ {q}, InRegions ((C.hc0 .xor).block 24) q → InRegions (C.sfBlks ++ C.Bp) q := fun ⟨b, hb, hin⟩ ↦
    ⟨b, List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)), hin⟩
  -- A worker's `WORKER_ID`: none of the pool's memory (in no live block) and off the frame's stack, so the head's.
  have idV : ∀ q, IdMem C.T σ'.tls q → md.dmem.get? q = mL.dmem.get? q := fun q ⟨i, h0, hi, hx⟩ ↦ by
    rw [w0.since.threads.1, (E.ready.1.2.2.2.1 i hi).2.2.2.2.1] at hx
    exact keepLow q (ProverAsm.Runtime.PoolReady.idMem_off E.ready h.la ⟨i, h0, hi, hx⟩)
      fun hl ↦ (E.shared.2.2.2.1 q (.inr (.inl ⟨i, hi, .inr hx⟩))).1 (hP.low_scr hl)
  exact
    { since := w0.since.trans (CallSince.write hK (PoolAt.array PP.pool).2 (fun q hq ↦
        hq.elim (wkAgree (.inl rfl) q) (arrView q)) idV)
      live := w0.live
      new := w0.new
      workers := w0.workers.of_agree fun i hi ↦ wkAgree (.inl rfl) _ (NativeRustcX64.Sym.Cfg.inRange_base_add hi)
      len := w0.len.of_agree fun i hi ↦ wkAgree (.inr rfl) _ (NativeRustcX64.Sym.Cfg.inRange_base_add hi)
      stat := fun q hq ↦ by
        have hF' : (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange C.it 1 q ∨
            InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q :=
          hq.imp_right fun hq ↦ hq.imp_right fun hq ↦ .inr (.inl hq)
        obtain ⟨-, -, h3, h4, -⟩ := hP.fixed q (.inl (CallG.fixed_of hF'))
        refine (keepLow q (fun hp ↦ ?_) fun hl ↦ h4 (hP.low_scr hl)).trans (w0.stat q hq)
        obtain ⟨b, hb, hin, -⟩ := hP.poolBlk hT q hp
        exact h3 ⟨b, hb, hin⟩
      ro := fun q hq ↦ (keepLow q (fun hp ↦ ((E.ready.2.2.2.1 hT).2.2 q hq).1 hp)
        fun hl ↦ (E.shared.2.2.2.2.1 hT q hq).1 (hP.low_scr hl)).trans (w0.ro q hq)
      rt := RtAt.of_same w0.rt hK hs (fun q hq ho ↦ by
          rcases hE.own q ho with h1 | h1 | h1 <;> rcases hq with hp | hl
          · exact PP.own q hp h1
          · exact hP.pre.2.2.2.1 q (hP.low_scr hl) h1
          · exact isSome_not_isNone (E.poolBytes_mapped hT (.inl (.inl hp))) h1
          · exact isSome_not_isNone (BarFix.mapped hP.pre.1.2.2 (hP.low_scr hl)) h1
          · obtain ⟨b, hb, hin⟩ := hdr h1
            exact hP.pool_apart hT hp hb hin
          · obtain ⟨b, hb, hin⟩ := hdr h1
            exact hP.stackLive q (hP.low_scr hl) ⟨b, hP.blk_live hb, hin⟩)
        fun l hl i hi hq ↦ hq.elim (PP.got l hl i hi) fun hlo ↦ hP.got l hl i hi (inRange_le hlo (by omega))
      tls := fun i hi ↦ by
        obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := w0.tls i hi
        refine ⟨LocalJob.scratchAt_congr t1 (fun q hq ↦ keepLow q (fun hp ↦ hP.scrPool q ⟨hT, i, hi, .inl hq⟩ ⟨hT, hp⟩)
          fun hl ↦ (hP.fixed q (.inr ⟨hT, i, hi, hq⟩)).2.2.2.1 (hP.low_scr hl)) fun j hj ↦ hK _ (t1.2.2.2.2.2.2.2.1 j hj),
          t2, t3, t4, t5, fun q hq ↦ ⟨hK q (t6 q hq).1, (t6 q hq).2.1, (t6 q hq).2.2⟩, t7⟩ }

/-- **The `XOR` job at `drain`'s call**: `ClaimRunIn.dispatch`'s `hJ` and `hInv` for `L = xLayout C hv dp cp`, `R c = L.Reads .drow`,
`W c = appendW`, at the view `md` of `AtXDrainEntry`'s witnesses, the opening's `priv` none (`xcert`'s). -/
theorem XHead.viewJob (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {mL mW md0 md : MachineData} {n : Nat}
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL) (x : XWin C n mL mW) (w : XWoken C Sw mW md0)
    (hk : Kept md0.dmem md.dmem) (hsm : SameOutside md0.dmem md.dmem (InRange (C.F - 8#64) 8)) (hrsp : rspOf md = C.F - 8#64)
    {data : BitVec 64} {o : MachineState} {out : Int64} {J₀ I stop : MachineState → Prop} {sl : BitVec 64 → Prop}
    (O : Opening rt S Sd C .xor data (xLayout C hv dp cp).n m σ' C.lines o md sl (fun _ ↦ False) out J₀ I stop) :
    (∀ stk mem, JobOk (dispOf rt Sd C.T C.tbs C.off (appendJob .drow data (Tbl.vt .xor) (xLayout C hv dp cp).n) C.cell σ'
      C.lines 0 md sl (fun _ ↦ False) stop stk mem) ((xLayout C hv dp cp).J .drow) (fun _ ↦ (xLayout C hv dp cp).Reads .drow)
      (appendW .drow cp (xLayout C hv dp cp).pos (xLayout C hv dp cp).len (xLayout C hv dp cp).n)) ∧
    ∀ c d, ClaimOf C.T (xLayout C hv dp cp).n c →
      (∀ q, (xLayout C hv dp cp).Reads .drow q ∨
        appendW .drow cp (xLayout C hv dp cp).pos (xLayout C hv dp cp).len (xLayout C hv dp cp).n c q →
          d.get? q = md.dmem.get? q) →
      (∀ q, (xLayout C hv dp cp).J .drow q → (d.get? q).isSome) → AppendInv .drow (xLayout C hv dp cp) d :=
  ⟨fun stk mem ↦ r.jobOk O h hT (xview_kept x w hk) hrsp (fun _ h ↦ h.elim) stk mem,
    appendInv_agree (r.invView h hT x w hk hsm fun _ hq ↦ (XDrainEntry.parkPool h hT (XDrainEntry.arr h hT r x) hq).1)⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.parkOff
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.wayView
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.viewJob
