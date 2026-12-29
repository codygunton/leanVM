module

public import ProverX64V3Clmul.Trace.Append.Body.XPoolLines
public import ProverX64V3Clmul.Trace.Append.Body.PoolFree

/-!
# The dispatch lock free after the `XOR` table's pooled dispatch (x86-64)

`XHead.lockFreeOut`: at `.LBB507_95`, after the release (`XRelW`), the dispatch lock is free (`LockFree`): its futex word is the
release's `0`; its poison byte (`p + 540`) is the head's `0` (`XHead.lockFree`). `XHead.resultFreeOut`: the result mutex is free
and there is no payload (`ResultFree`): the mutex's futex word and the payload are the release's `0`, its poison byte
(`p + 548`) the head's, the entry's `0`. `XHead.poisonOut`: both poison bytes are kept on the way:

- by the window (`XWin.same`: none of the lock's futex word, the guard's frame word, the window's `Pool` words);
- by the wake and the call (`XDrainEntry.keep`: the `Pool`'s bytes at the view are the window's);
- by the contract's run (`DrainEnd.run`): it is none of `drain`'s stack, the counter, `Counts`, what the pool's threads may write
  (`LateFree`: `LateOff` and the workers' array apart from the `Pool`), `RtMem` (the pool's memory is not loose) and no row;
- by the release (`XRelW.same`: the lock's futex word, the result mutex's, the payload).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}
  {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}

/-- **The lock's and the result mutex's poison bytes after the release** (`.LBB507_95`, `p + 540` and `p + 548`) are the head
`mL`'s: through the window, the wake, the view `md` of `drain`'s call, `DrainEnd` to `dout` and the release's writes to `s`. -/
theorem XHead.poisonOut (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {mL mW md0 md : MachineData}
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL) (x : XWin C ((C.Q .xor).idx (C.Q .xor).P 0) mL mW)
    (w : XWoken C Sw mW md0) (hk : Kept md0.dmem md.dmem) (hsm : SameOutside md0.dmem md.dmem (InRange (C.F - 8#64) 8))
    (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p)
    {job : Job} (hjob : job.tasks = (xLayout C hv dp cp).n) {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hE : DrainEnd Sd C.T job 0 (appendEff .drow cp (xLayout C hv dp cp).bytes (xLayout C hv dp cp).pos
      (xLayout C hv dp cp).len (xLayout C hv dp cp).n) (LateFree σ' C.wp C.T C.tbs) rt σ' C.tbs C.off C.lines md
      { md with dmem := dout } σ2 l2)
    {s : MachineData} (hR : XRelW C.p C.F dout s) {o : Nat} (ho : o = 540 ∨ o = 548) :
    s.dmem.get? (C.p + BitVec.ofNat 64 o) = mL.dmem.get? (C.p + BitVec.ofNat 64 o) := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have PP := h.pool hT
  have w1 : PoolWayNew rt C m σ' C.lines md.dmem := r.wayView h hT x w hk hsm
  have hE0 : EntrySince rt S C .xor m σ' mL.dmem :=
    ((EntrySince.of_resize hP r.start r.loop r.rsz).tls hP r.call r.rt2).head hP r.kept r.same r.rs.rt
  have hthr : σ'.thr = C.σ.thr := hE0.threads.2
  have pnw : NoWrap C.p ProverAsm.Runtime.poolBytes := PP.pool.2.2.2.1
  have anw : NoWrap C.wp (workerBytes * C.T) := (PoolAt.array PP.pool).2
  have hlo := E.ready.2.2.1 hT
  obtain ⟨cs, ht, hso⟩ := hE.run
  rw [hjob] at ht
  have e := appendEff_tiles (L := xLayout C hv dp cp) ht md.dmem
  simp only [show (xLayout C hv dp cp).chunkPtr = cp from rfl] at e
  rw [e] at hso
  have dsub : ∀ {q : BitVec 64}, scratch md (Sd + drainFrame) q → scratchRet m (S + 224) q := fun hq ↦
    (drain_sub hP hrsp (scratchRet_of_scratch hq)).1
  have late0 : ∀ {q : BitVec 64}, LateMem σ' C.T C.tbs q → LateMem C.σ C.T C.tbs q := fun hq ↦ by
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
  -- The poison byte: the pool's memory, not loose, no row.
  have hp0 : InRange C.p ProverAsm.Runtime.poolBytes (C.p + BitVec.ofNat 64 o) := by
    unfold InRange ProverAsm.Runtime.poolBytes
    bv_omega
  have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem (C.p + BitVec.ofNat 64 o) := Or.inl (Or.inl ⟨hT, .inl hp0⟩)
  have hsh := E.shared.2.2.2.1 _ hpb
  have hloose : ¬ Loose C.σ C.T C.lines C.regs m.dmem (C.p + BitVec.ofNat 64 o) := by
    rintro ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨rg, hrg, hin⟩)
    · exact hsh.2.1 h1
    · exact isSome_not_isNone (E.poolBytes_mapped hT hpb) h1
    · exact hsh.2.2.2 ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
    · exact hsh.2.2.2 ⟨rg, List.mem_append_right _ hrg, hin⟩
  have hrow : OffRows .drow (xLayout C hv dp cp) (C.p + BitVec.ofNat 64 o) := fun _ _ hi hr ↦
    (xLoose_off h hT (r.rowWhere hi hr).2).1 hpb
  -- The contract's run keeps it.
  have e1 : dout.get? (C.p + BitVec.ofNat 64 o) = md.dmem.get? (C.p + BitVec.ofNat 64 o) := by
    refine (hso _ fun hx ↦ ?_).trans (doneTo_out (r.ctx hP).hc hrow _ _ _ _)
    rcases hx with hx | hx | hx | ⟨hx, -⟩
    · exact hsh.1 (dsub hx)
    · rw [hrdi] at hx
      rcases hx with hx | hx | hx
      · unfold InRange poolCounter at hx; bv_omega
      · unfold InRange poolEntry at hx; bv_omega
      · unfold InRange poolExited at hx; bv_omega
    · rcases hx with lm | ⟨i, -, hi, ha⟩
      · exact (hlo _ (late0 lm)).1 hp0
      · exact poolArr (arrIn hi ha) hp0
    · exact hloose (w1.since.loose (.inl hx))
  -- The wake and the call keep the `Pool`'s bytes; the window does not write the poison byte.
  have e2 : md.dmem.get? (C.p + BitVec.ofNat 64 o) = mW.dmem.get? (C.p + BitVec.ofNat 64 o) :=
    (XDrainEntry.keep (st := ⟨md, 0⟩) h hT r x w hsm).2 _ hp0
  have e3 : mW.dmem.get? (C.p + BitVec.ofNat 64 o) = mL.dmem.get? (C.p + BitVec.ofNat 64 o) := by
    refine x.same _ fun hw ↦ ?_
    rcases hw with hl | hg | hw
    · unfold InRange poolDispatchLock at hl; bv_omega
    · exact hsh.1 (hP.low_scr (slot_range_low hF (by omega) hg))
    · unfold WinW InRange poolCounter poolEntry poolExited poolJob at hw; bv_omega
  have e0 : s.dmem.get? (C.p + BitVec.ofNat 64 o) = dout.get? (C.p + BitVec.ofNat 64 o) := by
    refine hR.same _ fun hw ↦ ?_
    rcases hw with hw | hw | hw <;> (unfold InRange at hw; bv_omega)
  exact e0.trans (e1.trans (e2.trans e3))

/-- **The dispatch lock free after the release** (`.LBB507_95`): its futex word the release's `0`, its poison byte the head's
(`XHead.poisonOut`). -/
theorem XHead.lockFreeOut (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {mL mW md0 md : MachineData}
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL) (x : XWin C ((C.Q .xor).idx (C.Q .xor).P 0) mL mW)
    (w : XWoken C Sw mW md0) (hk : Kept md0.dmem md.dmem) (hsm : SameOutside md0.dmem md.dmem (InRange (C.F - 8#64) 8))
    (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p)
    {job : Job} (hjob : job.tasks = (xLayout C hv dp cp).n) {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hE : DrainEnd Sd C.T job 0 (appendEff .drow cp (xLayout C hv dp cp).bytes (xLayout C hv dp cp).pos
      (xLayout C hv dp cp).len (xLayout C hv dp cp).n) (LateFree σ' C.wp C.T C.tbs) rt σ' C.tbs C.off C.lines md
      { md with dmem := dout } σ2 l2)
    {s : MachineData} (hR : XRelW C.p C.F dout s) : LockFree C s.dmem := by
  refine ⟨hR.lock, (LockFree.of_five (r.lockFree h hT).2.2.2).poison.of_agree fun i hi ↦ ?_⟩
  obtain rfl : i = 0 := by omega
  rw [add_ofNat_zero]
  exact XHead.poisonOut h hT r x w hk hsm hrsp hrdi hjob hE hR (.inl rfl)

/-- **The result mutex free and no payload after the release** (`.LBB507_95`): the mutex's futex word and the payload the
release's `0`, its poison byte the head's (`XHead.poisonOut`), which is the entry's `0` (`PoolAt`). -/
theorem XHead.resultFreeOut (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {mL mW md0 md : MachineData}
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL) (x : XWin C ((C.Q .xor).idx (C.Q .xor).P 0) mL mW)
    (w : XWoken C Sw mW md0) (hk : Kept md0.dmem md.dmem) (hsm : SameOutside md0.dmem md.dmem (InRange (C.F - 8#64) 8))
    (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p)
    {job : Job} (hjob : job.tasks = (xLayout C hv dp cp).n) {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hE : DrainEnd Sd C.T job 0 (appendEff .drow cp (xLayout C hv dp cp).bytes (xLayout C hv dp cp).pos
      (xLayout C hv dp cp).len (xLayout C hv dp cp).n) (LateFree σ' C.wp C.T C.tbs) rt σ' C.tbs C.off C.lines md
      { md with dmem := dout } σ2 l2)
    {s : MachineData} (hR : XRelW C.p C.F dout s) : ResultFree C s.dmem := by
  obtain ⟨-, -, -, -, -, hmu, -⟩ := (h.pool hT).pool
  have hmu : WordAt m.dmem (C.p + BitVec.ofNat 64 544) 5 0 := hmu
  refine ⟨wordAt_of_digits (by decide) fun i hi ↦ ?_, hR.payload⟩
  rw [Nat.zero_div]
  by_cases h4 : i < 4
  · have := hR.mutex.byte h4
    rwa [Nat.zero_div] at this
  · obtain rfl : i = 4 := by omega
    have hq : InRange C.p ProverAsm.Runtime.poolBytes (C.p + BitVec.ofNat 64 548) := by
      unfold InRange ProverAsm.Runtime.poolBytes
      bv_omega
    have e := hmu.byte (i := 4) (by omega)
    rw [Nat.zero_div, add_ofNat_add_ofNat] at e
    rw [add_ofNat_add_ofNat, XHead.poisonOut h hT r x w hk hsm hrsp hrdi hjob hE hR (.inr rfl),
      r.poolMem h hT _ ⟨hT, .inl hq⟩]
    exact e

omit [Host] in
/-- **`Pool::entry` closed after the release**: the dispatch's `Waited` at the wait's end, which the release does not write. -/
theorem XRelL.closed {pr : Reg64} {F : BitVec 64} {dout : DataMem} {s : MachineData} (hR : XRelL pr C.p F dout s) {j : Nat}
    (hW : Waited C.p j dout) : EntryClosed C s.dmem :=
  (EntryClosed.of_waited hW).of_agree fun q hq ↦ hR.same q fun hw ↦ by
    unfold InRange poolEntry at hq
    rcases hw with hw | hw | hw <;> (unfold InRange at hw; bv_omega)

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.poisonOut
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.lockFreeOut
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.resultFreeOut
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XRelL.closed
