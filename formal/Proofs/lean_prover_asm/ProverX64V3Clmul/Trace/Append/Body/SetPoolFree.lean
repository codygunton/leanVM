module

public import ProverX64V3Clmul.Trace.Append.Body.SetPoolKeep

/-!
# The pooled `SET` publication to the next table's entry, the pool free (x86-64)

- `set_poolOut`: the `Pool`'s words from `p + 536` to `p + 560` at the wait's `out` are the view's: none of `DrainEnd.run`'s
  exceptions (`drain`'s stack, the counter and the counts, `LateFree`, `RtMem`) and no row (a row's byte is `Loose`);
- `set_lockOut`: after the release (`XRelW`), the fix-up and the frees, the dispatch lock is free (its futex word the release's
  `0`, its poison byte the view's), `Pool::entry` closed (the dispatch's `Waited`), the result mutex free and no payload (the
  mutex's word and the payload the release's `0`, its poison byte the view's): the fix-up and the frees keep the `Pool`'s bytes;
- `AtSOpen.next`: from the `SET` table's opening store to the next table's entry `.LRowSetAppend_321` (block 391), `NextAt .set .deref`
  for the frees' last runtime `σF` and the lines `l2` that the one dispatch's `DrainEnd` returns.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}
  {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
  {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem}

/-- **The `Pool`'s words from `p + 536` at the `SET` wait's `out` are the view's.** -/
theorem set_poolOut (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} {o : MachineData}
    (w : SOpened K0 rt S Sd C m σT d0 m0 σL hv l st σ hc cp dp dJ o) {s : MachineState} {σ2 : RtState}
    {l2 : Nat → BitVec 64 × Nat} (dd : SDispatched K0 rt Sd C hv l σ cp dp o s σ2 l2)
    {q : BitVec 64} (hq : InRange (C.p + BitVec.ofNat 64 536) 24 q) :
    s.data.dmem.get? q = (sview K0 C Sd o).dmem.get? q := by
  obtain ⟨hE, hs, r, -, -, hway, hrsp, hrdi, -, -⟩ := w
  have hD := dd.drain
  generalize sview K0 C Sd o = md at hway hrsp hrdi hD ⊢
  have hT : 2 ≤ C.T := hs.2.2.1
  have hP := h.toAppendCallPre
  have E := h.entry hT .xor
  have PP := h.pool hT
  have J := (r.toT hP hE).job
  have hcon := (tabCtxK (k := .srow) rfl (by decide) (by decide) hP J).hc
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
  have e := appendEff_tilesK (k := .srow) (L := tLayout .set C hv dp cp) ht md.dmem
  simp only [show (tLayout .set C hv dp cp).chunkPtr = cp from rfl] at e
  rw [e] at hso
  refine (hso q fun hx ↦ ?_).trans
    (doneTo_out hcon (fun _ _ hi hr ↦ notLoose (tsrc_loose hT hE.jobLoop (job_rowWhere hE.jobLoop r.a J hi hr).2)) _ _ _ _)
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

/-- **The dispatch lock and the result mutex free, `Pool::entry` closed, after the pooled `SET` frees** (x86-64): from the view's
poison bytes and payload `0` (`SOpened`), the one dispatch's `DrainEnd` and `Waited` at the wait's `out` (`SDispatched`), the release
(`XRelW` to `s'`), the fix-up and the frees (`SFreed`). -/
theorem set_lockOut (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} {o : MachineData}
    (w : SOpened K0 rt S Sd C m σT d0 m0 σL hv l st σ hc cp dp dJ o) {s : MachineState} {σ2 : RtState}
    {l2 : Nat → BitVec 64 × Nat} (dd : SDispatched K0 rt Sd C hv l σ cp dp o s σ2 l2)
    {s' stE stD : MachineState} {σ1 σF : RtState} {d1 : DataMem} (hR : XRelW C.p C.F s.data.dmem s'.data)
    (fr : SFreed K0 rt S C m σT d0 hv st hc cp dp s'.data.dmem σ2 stE σ1 d1 σF stD) :
    LockFree C stD.data.dmem ∧ EntryClosed C stD.data.dmem ∧ ResultFree C stD.data.dmem := by
  have hT : 2 ≤ C.T := w.pool.2.2.1
  have hE := w.loop
  have r := w.raw
  have hP := h.toAppendCallPre
  have E := h.entry hT .xor
  obtain ⟨c, -⟩ := r.clG hP hE
  have a := r.a
  obtain ⟨hl, -, -, -, -, -, -⟩ := id hE
  obtain ⟨-, -, -, -, hown2, -, -⟩ := dd.drain.step
  have hkept := dd.drain.saved.2
  have pnw : NoWrap C.p ProverAsm.Runtime.poolBytes := (h.pool hT).pool.2.2.2.1
  -- The release's poison bytes and the view's.
  have pois : ∀ {o' : Nat}, (o' = 540 ∨ o' = 548) →
      s'.data.dmem.get? (C.p + BitVec.ofNat 64 o') = (sview K0 C Sd o).dmem.get? (C.p + BitVec.ofNat 64 o') := fun {o'} ho ↦ by
    refine (hR.same _ fun hw ↦ ?_).trans (set_poolOut h w dd ?_)
    · unfold NoWrap ProverAsm.Runtime.poolBytes at pnw
      rcases hw with hw | hw | hw <;> (unfold InRange at hw; bv_omega)
    · unfold NoWrap ProverAsm.Runtime.poolBytes at pnw
      unfold InRange
      bv_omega
  have lf : LockFree C s'.data.dmem := ⟨hR.lock, w.poison.of_agree fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero]
    exact pois (.inl rfl)⟩
  have rf : ResultFree C s'.data.dmem := by
    refine ⟨wordAt_of_digits (by decide) fun i hi ↦ ?_, hR.payload⟩
    rw [Nat.zero_div]
    by_cases h4 : i < 4
    · have := hR.mutex.byte h4
      rwa [Nat.zero_div] at this
    · obtain rfl : i = 4 := by omega
      have e := w.result.mutex.byte (i := 4) (by omega)
      rw [Nat.zero_div, add_ofNat_add_ofNat] at e
      rw [add_ofNat_add_ofNat, pois (.inr rfl)]
      exact e
  have cl : EntryClosed C s'.data.dmem := hR.closed dd.waited.choose_spec
  -- The fix-up and the frees keep the `Pool`'s bytes.
  obtain ⟨⟨-, -, -, -, hkE, hsE, -, -, -⟩, -⟩ := fr.fix
  have hcap : chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) ≤ hc.cap.toNat := a.capC
  have keep : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → stD.data.dmem.get? q = s'.data.dmem.get? q := by
    intro q hq
    have hpm : PoolMem C.p C.wp C.T m.dmem q := ⟨hT, .inl hq⟩
    have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := Or.inl (Or.inl hpm)
    have h' := E.shared.2.2.2.1 q hpb
    have notLoose : ¬ Loose C.σ C.T C.lines C.regs m.dmem q := by
      rintro ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨rg, hrg, hin⟩)
      · exact h'.2.1 h1
      · exact isSome_not_isNone (E.poolBytes_mapped hT hpb) h1
      · exact h'.2.2.2 ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
      · exact h'.2.2.2 ⟨rg, List.mem_append_right _ hrg, hin⟩
    have hrt := w.way.poolRt h hT hq
    have hmS : (s'.data.dmem.get? q).isSome := hR.kept q (hkept q hrt (BarFix.mapped (pool_mapped h hT w.way) hq))
    have ho2 : ¬ σ2.own q := fun ho ↦ hrt (hown2 q ho)
    have stk : ¬ InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 8) q := fun hs' ↦
      h'.1 (hP.low_scr (inRange_le hs' (by omega)))
    have hEq : stE.data.dmem.get? q = s'.data.dmem.get? q := hsE q fun hw ↦ by
      rcases hw with hw | hw | ⟨c', -, hcN, hw⟩
      · exact (offPool h hT (.inl (CallG.fixed_of (.inr (.inr (.inl hw)))))).1 hpm
      · exact (offPool h hT (.inl (.inl ⟨.set,
          .inl (show InRange (C.sf + BitVec.ofNat 64 64) 32 q from inRange_of_add hw (by omega) (by omega))⟩))).1 hpm
      · have hnw := c.entNw
        have hin : InRange hc.ptr (24 * hc.cap.toNat) q := by
          unfold InRange centry at *
          bv_omega
        exact notLoose (tsrc_loose hT hE.jobLoop (sbuf_ssrc hE a hin))
    have hmE : (stE.data.dmem.get? q).isSome := hkE q hmS
    have nd : ¬ InRange dp (8 * chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0)) q := fun hd ↦
      notLoose (tsrc_loose hT hE.jobLoop (src_of_fresh hE.jobLoop (r.dst.fresh q hd)))
    have nt : ¬ InRange hv.ptr (32 * hv.cap.toNat) q := fun ht' ↦ by
      have hc0 : hv.cap ≠ 0 := fun e ↦ by rw [e] at ht'; unfold InRange at ht'; simp at ht'
      have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
        simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
      exact notLoose (tsrc_loose hT hE.jobLoop ((hl.freshT q ⟨_, hmem, ht'⟩).elim .inl fun h1 ↦ .inr (.inl h1)))
    obtain ⟨e1, m1, o1⟩ : d1.get? q = stE.data.dmem.get? q ∧ (d1.get? q).isSome ∧ ¬ σ1.own q := by
      rcases fr.dst with ⟨-, rfl, rfl⟩ | ⟨-, x1⟩
      · exact ⟨rfl, hmE, ho2⟩
      · exact x1.keepAt hmE ho2 stk nd
    rcases fr.tasks with ⟨-, rfl, hd⟩ | ⟨-, x2⟩
    · rw [hd, e1, hEq]
    · rw [(x2.keepAt m1 o1 stk nt).1, e1, hEq]
  exact ⟨lf.of_agree fun q hq ↦ keep q (BarFix.sub hq
      (show poolDispatchLock + 5 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)),
    cl.of_agree fun q hq ↦ keep q (BarFix.sub hq (show poolEntry + 8 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)),
    rf.of_agree fun q hq ↦ keep q (BarFix.sub hq (show 544 + 16 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))⟩

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}

/-- **The pooled `SET` publication from its opening `o` to the next table's entry** (x86-64): `AtSOpen.dropped` (the one dispatch,
the release, the fix-up and the frees) reaches `.LRowSetAppend_321` (`NextAt .set .deref`) for the frees' last runtime `σF` and the
lines `l2` that the dispatch's `DrainEnd` returns: `PoolWayFree` (`set_poolWay`, `set_lockOut`), the lines none of the later
tables' blocks nor the parts' (`set_linesOff`), and what the next table's entry takes (`set_tabIn`). -/
theorem AtSOpen.next {KT : Nat} (hdr : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S) (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure03.code KT)
    (h56 : 56 ≤ Sd) (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtSOpen K0 rt S C m o) :
    Eventually (step1 Host.exe) (fun stD ↦ ∃ (σF : RtState) (l2 : Nat → BitVec 64 × Nat),
      NextAt .set .deref (K0 + b391Offset) rt S C m σF l2 stD) o := by
  obtain ⟨σT, d0, m0, σL, hv, l, st, σ, hc, cp, dp, dJ, w, hev⟩ :=
    AtSOpen.dropped (Sw := Sw) hdr h hfree hcode hpT h56 hbud ho
  refine hev.mono fun stD ⟨s, s', σ2, l2, dd, hR, _, stE, σ1, d1, σF, fr⟩ ↦ ?_
  obtain ⟨hlf, hcl, hrf⟩ := set_lockOut h w dd hR fr
  have hwF := set_poolWay h w dd hR fr
  exact ⟨σF, l2, set_tabIn h w dd hR fr hwF, fun _ ↦ ⟨⟨hwF, hlf, hcl, hrf⟩, set_linesOff h w dd⟩, fr.pc, fr.rsp,
    fr.df, fr.rbx, fr.r14⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_poolOut
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_lockOut
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtSOpen.next
