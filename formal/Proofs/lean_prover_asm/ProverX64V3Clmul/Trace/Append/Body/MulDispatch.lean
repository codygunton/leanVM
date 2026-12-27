module

public import ProverX64V3Clmul.Trace.Append.Body.MulOpenJob
public import ProverX64V3Clmul.Trace.Drow

/-!
# The `MUL` table's dispatch under the pool's contract, from its opening (x86-64)

`xor_dispatch` for the `MUL` table. From `AtMOpen` with `MPubAt`'s own job witnesses destructured once: the job at `POOL`'s test
(`MPool.raw`, `MRaw`; `JobSt` by `MRaw.jobSt`); its rows apart from each other and from the dispatcher's `WORKER_ID`
(`mul_rowsApart`: distinct chunks apart by the resize's `sep`; a row's byte `MSrc`, so `Loose` at the entry, so no byte of the
dispatch's); the trampoline's reads off the rows and the cell (`mul_readsOff`); the claims `Confined` to their rows and the reads
(`mul_confinedR`) and apart (`mul_hap`). `AtMOpen.dispatch` applies the generic trampoline (`Drow.trampoline_in` for
`tLayout .mul`) and `ClaimRunIn.dispatch` once, on `mul_opening`'s `Opening` and `mul_viewJob`'s `JobOk` and invariant.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}
  {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
  {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem}

/-- **The `MUL` job at `POOL`'s test** (`MRaw`), from `MPubAt`'s own job witnesses (`hA` to `hSs`); R15 through the job's state
of `MPubAt`'s `MJobW`. -/
theorem MPool.raw (h : AppendCallPre rt S Sw Sd C m) (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l) {st s : MachineState}
    (hs : MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st)
    (hA : AState rt S m (mulKr C m) (mulCtx C σT d0) σ hc cp (chunksOf (mulCtx C σT d0).E) (chunksOf (mulCtx C σT d0).E) dJ)
    (hD : DstOk (mulCtx C σT d0) σ hc cp dp dJ)
    (hKJ : Kept dJ s.data.dmem) (hSJ : SameOutside dJ s.data.dmem (fun q ↦ jobW C.F q ∨ callSt C.F S q))
    (hXW : XWords C.F (chunksOf (mulCtx C σT d0).E) dp s.data.dmem)
    (hKs : Kept s.data.dmem st.data.dmem) (hSs : SameOutside s.data.dmem st.data.dmem (InRange C.it 1)) :
    MRaw rt S C m σT d0 σ hc cp dp dJ st.data := by
  have hF : FrameFit S C.F := h.frameFit
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have itLow : ¬ low C.F S C.it := fun hl' ↦
    (h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))).2.2.2.1 (h.low_scr hl')
  obtain ⟨-, -, -, s', hj', -, -, -, -, -, hr15, -, -, hit1⟩ := hs
  obtain ⟨-, σ', hc', cp', dp', dJ', a', -, -, -, -, -, -, -, -, hr15J⟩ := hj'
  have hwn := hE.2.2.2.1
  have ws : ∀ {o v : Nat}, o + 8 ≤ 168 → WordAt s.data.dmem (slot C.F o) 8 v → WordAt st.data.dmem (slot C.F o) 8 v :=
    fun {o _} ho hw' ↦ hw'.of_agree fun i hi ↦ hSs _ fun hin ↦ by
      have e : slot C.F o + BitVec.ofNat 64 i = C.it := eq_of_inRange_one hin
      exact itLow (e ▸ slot_range_low hF ho (inRange_off0 (a := slot C.F o) (n := 8) hi (by decide)))
  exact
    { a := hA
      dst := hD
      kept := fun p hp ↦ hKs p (hKJ p hp)
      same := fun q hq ↦ (hSs q fun hin ↦ hq (.inr (.inr hin))).trans
        (hSJ q fun h' ↦ hq (h'.elim .inl fun h' ↦ .inr (.inl h')))
      words := ⟨ws (by omega) hXW.data, ws (by omega) hXW.dcap, ws (by omega) hXW.dptr, ws (by omega) hXW.dlen,
        ws (by omega) hXW.tasks, ws (by omega) hXW.dst⟩
      it1 := hit1
      r15 := hr15.trans (hr15J _ (a'.word hF (by omega) hwn)) }

/-- **The dispatcher's `WORKER_ID` is no `MSrc` byte**: such a byte is `Loose` at the entry, so none of the dispatch's reads. -/
theorem msrc_cell (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l)
    {q : BitVec 64} (hc : InRange C.cell 8 q) (hq : MSrc C m0 σL q) : False :=
  (loose_off h hT (msrc_loose hT hE hq)).1 (.inl (.inr (.inr (.inr (.inl hc)))))

/-- **The `MUL` job's rows are apart** (`RowsApart`): from each other (one chunk's rows by their offsets, distinct chunks by the
resize's `sep`) and from the dispatcher's `WORKER_ID` (`msrc_cell`). -/
theorem mul_rowsApart (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m (mulKr C m) (mulCtx C σT d0) σ hc cp (chunksOf (mulCtx C σT d0).E) (chunksOf (mulCtx C σT d0).E) dJ)
    {md : MachineData} (J : JobSt S C m .mul hv dp cp σ md) :
    RowsApart .drow cp ((C.Q .mul).tpos (C.start .mul) ((C.Q .mul).idx (C.Q .mul).P 0)) C.cell := by
  have hla : LiveApart σ md.dmem := J.la
  have hposn := (C.Q .mul).tpos_idx0 (C.start .mul) _ (Nat.le_refl _)
  have hcN : ∀ {i}, i < (C.Q .mul).tpos (C.start .mul) ((C.Q .mul).idx (C.Q .mul).P 0) →
      i / 16384 < chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) := fun {i} hi ↦ by
    rw [hposn] at hi
    unfold chunksOf
    omega
  have hlive : ∀ {i}, i < (C.Q .mul).tpos (C.start .mul) ((C.Q .mul).idx (C.Q .mul).P 0) →
      (cp (i / 16384), RowKind.drow.size * 16384) ∈ σ.live := fun hi ↦ J.chunks _ (hcN hi)
  -- A row's byte, as a number: in its chunk, at its offset.
  have rowNat : ∀ {i} {q : BitVec 64}, i < (C.Q .mul).tpos (C.start .mul) ((C.Q .mul).idx (C.Q .mul).P 0) →
      rowReg .drow cp i q → (cp (i / 16384)).toNat + 24 * (i % 16384) ≤ q.toNat ∧
        q.toNat < (cp (i / 16384)).toNat + 24 * (i % 16384) + 24 ∧ InRange (cp (i / 16384)) Tbl.mul.cb q := by
    intro i q hi hq
    have hw := (hla.2.2 _ (hlive hi)).2.1
    have hin := inBlock_inRange (row_inBlock .drow cp i hw) hw hq
    have hw' : (cp (i / 16384)).toNat + 393216 ≤ 2 ^ 64 := hw
    have hlt : i % 16384 < 16384 := Nat.mod_lt _ (by decide)
    have e : (rowAddr .drow cp i).toNat = (cp (i / 16384)).toNat + 24 * (i % 16384) := by
      simp only [rowAddr, RowKind.size, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hq' : InRange (rowAddr .drow cp i) 24 q := hq
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hq'
    exact ⟨hq'.1, hq'.2, hin⟩
  refine ⟨fun i i' hi hi' hne q hq hq' ↦ ?_, fun i hi j hj hq ↦ ?_⟩
  · obtain ⟨a1, a2, a3⟩ := rowNat hi hq
    obtain ⟨b1, b2, b3⟩ := rowNat hi' hq'
    by_cases hcc : i / 16384 = i' / 16384
    · rw [← hcc] at b1 b2
      have : i % 16384 = i' % 16384 := by omega
      exact hne (by rw [← Nat.div_add_mod i 16384, ← Nat.div_add_mod i' 16384, hcc, this])
    · exact (hA.sep _ (hcN hi) q a3).2 _ (hcN hi') (Ne.symm hcc) b3
  · exact msrc_cell h hT hE (inRange_off0 hj (by decide)) (mul_rowWhere hE hA J hi hq).2

/-- **The `MUL` trampoline's reads are off the rows and the dispatcher's `WORKER_ID`**: a frame word (no cell, a fixed byte, is
`low`) or an `MSrc` byte (`msrc_cell`). -/
theorem mul_readsOff (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l)
    (hD : DstOk (mulCtx C σT d0) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m .mul hv dp cp σ md)
    {q : BitVec 64} (hq : (tLayout .mul C hv dp cp).Reads .drow q) :
    (∀ i, (tLayout .mul C hv dp cp).pos 0 ≤ i → i < (tLayout .mul C hv dp cp).pos (tLayout .mul C hv dp cp).n →
      ¬ rowReg .drow cp i q) ∧ ¬ InRange C.cell 8 q := by
  have hP := h.toAppendCallPre
  refine ⟨fun i h0 hi ↦ (tabCtx rfl hP J).inv.apart q hq i h0 hi, fun hc ↦ ?_⟩
  rcases mul_readsWhere hP hE hD J hq with hf | ⟨-, hm⟩
  · exact (hP.fixed q (.inl (.inr (.inr (.inr (.inl hc)))))).2.2.2.1 (frame_scr' hP hf)
  · exact msrc_cell h hT hE hc hm

/-- **The `MUL` job's claims are confined** to their tasks' rows and the trampoline's reads, none of them the dispatcher's
`WORKER_ID` (`XHead.confinedR` for the `MUL` table). -/
theorem mul_confinedR (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m (mulKr C m) (mulCtx C σT d0) σ hc cp (chunksOf (mulCtx C σT d0).E) (chunksOf (mulCtx C σT d0).E) dJ)
    (hD : DstOk (mulCtx C σT d0) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m .mul hv dp cp σ md) :
    Confined (appendEff .drow cp (C.bytes .mul) (tLayout .mul C hv dp cp).pos (tLayout .mul C hv dp cp).len
        (tLayout .mul C hv dp cp).n)
      (appendW .drow cp (tLayout .mul C hv dp cp).pos (tLayout .mul C hv dp cp).len (tLayout .mul C hv dp cp).n)
      (fun _ ↦ (tLayout .mul C hv dp cp).Reads .drow) C.cell := by
  obtain ⟨c1, c2, c3⟩ := regions_confined
    (((rows_taskRegions (mul_rowsApart h hT hE hA J) (C.bytes .mul)).ranges
      (tabCtx rfl h.toAppendCallPre J).hc.disjoint) (tLayout .mul C hv dp cp).n)
  exact ⟨c1, fun c d d' hdd p hw ↦ c2 c d d' (fun p hp ↦ hdd p (hp.elim False.elim .inr)) p hw,
    fun c i hi ↦ ⟨(c3 c i hi).1, fun hR ↦ (mul_readsOff h hT hE hD J hR).2 (inRange_off0 hi (by decide))⟩⟩

/-- **`hap` for the `MUL` job**: claims on ranges apart do not race (`XHead.hap` for the `MUL` table). -/
theorem mul_hap (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m (mulKr C m) (mulCtx C σT d0) σ hc cp (chunksOf (mulCtx C σT d0).E) (chunksOf (mulCtx C σT d0).E) dJ)
    (hD : DstOk (mulCtx C σT d0) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m .mul hv dp cp σ md) :
    ∀ c c', ClaimOf C.T (tLayout .mul C hv dp cp).n c → ClaimOf C.T (tLayout .mul C hv dp cp).n c' → RangesApart c c' →
      ∀ q, appendW .drow cp (tLayout .mul C hv dp cp).pos (tLayout .mul C hv dp cp).len (tLayout .mul C hv dp cp).n c q →
        ¬ appendW .drow cp (tLayout .mul C hv dp cp).pos (tLayout .mul C hv dp cp).len (tLayout .mul C hv dp cp).n c' q ∧
          ¬ (tLayout .mul C hv dp cp).Reads .drow q := by
  have X := tabCtx rfl h.toAppendCallPre J
  intro c c' _ _ hra q hw
  have ht := (rows_taskRegions (mul_rowsApart h hT hE hA J) (C.bytes .mul)).ranges X.hc.disjoint (tLayout .mul C hv dp cp).n
  obtain ⟨t, h1, h2, htn, hr⟩ := hw
  refine ⟨fun ⟨t', h1', h2', htn', hr'⟩ ↦ ht.disjoint t t' htn htn' (fun e ↦ ?_) q hr hr', fun hR ↦ ?_⟩
  · subst e
    unfold RangesApart at hra
    omega
  · obtain ⟨e, he1, -, hen, hrr⟩ := hr
    exact (mul_readsOff h hT hE hD J hR).1 e ((X.hc.pos_zero_le t).trans he1) hen hrr

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The `MUL` table's dispatch from its opening `o`**, under the pool's contract (`xor_dispatch` for the `MUL` table): with
`MPubAt`'s own job witnesses (`MRaw` at `POOL`'s test `st`), the site is at the wait's end in a state of the wait's invariant, the
wait over, memory as `DrainEnd` says of the view `mview K0 C Sd o` (but for what the pool's threads may write), the workers'
entries as `Woken` says, all from the one dispatch. -/
theorem AtMOpen.dispatch {K0 KT : Nat} (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtMOpen K0 rt S C m o) :
    ∃ (σT : RtState) (d0 : DataMem) (m0 : MachineData) (σL : RtState) (hv : VecHdr) (l : Nat → BitVec 64 × Nat)
      (st : MachineState) (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem),
      MLoopEndAt rt S C m σT d0 m0 σL hv l ∧ MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st ∧
      MRaw rt S C m σT d0 σ hc cp dp dJ st.data ∧
      Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (K0 + mwaitOffset + 18) ∧
        Quiet.Inv (xwaitCtx C.p (mview K0 C Sd o.data)) (K0 + mwaitOffset) mwaitTable s ∧
        (∃ j, Waited (reg (mview K0 C Sd o.data) .rdi) j s.data.dmem) ∧
        (∃ σ'' lines', DrainEnd Sd C.T (appendJob .drow (slot C.F 96) (Tbl.vt .mul) (tLayout .mul C hv dp cp).n) 0
          (appendEff .drow cp (C.bytes .mul) (tLayout .mul C hv dp cp).pos (tLayout .mul C hv dp cp).len
            (tLayout .mul C hv dp cp).n)
          (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l (mview K0 C Sd o.data)
          { mview K0 C Sd o.data with dmem := s.data.dmem } σ'' lines') ∧
        ProverAsm.Runtime.Woken C.T C.wp σ.thr (mview K0 C Sd o.data).dmem s.data.dmem) o := by
  obtain ⟨σT, d0, m0, σL, hv, l, st, mL, hE, hs, hdm, hrspL, hdfL, hpc, h2, x⟩ := ho
  have hT : 2 ≤ C.T := hs.2.2.1
  have hP := h.toAppendCallPre
  -- `MPubAt`'s own job witnesses, once.
  obtain ⟨s, hj, -, -, -, -, -, -, hKs, hSs, -⟩ := hs.2.2.2
  obtain ⟨-, σ, hc, cp, dp, dJ, hA, hD, hKJ, hSJ, hXW, -⟩ := hj
  have r := MPool.raw hP hE hs hA hD hKJ hSJ hXW hKs hSs
  obtain ⟨J, -⟩ := r.jobSt hP hE
  have O := mul_opening (Sw := Sw) h hcode hbud hE hs hdm hrspL hdfL hpc h2 x hA hKJ hSJ hKs hSs
  obtain ⟨J1, J2⟩ := mul_viewJob (dp := dp) h hT hE ((hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT).2) hs hA hD hKJ hSJ hXW hKs hSs
    (mview_mem_facts (Sw := Sw) (Sd := Sd) h hT K0 hs hdm hrspL hdfL x).1
    (mview_agree (Sw := Sw) h hT K0 hs hdm hrspL hdfL x) (mview_regs (C := C) (Sd := Sd) K0 x hdfL).1 O
  refine ⟨σT, d0, m0, σL, hv, l, st, σ, hc, cp, dp, dJ, hE, hs, r, ?_⟩
  refine (ClaimRunIn.dispatch hd (O.dispatchAt h hT)
    (Drow.trampoline_in hpT rt h56 (tLayout .mul C hv dp cp) (Parts.tpos_consecutive (C.Q .mul) (C.start .mul)) (Tbl.vt .mul)
      C.cell)
    (mul_confinedR h hT hE hA hD J) (mul_hap h hT hE hA hD J) J1 J2).mono fun st hst ↦ ?_
  rcases hst with hst | hst
  · exact hst.elim
  · exact hst

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MPool.raw
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.msrc_cell
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_rowsApart
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_readsOff
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_confinedR
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_hap
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtMOpen.dispatch
