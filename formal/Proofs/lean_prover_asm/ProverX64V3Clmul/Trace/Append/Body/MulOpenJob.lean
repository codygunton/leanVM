module

public import ProverX64V3Clmul.Trace.Append.Body.MulOpening
public import ProverX64V3Clmul.Trace.Append.Body.MulViewJob

/-!
# The `MUL` table's opening with its job, from both ways to it (x86-64)

`AtMOpen.openJob`: from the `MUL` table's opening `o` (`AtMOpen`), with `MPubAt`'s own job witnesses destructured once (the
runtime `σ`, the chunks `cp`, `dst` at `dp`), the `Opening` at the view `mview K0 C Sd o` (`mul_opening`) and the job's `JobOk`
and invariant there (`mul_viewJob`), for the tasks' loop's lines `l` (off the `MUL` table's and the parts' blocks, `LinesOff`).
`mview_agree`: the view's memory against `POOL`'s test, off the `Pool` and the frame's stack, or on the job's words.

Both ways to the opening end in `AtMOpen`: the pooled `XOR` publication (`xor_mulOpen`) and its inline path (`xdropped_mulOpen`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The `MUL` view's memory is `POOL`'s test's** off the `Pool`'s memory and the frame's stack, and on the job's words from
`F + 56` to `F + 152` (`mul_viewJob`'s `hag`). -/
theorem mview_agree (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (K0 : Nat) {σT : RtState} {d0 : DataMem}
    {st : MachineState} (hs : MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st) {n : Nat} {mL : MachineData}
    {o : MachineState} (hd : mL.dmem = st.data.dmem) (hrspL : reg mL .rsp = C.F) (hdfL : mL.df = false)
    (x : OpenG C 24 .mul n mL o.data) :
    ∀ q, ¬ PoolMem C.p C.wp C.T m.dmem q → (¬ low C.F S q ∨ InRange (slot C.F 56) 96 q) →
      (mview K0 C Sd o.data).dmem.get? q = st.data.dmem.get? q := by
  have hF : FrameFit S C.F := h.toAppendCallPre.frameFit
  have hjob := (mview_mem_facts (Sw := Sw) (Sd := Sd) h hT K0 hs hd hrspL hdfL x).2.2.2.2.2
  intro q hpm hq
  rcases hq with hl | hq
  · have hw : ¬ WinW C.p q := fun hw ↦ hpm ⟨hT, .inl (WinW.pool hw).1⟩
    rw [mview_mem, Open.put_off fun hr ↦ hl (low_of_frame hF (by unfold InRange at *; omega))]
    show (Open.put (Open.put o.data.dmem _ _ 8) C.p _ 8).get? q = _
    rw [Open.put_off fun h1 ↦ hw (.inl h1), Open.put_off fun h0 ↦ hw (.inr (.inr (.inl h0)))]
    refine (x.same q fun hx ↦ ?_).trans (by rw [hd])
    rcases hx with hx | hx | hx
    · exact hpm ⟨hT, .inl (xlockIn hx)⟩
    · exact hl (slot_range_low hF (by omega) hx)
    · exact hw hx.win
  · exact hjob q hq

/-- **The `MUL` table's opening with its job** (`xor_opening`'s for the `MUL` table): from `AtMOpen`, for `MPubAt`'s own job
witnesses (`σ`, `hv`, `cp`, `dp`; `MRaw` at `POOL`'s test) and the loop's lines `l`, the `Opening` at the view
`mview K0 C Sd o`, the job's `JobOk` and its claims' invariant there. -/
theorem AtMOpen.openJob {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) (hcode : Placed code K0)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtMOpen K0 rt S C m o) :
    ∃ (σT : RtState) (d0 : DataMem) (m0 : MachineData) (σL : RtState) (hv : VecHdr) (l : Nat → BitVec 64 × Nat)
      (st : MachineState) (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem),
      MLoopEndAt rt S C m σT d0 m0 σL hv l ∧ MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st ∧
      MRaw rt S C m σT d0 σ hc cp dp dJ st.data ∧
      Opening rt S Sd C .mul (slot C.F 96) (tLayout .mul C hv dp cp).n m σ l o (mview K0 C Sd o.data)
        (xwaitCtx C.p (mview K0 C Sd o.data)).Slot (fun _ ↦ False) (Host.addrOf (K0 + mwaitOffset + 18))
        (fun st ↦ ∃ r, Open.Pos ((mctx C Sd o.data).seen mfin (Host.addrOf (K0 + mcert.call + 1)) o.data) mfin code K0 mhead
          60 r st)
        (Quiet.Inv (xwaitCtx C.p (mview K0 C Sd o.data)) (K0 + mwaitOffset) mwaitTable) (fun _ ↦ False) ∧
      (∀ stk mem, JobOk (dispOf rt Sd C.T C.tbs C.off (appendJob .drow (slot C.F 96) (Tbl.vt .mul) (tLayout .mul C hv dp cp).n)
        C.cell σ l 0 (mview K0 C Sd o.data) (xwaitCtx C.p (mview K0 C Sd o.data)).Slot (fun _ ↦ False) (fun _ ↦ False) stk mem)
        ((tLayout .mul C hv dp cp).J .drow) (fun _ ↦ (tLayout .mul C hv dp cp).Reads .drow)
        (appendW .drow cp (tLayout .mul C hv dp cp).pos (tLayout .mul C hv dp cp).len (tLayout .mul C hv dp cp).n)) ∧
      ∀ c d, ClaimOf C.T (tLayout .mul C hv dp cp).n c →
        (∀ q, (tLayout .mul C hv dp cp).Reads .drow q ∨
          appendW .drow cp (tLayout .mul C hv dp cp).pos (tLayout .mul C hv dp cp).len (tLayout .mul C hv dp cp).n c q →
            d.get? q = (mview K0 C Sd o.data).dmem.get? q) →
        (∀ q, (tLayout .mul C hv dp cp).J .drow q → (d.get? q).isSome) → AppendInv .drow (tLayout .mul C hv dp cp) d := by
  obtain ⟨σT, d0, m0, σL, hv, l, st, mL, hE, hs, hd, hrspL, hdfL, hpc, h2, x⟩ := ho
  have hT : 2 ≤ C.T := hs.2.2.1
  -- `MPubAt`'s own job witnesses, once.
  obtain ⟨s, hj, -, -, -, -, -, -, hKs, hSs, -⟩ := hs.2.2.2
  obtain ⟨-, σ, hc, cp, dp, dJ, hA, hD, hKJ, hSJ, hXW, -⟩ := hj
  have r := MPool.raw h.toAppendCallPre hE hs hA hD hKJ hSJ hXW hKs hSs
  have O := mul_opening (Sw := Sw) h hcode hbud hE hs hd hrspL hdfL hpc h2 x hA hKJ hSJ hKs hSs
  have hK := (mview_mem_facts (Sw := Sw) (Sd := Sd) h hT K0 hs hd hrspL hdfL x).1
  have hrsp := (mview_regs (C := C) (Sd := Sd) K0 x hdfL).1
  have J := mul_viewJob (dp := dp) h hT hE ((hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT).2) hs hA hD hKJ hSJ hXW hKs hSs hK
    (mview_agree (Sw := Sw) h hT K0 hs hd hrspL hdfL x) hrsp O
  exact ⟨σT, d0, m0, σL, hv, l, st, σ, hc, cp, dp, dJ, hE, hs, r, O, J⟩

end


section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}

/-- **The `XOR` table's inline path to the `MUL` table's opening** (x86-64): from `.LBB507_105` after the inline path
(`AtXDropped`), `append_mulStart_at` and `mul_start_pub` (with `IN_TASK` the `0` the inline path wrote), then from `POOL`'s test
`mul_pool_open` with the dispatch lock free and `Pool::entry` closed there (`AtXDropped.free`): the `MUL` table's opening store
(`AtMOpen`); or the `MUL` inline path, or a stop. -/
theorem xdropped_mulOpen (hcode : Placed code K0) (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S)
    (hmal : MallocSpec rt S) (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (h : AppendCallSite rt S Sw Sd C m)
    {st : MachineState} (hs : AtXDropped K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun s ↦ AtStop s ∨ ∃ (σL σT : RtState) (d0 : DataMem) (hv : VecHdr),
      MLoopEndAt rt S C m σT d0 st.data σL hv C.lines ∧ (MInline K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T s ∨
        AtMOpen K0 rt S C m s)) st := by
  refine (append_mulStart_at hcode h hs).bind fun s1 ⟨σL, h1, hown⟩ ↦ ?_
  refine (mul_start_pub hcode hgrow hmal hres h h1 hown hs.inTask).bind fun s2 h2 ↦ ?_
  rcases h2 with ⟨σT', d0, hv', hE, h2 | h2⟩ | h2
  · exact .done _ (.inr ⟨σL, σT', d0, hv', hE, .inl h2⟩)
  · have hT : 2 ≤ C.T := h2.2.2.1
    obtain ⟨hlf, hcl⟩ := AtXDropped.free h hT hs
    exact (mul_pool_open hcode h hT hE hlf hcl h2).mono fun s3 ⟨hpc3, h2', mM, hdm, hsp, hdf, _, w⟩ ↦
      .inr ⟨σL, σT', d0, hv', hE, .inr ⟨σT', d0, _, σL, hv', _, s2, mM, hE, h2, hdm, hsp, hdf, hpc3, h2', w⟩⟩
  · exact .done _ (.inl h2)

/-- **The pooled `XOR` publication from its opening `o` to the `MUL` table's opening** (x86-64): as `xor_mulPoolWin`, with
`mul_pool_open` from `POOL`'s test: the `MUL` table's opening store (`AtMOpen`: `OpenG`, `Pool::entry` closed, for its task
count); or the `MUL` inline path, or a stop. -/
theorem xor_mulOpen {K0 KT : Nat} (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S) (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {dS σT hv dT σ hc cp dp dJ σ' d2} {mL : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL)
    (x : XOpenSt C ((C.Q .xor).idx (C.Q .xor).P 0) mL o.data) :
    Eventually (step1 Host.exe) (fun s ↦ AtStop s ∨ ∃ (stD : MachineState) (l2 : Nat → BitVec 64 × Nat) (σL σT : RtState)
      (d0 : DataMem) (hv : VecHdr), MLoopEndAt rt S C m σT d0 stD.data σL hv l2 ∧ LockFree C stD.data.dmem ∧
      EntryClosed C stD.data.dmem ∧ (MInline K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T s ∨
        AtMOpen K0 rt S C m s)) o := by
  have hT : 2 ≤ C.T := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, hT, -⟩ := ho
    exact hT
  refine (xor_mulStart hd h hfree hcode hpT h56 hbud ho r x).bind fun s1 ⟨stD, l2, σL, h1, hown, hit, hlf, hcl⟩ ↦ ?_
  refine (mul_start_pub hcode hgrow hmal hres h h1 hown hit).bind fun s2 h2 ↦ ?_
  rcases h2 with ⟨σT', d0, hv', hE, h2 | h2⟩ | h2
  · exact .done _ (.inr ⟨stD, l2, σL, σT', d0, hv', hE, hlf, hcl, .inl h2⟩)
  · exact (mul_pool_open hcode h hT hE hlf hcl h2).mono fun s3 ⟨hpc3, h2', mM, hdm, hsp, hdf, _, w⟩ ↦
      .inr ⟨stD, l2, σL, σT', d0, hv', hE, hlf, hcl, .inr ⟨σT', d0, _, σL, hv', _, s2, mM, hE, h2, hdm, hsp, hdf, hpc3, h2', w⟩⟩
  · exact .done _ (.inl h2)

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mview_agree
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtMOpen.openJob
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xdropped_mulOpen
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xor_mulOpen
