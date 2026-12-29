module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.DrowPoolFree
public import ProverX64V3Clmul.Trace.Append.Body.XPoolMul

/-!
# The `MUL` table's pooled path: the `.drow` tables' at `mulDP` (x86-64)

The `MUL` table's names and end statements for what follows and what comes before it.

- `AtMOpen`, `mctx`, `mview`: the opening, its site and `drain`'s call's view (`AtDOpen`, `DrowPool.ctx`, `DrowPool.view` at
  `mulDP`).
- `AtXDropped.free`: the dispatch lock free, `Pool::entry` closed and the result mutex free after the `XOR` table's inline path.
- `xdropped_mulOpen`, `xor_mulOpen`: both ways of the `XOR` table to the `MUL` table's opening (`mul_pool_open`).
- `AtMOpen.openJob`: the opening with its job; `AtMOpen.setReady`: the pooled publication to the `SET` table's entry
  (`AtDOpen.next`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend
open ProverAsm.Runtime.Quiet

@[expose] public section

/-- The `MUL` window's certificate (`DrowPool.cert`). -/
abbrev mcert : Open.Cert := mulDP.cert

/-- The `MUL` window's certificate's state at the read of worker `t + 1`'s flag. -/
abbrev mhead : Open.St := mulDP.head

/-- The callee-saved registers at the `MUL` table's `drain` call. -/
abbrev mfin : Open.Vals := mulDP.fin

/-- The `MUL` table's `drain`'s return. -/
abbrev mwaitOffset : Nat := mulDP.oWait

/-- The checker's states of the `MUL` wait. -/
abbrev mwaitTable : List (Nat × AS) := mulDP.waitTable

section
variable [Host]

/-- **The `MUL` site at the opening, with its slot's value** (`DrowPool.ctx`). -/
abbrev mctx (C : CallG) (Sd : Nat) (o : MachineData) : Open.Ctx := mulDP.ctx C Sd o

/-- **The pool's contract's view of the `MUL` table's `drain` call** (`DrowPool.view`). -/
abbrev mview (K0 : Nat) (C : CallG) (Sd : Nat) (o : MachineData) : MachineData := mulDP.view K0 C Sd o

/-- **At the `MUL` table's opening store** (`movq $0, 256(%r13)`, block 183's directive 8; `AtDOpen`). -/
abbrev AtMOpen (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (o : MachineState) : Prop :=
  AtDOpen mulDP K0 rt S C m o

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}

/-- **The `MUL` table's pooled publication to its opening** (x86-64): `mul_pool_guard`, then the window's head (`wMOpen`,
`openG_post` for `mulLay` and `.mul`) to the opening store (`movq $0, 256(%r13)`, the window's directive 8): the job's words
written for the `MUL` table's task count, `counter` and `exited` `0`, and `Pool::entry` still closed (`EntryClosed` at `m0`, the
`Pool`'s bytes at `MPool` `m0`'s, and the attempt and the guard do not write it). No contract is called. -/
theorem mul_pool_open (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σT : RtState}
    {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
    (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l) (hfree : LockFree C m0.dmem) (hcl : EntryClosed C m0.dmem)
    {st : MachineState} (hs : MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (K0 + b183Offset + 8) ∧
      2 ≤ (C.Q .mul).idx (C.Q .mul).P 0 ∧ ∃ mL : MachineData, mL.dmem = st.data.dmem ∧ reg mL .rsp = C.F ∧
      mL.df = false ∧ reg mL .r15 = BitVec.ofNat 64 ((C.Q .mul).idx (C.Q .mul).P 0) ∧
      OpenG C 24 .mul ((C.Q .mul).idx (C.Q .mul).P 0) mL st'.data) st :=
  drow_pool_open mulDP_ok hcode h hT hE hfree hcl hs

/-- **Between the `XOR` table's inline path and the `MUL` table's start** (`.LBB507_105`, `AtXDropped`), with two threads or
more: the dispatch lock free, `Pool::entry` closed and the result mutex free, as at the entry (`PoolAt`'s lock, mutex and
payload words, `PoolPre.closed`). The `Pool`'s
bytes are the entry's: the head's (`XHead.poolMem`), none of what the inline path writes (`XHead.endW`: they are not `XLoose`),
and kept by the frees (mapped, not the runtime's, off the stack, in no freed block). -/
theorem AtXDropped.free (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {st : MachineState}
    (hs : AtXDropped K0 rt S C m st) : LockFree C st.data.dmem ∧ EntryClosed C st.data.dmem ∧ ResultFree C st.data.dmem := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, m0, d95, stE, σ1, d1, σF, -, r, hk, hm, hx, hdst, htask, -⟩ := hs
  obtain ⟨⟨-, -, -, -, hk2, hs2, -⟩, -⟩ := hx
  have hP := h.toAppendCallPre
  have E := h.entry hT .xor
  have PP := h.pool hT
  obtain ⟨hkE, hsE, hW⟩ := r.endW hP hk hm hk2 hs2
  have hE0 : EntrySince rt S C .xor m σ' m0.dmem :=
    ((EntrySince.of_resize hP r.start r.loop r.rsz).tls hP r.call r.rt2).head hP r.kept r.same r.rs.rt
  have regB : ∀ {b}, b ∈ C.sfBlks → b ∈ C.regs := fun hb ↦
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb))
  have keep : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → st.data.dmem.get? q = m.dmem.get? q := by
    intro q hq
    have hpm : PoolMem C.p C.wp C.T m.dmem q := ⟨hT, .inl hq⟩
    have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := Or.inl (Or.inl hpm)
    have hsh := E.shared.2.2.2.1 q hpb
    have hmq : (m.dmem.get? q).isSome := E.poolBytes_mapped hT hpb
    have hsf : ¬ InRegions C.sfBlks q := fun ⟨b, hb', hin⟩ ↦ hsh.2.2.2 ⟨b, List.mem_append_right _ (regB hb'), hin⟩
    have hb : ¬ InRegions ((C.hc0 .xor).block 24) q := fun ⟨b, hb', hin⟩ ↦
      hsf ⟨b, CallG.mem_sfBlks (CallG.buf_sfBlk hb'), hin⟩
    have notX : ¬ XLoose S C m q := by
      rintro (h1 | h1 | h1 | h1 | h1 | h1)
      · exact hsh.1 h1
      · exact hsh.2.1 h1
      · exact isSome_not_isNone hmq h1
      · exact hsf h1
      · exact (offPool h hT (.inl (CallG.fixed_of (.inr (.inr (.inl h1)))))).1 hpm
      · exact (offPool h hT (.inl (.inl ⟨.xor, .inl h1⟩))).1 hpm
    have eE : stE.data.dmem.get? q = m0.dmem.get? q := hsE q fun hw ↦ notX (hW q hw).1
    have hm0 : (m0.dmem.get? q).isSome := hE0.kept q (fun h' ↦ h'.elim hsh.2.1 hb) hmq
    have hmE : (stE.data.dmem.get? q).isSome := hkE q hm0
    have ho' : ¬ σ'.own q := fun h' ↦ (hE0.own q h').elim hsh.2.1 fun h' ↦ h'.elim (isSome_not_isNone hmq) hb
    have stk : ¬ InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 8) q := fun hs ↦
      hsh.1 (hP.low_scr (inRange_le hs (by omega)))
    have nd : ¬ InRange dp (8 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) q := fun hin ↦
      (r.loop.fresh_entry (r.dst.fresh _ hin)).elim hsh.2.1 fun h' ↦ h'.elim (isSome_not_isNone hmq) hb
    have nt : ¬ InRange hv.ptr (32 * hv.cap.toNat) q := fun hin ↦ by
      have hcap : hv.cap ≠ 0 := fun e ↦ by rw [e] at hin; unfold InRange at hin; simp at hin
      have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
        simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton]
      exact (r.loop.freshT q ⟨_, hmem, hin⟩).elim hsh.2.1 (isSome_not_isNone hmq)
    obtain ⟨e1, m1, o1⟩ : d1.get? q = stE.data.dmem.get? q ∧ (d1.get? q).isSome ∧ ¬ σ1.own q := by
      rcases hdst with ⟨-, rfl, rfl⟩ | ⟨-, x1⟩
      · exact ⟨rfl, hmE, ho'⟩
      · exact x1.keepAt hmE ho' stk nd
    have e2 : st.data.dmem.get? q = d1.get? q := by
      rcases htask with ⟨-, rfl, hd⟩ | ⟨-, x2⟩
      · rw [hd]
      · exact (x2.keepAt m1 o1 stk nt).1
    rw [e2, e1, eE]
    exact r.poolMem h hT q hpm
  obtain ⟨-, -, -, -, hlock, hmu, hpay, -⟩ := PP.pool
  exact ⟨(LockFree.of_five hlock).of_agree fun q hq ↦ keep q
      (BarFix.sub hq (show poolDispatchLock + 5 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)),
    (show EntryClosed C m.dmem from PP.closed).of_agree fun q hq ↦ keep q
      (BarFix.sub hq (show poolEntry + 8 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)),
    (⟨hmu, hpay⟩ : ResultFree C m.dmem).of_agree fun q hq ↦ keep q
      (BarFix.sub hq (show 544 + 16 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))⟩

/-- **The `MUL` table's opening with its job** (`xor_opening`'s for the `MUL` table): from `AtMOpen`, for `MPubAt`'s own job
witnesses (`σ`, `hv`, `cp`, `dp`; `MRaw` at `POOL`'s test) and the loop's lines `l`, the `Opening` at the view
`mview K0 C Sd o`, the job's `JobOk` and its claims' invariant there; and what the release reads at the view: RSP, R13, RBP,
the guard's word, and the bytes it tests (`XVals`) when the result mutex is free at the opening. -/
theorem AtMOpen.openJob {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) (hcode : Placed code K0)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtMOpen K0 rt S C m o) :
    ∃ (σT : RtState) (d0 : DataMem) (m0 : MachineData) (σL : RtState) (hv : VecHdr) (l : Nat → BitVec 64 × Nat)
      (st : MachineState) (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem),
      MLoopEndAt rt S C m σT d0 m0 σL hv l ∧ MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st ∧
      MRaw rt S C m σT d0 σ hc cp dp dJ st.data ∧ Kept st.data.dmem (mview K0 C Sd o.data).dmem ∧
      (∀ q, ¬ InRange C.p ProverAsm.Runtime.poolBytes q → ¬ InRange (C.F - 8#64) 8 q → ¬ InRange (slot C.F 24) 8 q →
        (mview K0 C Sd o.data).dmem.get? q = st.data.dmem.get? q) ∧ PoolWayNew rt C m σ l (mview K0 C Sd o.data).dmem ∧
      rspOf (mview K0 C Sd o.data) = C.F - 8#64 ∧ reg (mview K0 C Sd o.data) .r13 = C.p ∧
      reg (mview K0 C Sd o.data) .rbp = 0 ∧
      WordAt (mview K0 C Sd o.data).dmem (slot C.F 24) 8 (C.p + BitVec.ofNat 64 536).toNat ∧
      (ResultFree C o.data.dmem → XVals C.p (mview K0 C Sd o.data).dmem) ∧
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
  obtain ⟨σT, d0, m0, σL, hv, l, st, σ, hc, cp, dp, dJ, hE, hs, r, rest⟩ :=
    AtDOpen.openJob (Sw := Sw) mulDP_ok h hcode hbud ho
  exact ⟨σT, d0, m0, σL, hv, l, st, σ, hc, cp, dp, dJ, hE, hs, r, rest⟩

/-- **The `XOR` table's inline path to the `MUL` table's opening** (x86-64): from `.LBB507_105` after the inline path
(`AtXDropped`), `append_mulStart_at` and `mul_start_pub` (with `IN_TASK` the `0` the inline path wrote), then from `POOL`'s test
`mul_pool_open` with the dispatch lock free and `Pool::entry` closed there (`AtXDropped.free`): the `MUL` table's opening store
(`AtMOpen`); or the `MUL` inline path, or a stop. -/
theorem xdropped_mulOpen {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S)
    (hmal : MallocSpec rt S) (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) (h : AppendCallSite rt S Sw Sd C m)
    {st : MachineState} (hs : AtXDropped K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun s ↦ Stp s ∨ ∃ (σL σT : RtState) (d0 : DataMem) (hv : VecHdr),
      MLoopEndAt rt S C m σT d0 st.data σL hv C.lines ∧ (MInline K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T s ∨
        AtMOpen K0 rt S C m s ∧ ResultFree C s.data.dmem ∧ WordAt s.data.dmem (C.p + BitVec.ofNat 64 540) 1 0)) st := by
  refine (append_mulStart_at hcode h hs).bind fun s1 ⟨σL, h1, hown⟩ ↦ ?_
  refine (mul_start_pub (Stp := Stp) hcode hgrow hmal hres h h1 hown hs.inTask).bind fun s2 h2 ↦ ?_
  rcases h2 with ⟨σT', d0, hv', hE, h2 | h2⟩ | h2
  · exact .done _ (.inr ⟨σL, σT', d0, hv', hE, .inl h2⟩)
  · have hT : 2 ≤ C.T := h2.2.2.1
    obtain ⟨hlf, hcl, hrf⟩ := AtXDropped.free h hT hs
    exact (mul_pool_open hcode h hT hE hlf hcl h2).mono fun s3 ⟨hpc3, h2', mM, hdm, hsp, hdf, _, w⟩ ↦
      .inr ⟨σL, σT', d0, hv', hE, .inr ⟨⟨σT', d0, _, σL, hv', _, s2, mM, hE, h2, hdm, hsp, hdf, hpc3, h2', w⟩,
        dopen_resultFree (D := mulDT) h hT hE h2 hdm w hrf, dopen_poison (D := mulDT) h hT hE h2 hdm w hlf⟩⟩
  · exact .done _ (.inl h2)

/-- **The pooled `XOR` publication from its opening `o` to the `MUL` table's opening** (x86-64): as `xor_mulPoolWin`, with
`mul_pool_open` from `POOL`'s test: the `MUL` table's opening store (`AtMOpen`: `OpenG`, `Pool::entry` closed, for its task
count); or the `MUL` inline path, or a stop. -/
theorem xor_mulOpen {Stp : MachineState → Prop} [AllocEnds Stp] {K0 KT : Nat} (hd : ClaimDrains rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {dS σT hv dT σ hc cp dp dJ σ' d2} {mL : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL)
    (x : XOpenSt C ((C.Q .xor).idx (C.Q .xor).P 0) mL o.data) :
    Eventually (step1 Host.exe) (fun s ↦ Stp s ∨ ∃ (stD : MachineState) (l2 : Nat → BitVec 64 × Nat) (σL σT : RtState)
      (d0 : DataMem) (hv : VecHdr), MLoopEndAt rt S C m σT d0 stD.data σL hv l2 ∧ LockFree C stD.data.dmem ∧
      EntryClosed C stD.data.dmem ∧ ResultFree C stD.data.dmem ∧ (MInline K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T s ∨
        AtMOpen K0 rt S C m s ∧ ResultFree C s.data.dmem ∧ WordAt s.data.dmem (C.p + BitVec.ofNat 64 540) 1 0)) o := by
  have hT : 2 ≤ C.T := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, hT, -⟩ := ho
    exact hT
  refine (xor_mulStart hd h hfree hcode hpT h56 hbud ho r x).bind fun s1 ⟨stD, l2, σL, h1, hown, hit, hlf, hcl, hrf⟩ ↦ ?_
  refine (mul_start_pub (Stp := Stp) hcode hgrow hmal hres h h1 hown hit).bind fun s2 h2 ↦ ?_
  rcases h2 with ⟨σT', d0, hv', hE, h2 | h2⟩ | h2
  · exact .done _ (.inr ⟨stD, l2, σL, σT', d0, hv', hE, hlf, hcl, hrf, .inl h2⟩)
  · exact (mul_pool_open hcode h hT hE hlf hcl h2).mono fun s3 ⟨hpc3, h2', mM, hdm, hsp, hdf, _, w⟩ ↦
      .inr ⟨stD, l2, σL, σT', d0, hv', hE, hlf, hcl, hrf, .inr ⟨⟨σT', d0, _, σL, hv', _, s2, mM, hE, h2, hdm, hsp, hdf, hpc3,
        h2', w⟩, dopen_resultFree (D := mulDT) h hT hE h2 hdm w hrf, dopen_poison (D := mulDT) h hT hE h2 hdm w hlf⟩⟩
  · exact .done _ (.inl h2)

/-- **The pooled `MUL` publication from its opening `o`, ready for the `SET` table** (x86-64): with the result mutex free and
the dispatch lock's poison byte `0` at the opening, `AtMOpen.dropped` (the one dispatch, the release, the fix-up and the frees)
reaches `.LBB507_213` for the frees' last runtime `σF` and the lines `l2` that the dispatch's `DrainEnd` returns, with `PoolWayNew`
there (`mul_poolWay`), the lines none of the `SET` table's blocks or a later table's nor the parts' (`mul_linesOff`), the
dispatch lock free, `Pool::entry` closed and the result mutex free (`mul_lockOut`), and what the `SET` table's entry takes
(`TabIn .mul`, `mul_tabIn`). -/
theorem AtMOpen.setReady {K0 KT : Nat} (hd : ClaimDrains rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S) (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT)
    (h56 : 56 ≤ Sd) (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtMOpen K0 rt S C m o)
    (hrf : ResultFree C o.data.dmem) (hpz : WordAt o.data.dmem (C.p + BitVec.ofNat 64 540) 1 0) :
    Eventually (step1 Host.exe) (fun stD ↦ ∃ (σF : RtState) (l2 : Nat → BitVec 64 × Nat),
      stD.pc = Host.addrOf (K0 + b260Offset) ∧ reg stD.data .rsp = C.F ∧ stD.data.df = false ∧
      reg stD.data .rbx = C.sf ∧ reg stD.data .r14 = (C.Q .mul).pp ∧ RtAt rt σF stD.data.dmem ∧
      PoolWayNew rt C m σF l2 stD.data.dmem ∧ LinesOff C l2 .set ∧ LockFree C stD.data.dmem ∧
      EntryClosed C stD.data.dmem ∧ ResultFree C stD.data.dmem ∧ TabIn .mul rt S C m σF stD.data.dmem) o := by
  refine (AtDOpen.next (nx := .set) mulDP_ok hd h hfree hcode hpT h56 hbud ho hrf hpz (by decide)).mono
    fun stD ⟨σF, l2, tin, way, pc, rsp, df, rbx, r14⟩ ↦ ?_
  have hT : 2 ≤ C.T := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hs, -⟩ := ho
    exact hs.2.2.1
  obtain ⟨⟨w, hlf, hcl, hrF⟩, hlo⟩ := way hT
  exact ⟨σF, l2, pc, rsp, df, rbx, r14, tin.rs.rt, w, hlo, hlf, hcl, hrF, tin⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_pool_open
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtXDropped.free
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtMOpen.openJob
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xdropped_mulOpen
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xor_mulOpen
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtMOpen.setReady
