import ProverX64V3Clmul.Trace.Append.Body.Whole
import ProverX64V3Clmul.Shim.C12.PublishedOpeningSitesTarget
import ProverAsm.Heavy

/-!
# C12.11: the openings of `RowSet::append`'s five pooled dispatches are reached from its entry

Ten of the clauses of `Deployment.C12.Target.publishedDispatchOpening` (3 to 6 and 18 to 23) take as a premise the state at
the store that opens a dispatch of `RowSet::append`. Here the run from the function's entry reaches each of them: with the
premises of `append_whole_in` at the entry (`Env`), two threads or more, and two tasks or more of that table, the run is at the
opening, or an allocation failed (`Stp`). The tables before it go by either path. No other end: with two tasks the inline path
of the table is refuted from its state.

- `to_xor`, `to_mul`, `to_set`, `to_deref`, `to_jump`, `to_kec`: the openings, with the clauses' premises.
- `xor_clauses`, `drow_clauses`, `set_clauses`, `kec_clauses`: what the clauses say there.
-/

namespace Deployment.C12.Openings.Append

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.RawVec ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul ProverX64V3Clmul.Execute ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Trace.Append ProverX64V3Clmul.Trace.Append.Body
open ProverX64V3Clmul.Execute.RowSetAppend

/-- **The premises of `append_whole_in`** at the entry state `st` of `RowSet::append`: the code placed, the pool's and the
callees' contracts, the call's own facts (`AppendCallSite`), two threads or more. -/
structure Env [Host] (Stp : MachineState → Prop) (rt : Runtime) (S Sw Sd K0 KD KS KT : Nat) (C : CallG) (st : MachineState) :
    Prop where
  code : Placed code K0
  drow : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KD
  srow : Placed ProverX64V3Clmul.Execute.TraceRowsClosure03.code KS
  krow : Placed ProverX64V3Clmul.Execute.TraceRowsClosure02.code KT
  drains : ClaimDrains rt Sd C.cell C.off
  grow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S
  malloc : MallocSpec rt S
  reserve : ReserveStopFor Stp coreReserveSym 24 8 rt S
  tls : TlsGetAddrSpec rt S C.tbk
  plt : PltJmp "__tls_get_addr"
  free : FreeSpec rt S
  room : 56 ≤ Sd
  budget : rt.budget ≤ Sd + drainFrame
  call : AppendCallSite rt S Sw Sd C st.data
  pc : st.pc = Kraken.label! rowSetAppendSym
  two : 2 ≤ C.T

section
variable [Host] {Stp : MachineState → Prop} [AllocEnds Stp] {rt : Runtime} {S Sw Sd K0 KD KS KT : Nat} {C : CallG}
  {st : MachineState}

/-- The pool's lock free, its entry closed and its result mutex free. -/
abbrev Rest (C : CallG) (d : DataMem) : Prop := LockFree C d ∧ EntryClosed C d ∧ ResultFree C d

/-- From the entry to the `XOR` table's `POOL` test or its inline path. -/
theorem to_xhead (e : Env Stp rt S Sw Sd K0 KD KS KT C st) :
    Eventually (step1 Host.exe) (fun s ↦ Stp s ∨ AtXPool K0 rt S C st.data s ∨ AtXInline rt S C st.data s) st := by
  have hP := e.call.toAppendCallPre
  refine (append_start e.code hP e.pc).bind fun s1 h1 ↦ ?_
  refine (append_tasks (Stp := Stp) e.code e.grow hP h1).bind fun s2 h2 ↦ ?_
  rcases h2 with h2 | h2
  swap
  · exact .done _ (.inl h2)
  refine (append_resize (Stp := Stp) e.code e.malloc e.reserve hP h2).bind fun s3 h3 ↦ ?_
  rcases h3 with h3 | h3
  swap
  · exact .done _ (.inl h3)
  refine (append_copy (Stp := Stp) e.code e.malloc hP h3).bind fun s4 h4 ↦ ?_
  rcases h4 with h4 | h4
  swap
  · exact .done _ (.inl h4)
  exact (append_tls e.code e.tls e.plt hP h4).bind fun s5 h5 ↦ (append_xhead e.code hP h5).mono fun _ h ↦ .inr h

omit [AllocEnds Stp] in
/-- From the `XOR` table's `POOL` test to its opening. -/
theorem xpool_open (e : Env Stp rt S Sw Sd K0 KD KS KT C st) {s : MachineState} (h : AtXPool K0 rt S C st.data s) :
    Eventually (step1 Host.exe) (AtXOpen K0 rt S C st.data) s :=
  (append_xpool e.code e.call.toAppendCallPre h).bind fun _ h7 ↦ (append_xlock e.code e.call h7).bind fun _ h8 ↦
    (append_xguard e.code e.call h8).bind fun _ h9 ↦ append_xopen e.code e.call h9

/-- **The `XOR` table's opening is reached** from the entry of `RowSet::append`, with two tasks or more. -/
theorem to_xor (e : Env Stp rt S Sw Sd K0 KD KS KT C st) (hn : 2 ≤ (C.Q .xor).idx (C.Q .xor).P 0) :
    Eventually (step1 Host.exe) (fun o ↦ Stp o ∨ AtXOpen K0 rt S C st.data o) st := by
  refine (to_xhead e).bind fun s h ↦ ?_
  rcases h with h | h | ⟨_, _, _, _, _, _, _, _, _, _, _, -, h, -⟩
  · exact .done _ (.inl h)
  · exact (xpool_open e h).mono fun _ h ↦ .inr h
  · have := e.two
    omega

/-- With two tasks or more, a table's job is not at its inline path. -/
theorem no_inline {D : DrowTab} {σT : RtState} {d0 : DataMem} {m m0 : MachineData} {σL : RtState} {hv : VecHdr}
    {l : Nat → BitVec 64 × Nat} (hT : 2 ≤ C.T) (hF : FrameFit S C.F) (hn : 2 ≤ (C.Q D.t).idx (C.Q D.t).P 0)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l) {lI : Kraken.Label} {k : Nat} {s : MachineState}
    (h : TabInline lI k rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T s) : False := by
  obtain ⟨-, h1, hp⟩ := h
  have hr := TLoopEndAt.pubR15 hE hp hF
  have hle := hE.2.1
  have := hv.cap.isLt
  rw [hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
  omega

/-- From the entry to the `MUL` table's opening or its inline path, its tasks' loop done. -/
theorem to_mul (e : Env Stp rt S Sw Sd K0 KD KS KT C st) (hn : 2 ≤ (C.Q .mul).idx (C.Q .mul).P 0) :
    Eventually (step1 Host.exe) (fun o ↦ Stp o ∨ AtMOpen K0 rt S C st.data o) st := by
  have hF := e.call.toAppendCallPre.frameFit
  refine (to_xhead e).bind fun s h ↦ ?_
  rcases h with h | h | h
  · exact .done _ (.inl h)
  · refine (xpool_open e h).bind fun o ho ↦ ?_
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -, r, x⟩ := id ho
    refine (xor_mulOpen (Stp := Stp) e.drains e.call e.free e.grow e.malloc e.reserve e.code e.drow e.room e.budget ho r x).mono
      fun s h ↦ h.imp_right fun ⟨_, _, _, _, _, _, hE, _, _, _, h⟩ ↦ ?_
    exact h.elim (fun h ↦ (no_inline (D := mulDT) e.two hF hn hE h).elim) (·.1)
  · refine (xinline_dropped e.code e.free e.call h).bind fun _ h ↦
      (xdropped_mulOpen (Stp := Stp) e.code e.grow e.malloc e.reserve e.call h).mono
        fun s h ↦ h.imp_right fun ⟨_, _, _, _, hE, h⟩ ↦ ?_
    exact h.elim (fun h ↦ (no_inline (D := mulDT) e.two hF hn hE h).elim) (·.1)

/-- From the entry to the start of the `SET` table's tasks' loop. -/
theorem to_setStart (e : Env Stp rt S Sw Sd K0 KD KS KT C st) :
    Eventually (step1 Host.exe) (fun s ↦ Stp s ∨ ∃ (stD : MachineState) (σL : RtState) (l : Nat → BitVec 64 × Nat),
      SetStartAt K0 rt S C st.data stD.data σL l s ∧ (2 ≤ C.T → Rest C stD.data.dmem)) st := by
  refine (to_xhead e).bind fun s h ↦ ?_
  rcases h with h | h | h
  · exact .done _ (.inl h)
  · refine (xpool_open e h).bind fun o ho ↦ ?_
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -, r, x⟩ := id ho
    exact xor_setStart (Stp := Stp) e.drains e.call e.free e.grow e.malloc e.reserve e.code e.drow e.room e.budget ho r x
  · exact (xinline_dropped e.code e.free e.call h).bind fun _ h ↦
      xdropped_setStart (Stp := Stp) e.drains e.call e.free e.grow e.malloc e.reserve e.code e.drow e.room e.budget h

/-- The `SET` table's count at its inline path is the tasks' count (`SPool.count`'s, at the other branch). -/
theorem set_count {m : MachineData} (h : AppendCallSite rt S Sw Sd C m) {σT σ : RtState} {dT : DataMem} {k : Nat}
    (hwn : WordAt dT (slot C.F 72) 8 k) {K : BitVec 64 → Prop} {s : MachineState}
    (hs : SPubAt (K0 + b271Offset) rt S m K (tblCtx C .set σT dT) σ s) {n : Nat} (hn : WordAt s.data.dmem (slot C.F 24) 8 n) :
    n = k := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  obtain ⟨s', r15, hj, -, -, -, -, -, -, -, hso, -⟩ := hs
  obtain ⟨-, hc, cp, dp, dJ, ha, -, -, -, -, ⟨n', hn', hv'⟩, -⟩ := hj
  have hfr : ∀ i < 8, InRange C.F 168 (slot C.F 72 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := hF.hi
    unfold slot InRange
    bv_omega
  have hk : WordAt dJ (slot C.F 72) 8 k := hwn.of_agree fun i hi ↦ ha.frame _ (hfr i hi)
  have hit : ∀ i < 8, ¬ InRange C.it 1 (slot C.F 24 + BitVec.ofNat 64 i) := fun i hi hi' ↦
    (hP.fixed _ (.inl (CallG.fixed_of (.inr (.inr (.inl hi')))))).2.2.2.1
      (hP.low_scr (slot_range_low hF (by omega) (inRange_ofLt hi)))
  have e : n = n' := by
    rw [← hn.2, ← hn'.2]
    exact wordOf_congr fun i hi ↦ hso _ (hit i hi)
  exact e.trans (hv' k hk)

/-- **The `SET` table's opening is reached** from the entry of `RowSet::append`, with two tasks or more. -/
theorem to_set (e : Env Stp rt S Sw Sd K0 KD KS KT C st) (hn : 2 ≤ (C.Q .set).idx (C.Q .set).P 0) :
    Eventually (step1 Host.exe) (fun o ↦ Stp o ∨ AtSOpen K0 rt S C st.data o) st := by
  refine (to_setStart e).bind fun s h ↦ ?_
  rcases h with h | ⟨_, _, _, h, hfr⟩
  · exact .done _ (.inl h)
  refine (set_start_pub (Stp := Stp) e.code e.grow e.malloc e.reserve e.call h hfr).bind fun s1 h1 ↦ ?_
  rcases h1 with ⟨σT, d0, hv, σ, hE, h1 | h1, hw⟩ | h1
  · obtain ⟨-, h2, hp⟩ := h1
    rcases h2 with ⟨n, hw, h2⟩ | h2
    · have := set_count e.call hE.2.2.2.1 hp hw
      omega
    · exact absurd e.two (by omega)
  · exact (set_atOpen e.code e.call hE h1 (hw e.two)).mono fun _ h ↦ .inr h
  · exact .done _ (.inl h1)

/-- A `.drow` table after the `SET` table, from its start to its opening, with two tasks or more. -/
theorem next_open (e : Env Stp rt S Sw Sd K0 KD KS KT C st) {D : DrowTab} {P : DrowPool D} (hX : P.Ok)
    (hn : 2 ≤ (C.Q D.t).idx (C.Q D.t).P 0) {tb : Tbl} (htb : D.t.idx = tb.idx + 1) {s : MachineState} {σF : RtState}
    {l : Nat → BitVec 64 × Nat} (hs : NextAt tb D.t (K0 + D.oT) rt S C st.data σF l s) :
    Eventually (step1 Host.exe) (fun o ↦ Stp o ∨ AtDOpen P K0 rt S C st.data o) s := by
  have w := (hs.way e.two).1
  refine (hX.tab.pub_at (Stp := Stp) e.code e.grow e.malloc e.reserve e.call htb hs).bind fun s1 h1 ↦ ?_
  rcases h1 with ⟨σT, d0, hv, hE, h1 | h1⟩ | h1
  · exact (no_inline e.two e.call.toAppendCallPre.frameFit hn hE h1).elim
  · exact (drow_pool_open hX e.code e.call e.two hE w.free w.closed h1).mono
      fun o ⟨hpc, h2, mL, hdm, hsp, hdf, _, w⟩ ↦
        .inr ⟨σT, d0, _, σF, hv, l, s1, mL, hE, h1, hdm, hsp, hdf, hpc, h2, w⟩
  · exact .done _ (.inl h1)

/-- From the entry to the `DEREF` table's start. -/
theorem to_derefStart (e : Env Stp rt S Sw Sd K0 KD KS KT C st) :
    Eventually (step1 Host.exe) (fun s ↦ Stp s ∨ ∃ (σF : RtState) (l : Nat → BitVec 64 × Nat),
      NextAt .set .deref (K0 + b391Offset) rt S C st.data σF l s) st := by
  refine (to_setStart e).bind fun s h ↦ ?_
  rcases h with h | ⟨_, _, _, h, hfr⟩
  · exact .done _ (.inl h)
  exact set_start_next (Stp := Stp) e.drains e.call e.free e.grow e.malloc e.reserve e.code e.srow e.room e.budget h hfr

/-- **The `DEREF` table's opening is reached** from the entry of `RowSet::append`, with two tasks or more. -/
theorem to_deref (e : Env Stp rt S Sw Sd K0 KD KS KT C st) (hn : 2 ≤ (C.Q .deref).idx (C.Q .deref).P 0) :
    Eventually (step1 Host.exe) (fun o ↦ Stp o ∨ AtDOpen derefDP K0 rt S C st.data o) st := by
  refine (to_derefStart e).bind fun s h ↦ ?_
  rcases h with h | ⟨_, _, h⟩
  · exact .done _ (.inl h)
  · exact next_open e derefDP_ok hn rfl h

/-- From the entry to the `JUMP` table's start. -/
theorem to_jumpStart (e : Env Stp rt S Sw Sd K0 KD KS KT C st) :
    Eventually (step1 Host.exe) (fun s ↦ Stp s ∨ ∃ (σF : RtState) (l : Nat → BitVec 64 × Nat),
      NextAt .deref .jump (K0 + b521Offset) rt S C st.data σF l s) st := by
  refine (to_derefStart e).bind fun s h ↦ ?_
  rcases h with h | ⟨_, _, h⟩
  · exact .done _ (.inl h)
  · exact deref_next (Stp := Stp) e.drains e.call e.free e.grow e.malloc e.reserve e.code e.drow e.room e.budget h

/-- **The `JUMP` table's opening is reached** from the entry of `RowSet::append`, with two tasks or more. -/
theorem to_jump (e : Env Stp rt S Sw Sd K0 KD KS KT C st) (hn : 2 ≤ (C.Q .jump).idx (C.Q .jump).P 0) :
    Eventually (step1 Host.exe) (fun o ↦ Stp o ∨ AtDOpen jumpDP K0 rt S C st.data o) st := by
  refine (to_jumpStart e).bind fun s h ↦ ?_
  rcases h with h | ⟨_, _, h⟩
  · exact .done _ (.inl h)
  · exact next_open e jumpDP_ok hn rfl h

/-- **The `KECCAK` table's opening is reached** from the entry of `RowSet::append`, with two tasks or more; the counter has
room for them. -/
theorem to_kec (e : Env Stp rt S Sw Sd K0 KD KS KT C st) (hn : 2 ≤ (C.Q .kec).idx (C.Q .kec).P 0) :
    Eventually (step1 Host.exe) (fun o ↦ Stp o ∨ ∃ σ l s mL,
      kecSite.At K0 rt S C st.data σ l s mL ((C.Q .kec).idx (C.Q .kec).P 0) o ∧
        CounterRoom C.T ((C.Q .kec).idx (C.Q .kec).P 0) 0) st := by
  have h := e.call
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  refine (to_jumpStart e).bind fun s h0 ↦ ?_
  rcases h0 with h0 | ⟨_, _, h0⟩
  · exact .done _ (.inl h0)
  refine (jump_next (Stp := Stp) e.drains h e.free e.grow e.malloc e.reserve e.code e.drow e.room e.budget h0).bind
    fun s0 h0 ↦ ?_
  rcases h0 with h0 | ⟨_, l, hs⟩
  · exact .done _ (.inl h0)
  refine (kec_next_tasks (Stp := Stp) e.code e.grow h hs).bind fun s1 h1 ↦ ?_
  rcases h1 with h1 | h1
  swap
  · exact .done _ (.inl h1)
  obtain ⟨σT, hv, hl, hfr, hdone, hev⟩ := kec_end_pub (Stp := Stp) e.code e.malloc e.reserve h h1
  have hE := h1.loopOf hl hfr hdone
  have hw0 := h1.2.2.2.2.2.2
  refine hev.bind fun s2 h2 ↦ ?_
  rcases h2 with ⟨σ, hc, cp, dp, dJ, r, hrsp, hdf, -, hway, hcut⟩ | h2
  swap
  · exact .done _ (.inl h2)
  rcases hcut with ⟨hpc, -, hT⟩ | ⟨-, h2⟩
  · have wf := job_poolFree h hT hE.jobLoop (fun _ ↦ cJobW_low hF (by omega)) r.toJobMem (hw0 hT).1 (hway hT)
    exact (kec_open e.code h hT wf (fun q hq ↦ (r.a.rs.lowOk q hq).2.1) r.n hpc hrsp hdf).mono
      fun o ⟨mL, ho⟩ ↦ .inr ⟨σ, l, s2, mL, ho, job_room h hT hE.jobLoop hE.2.1⟩
  · exact absurd e.two (by omega)

end

#guard_axioms to_xor
#guard_axioms to_mul
#guard_axioms to_set
#guard_axioms to_deref
#guard_axioms to_jump
#guard_axioms to_kec

end Deployment.C12.Openings.Append
