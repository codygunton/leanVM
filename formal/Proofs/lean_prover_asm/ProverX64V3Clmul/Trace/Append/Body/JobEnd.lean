module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.JobHead
public import ProverX64V3Clmul.Trace.Append.Body.JobMem
public import ProverX64V3Clmul.Trace.Append.Body.TabEntry

/-!
# From a table's tasks' end to its `IN_TASK` test and beyond, the task count in the frame (x86-64)

`count_end_pub`: from the tasks' loop's end of a table `t` (`TabEndAt`), given its code's resize, copy and job's head (`CountAt`) and
its `IN_TASK` test's leaves (`PubCheck`), `RowSet::append` reaches the table's inline path (fewer than two tasks or threads) or
`POOL`'s test, with the job there (`JobMem`), the task count at `F + o`, and with two threads or more the pool between two
dispatches (`PoolWayNew`) at the job's runtime; or a stop. `TOPOLOGY`'s bytes are among those the resize keeps.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- **At a table's `IN_TASK` test, the task count at `F + o`** (`job_head`'s end, at the address `kP`): the job at its memory `dJ`;
from there only `cJobW o` (or the call's stack) changed; the job's words; the count, `dJ`'s word at `F + 72`; `ri` the frame's word
at `F + 8`. -/
def CountAt (kP o : Nat) (ri : Reg64) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf kP ∧ ∃ σ hc cp dp, ∃ dJ : DataMem,
    AState rt S m0 K X σ hc cp (chunksOf X.E) (chunksOf X.E) dJ ∧ DstOk X σ hc cp dp dJ ∧
    Kept dJ st.data.dmem ∧ SameOutside dJ st.data.dmem (fun q ↦ cJobW o X.F q ∨ callSt X.F S q) ∧
    XWords X.F (chunksOf X.E) dp st.data.dmem ∧
    (∃ n, WordAt st.data.dmem (slot X.F o) 8 n ∧ ∀ v, WordAt dJ (slot X.F 72) 8 v → n = v) ∧
    reg st.data .rsp = X.F ∧ st.data.df = false ∧ reg st.data ri = X.tls

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **From a table's tasks' end to its `IN_TASK` test and beyond** (x86-64): see the head. `hjob`: the code from the resize's start
`k` to `IN_TASK`'s test at `kQ + i`; `hw`, `hl`: the test's walk and its leaves' check. -/
theorem count_end_pub {Stp : MachineState → Prop} [AllocEnds Stp] (h : AppendCallSite rt S Sw Sd C m) {t : Tbl} {T : Tab} (hH : t.H = T.H) (hcb : t.cb = T.cb) {kT k : Nat}
    (hlab : Host.addrOf (kT + t.iEnd) = Host.addrOf (k + 0)) {o i j kQ : Nat} (ho : o + 8 ≤ 168) {ri : Reg64}
    (hjob : ∀ {X : RCtx} {st : MachineState}, RHyp S X.F (tabKr t C m) X.hb → RFacts T X →
      RInit rt S m (tabKr t C m) X X.d0 → RStart k X st →
      Eventually (step1 Host.exe) (fun st' ↦ CountAt (kQ + i) o ri rt S m (tabKr t C m) X st' ∨ Stp st') st)
    {seg : List Directive} (hp : Placed seg kQ) {cuts : List Nat} {Ls : List Leaf}
    (hw : run seg (jumpTable seg) cuts i (pubSR ri) = some Ls) {rs : List Reg64} {lI : Label}
    (hl : ∀ lf ∈ Ls, PubCheck ri rs o lI j lf) {m0 : MachineData} {σL : RtState} {l : Nat → BitVec 64 × Nat}
    {st : MachineState} (hE : TabEndAt t kT rt S C m m0 σL l st) :
    ∃ σT hv, LoopRt rt S m0 σL m0.dmem C.F (PartsBytes t.H (C.Q t)) (fun _ ↦ False) [] σT hv st.data.dmem ∧
      TFrame t (C.Q t) C.F C.it C.sf hv ((C.Q t).idx (C.Q t).P 0) (C.start t + (C.Q t).rowsBefore (C.Q t).P 0) st.data ∧
      DoneAt st.data.dmem hv.ptr (C.Q t) (C.start t) (C.Q t).P 0 ∧
      Eventually (step1 Host.exe) (fun st' ↦ (∃ σ hc cp dp dJ,
        JobMem t (tabKr t C m) (cJobW o C.F) rt S C m σT st.data.dmem σ hc cp dp dJ st'.data ∧
        WordAt st'.data.dmem (slot C.F o) 8 ((C.Q t).idx (C.Q t).P 0) ∧ reg st'.data .rsp = C.F ∧ st'.data.df = false ∧
        ¬ σ.own C.it ∧ (2 ≤ C.T → PoolWayNew rt C m σ l st'.data.dmem) ∧
        ((st'.pc = Host.addrOf (kQ + j) ∧ 2 ≤ (C.Q t).idx (C.Q t).P 0 ∧ 2 ≤ C.T) ∨
          (st'.pc = Kraken.label! lI ∧ ((C.Q t).idx (C.Q t).P 0 < 2 ∨ C.T < 2)))) ∨ Stp st') st := by
  have hP := h.toAppendCallPre
  have hA := append_call_pre hP
  have hF : FrameFit S C.F := hP.frameFit
  obtain ⟨-, hT, hhdr, hit0, hown, g, hw0⟩ := hE
  obtain ⟨σT, hv, hst, hy, hx, hi, hlr, hfr, hdone⟩ := tab_rstart hH hcb hlab hP hT hhdr g
  refine ⟨σT, hv, hlr, hfr, hdone, ?_⟩
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have hfx := hP.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))
  have hitLow : ¬ low C.F S C.it := hP.itLow
  have hmap0 : (m0.dmem.get? C.it).isSome := by
    have := hit0.1 0 (by decide)
    rwa [add_ofNat_zero] at this
  have hdr32 : ∀ {q}, hdr (C.sf + BitVec.ofNat 64 t.H) q → C.Hdr t q := fun {q} hq ↦ show InRange _ 32 q by
    have hw : InRange _ 24 q := hq
    unfold InRange at hw ⊢
    exact Nat.lt_trans hw (by decide)
  have hnotHdr : ¬ hdr (tblCtx C t σT st.data.dmem).hb C.it := fun hh ↦
    (hP.hdrApart t C.it (hdr32 hh)).2.2.1 hii
  -- `IN_TASK` at the tasks' end: as at the loop's start; not fresh for the resize.
  have hit2 : WordAt st.data.dmem C.it 1 0 := hit0.of_agree fun i hi' ↦ by
    obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero]
    exact hlr.same _ fun h' ↦ h'.elim hitLow fun h' ↦ h'.elim hown (isSome_not_isNone hmap0)
  have hnotFresh : ¬ (tblCtx C t σT st.data.dmem).Fresh C.it := by
    rintro (ho | hn | ⟨b, hb, hin⟩)
    · rcases hlr.ownL _ ho with h' | h'
      · exact hown h'
      · exact isSome_not_isNone hmap0 h'
    · have := hit2.1 0 (by decide)
      rw [add_ofNat_zero] at this
      exact isSome_not_isNone this hn
    · exact hfx.2.2.1 ⟨b, hP.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))), hin⟩
  have hpe := hA.pub t
  have hpub := hpe.pub
  have hitSt : ¬ Statics C.it := hpub.itStatics
  have htopo0 : TopologyAt C.T m.dmem := hpub.topo
  -- `TOPOLOGY`'s bytes: kept by the resize.
  have hK : ∀ i < topoBytes, tabKr t C m (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨hpe.pubK _ (.inl (.inl (inRange_off0 hi (by decide)))), fun hin ↦ by
      have e := eq_of_inRange_one hin
      exact hitSt (e ▸ .inl (inRange_off0 hi (by decide)))⟩
  refine (hjob hy hx hi hst).bind fun st4 h4 ↦ ?_
  rcases h4 with ⟨hpc4, σ, hc, cp, dp, dJ, a, hd, hk, hsame, hxw, ⟨n, hn, hnv⟩, hrsp, hdf, hri⟩ | h4
  swap
  · exact .done _ (.inr h4)
  have hnN : n = (C.Q t).idx (C.Q t).P 0 := hnv _ (a.word hF (by omega) hfr.wn)
  subst hnN
  have wlow : ∀ {q}, cJobW o C.F q ∨ callSt C.F S q → low C.F S q := fun h' ↦ h'.elim (cJobW_low hF ho) (callSt_low hF)
  have hown4 : ¬ σ.own C.it := fun ho ↦ hnotFresh (a.ownR _ ho)
  have hit4 : WordAt st4.data.dmem C.it 1 0 := hit2.of_agree fun i hi' ↦ by
    obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero, hsame _ fun h' ↦ hitLow (wlow h')]
    exact a.same _ fun h' ↦ h'.elim hitLow fun h' ↦ h'.elim hnotHdr hnotFresh
  have htopo4 : TopologyAt C.T st4.data.dmem := TopologyAt.of_agree htopo0 fun i hi' ↦ by
    rw [hsame _ fun h' ↦ hy.keepLow _ (hK i hi') (wlow h')]
    exact (a.rs.keep _ (hK i hi')).1
  have hway4 : 2 ≤ C.T → PoolWayNew rt C m σ l st4.data.dmem := fun hT2 ↦ by
    -- The resize writes `low`, its header and fresh bytes; the job's head `low`.
    have w1 := PoolWayNew.of_resizeL (X := tblCtx C t σT st.data.dmem) h hT2 (PoolWayNew.of_loop h hT2 (hw0 hT2).1.way hlr)
      (fun _ hi hp _ hb ↦ (hw0 hT2).2.buf (t' := t) (Nat.le_refl _) hi hp hb) a rfl
      (fun b hb ↦ CallG.mem_sfBlks (CallG.buf_sfBlk hb)) (fun b hb ↦ hlr.liveL b (g.bufLive b hb))
      fun q hq ↦ ⟨t, hdr32 hq⟩
    refine PoolWayNew.of_writeL h hT2 t w1 hk hsame fun q hq ↦ ?_
    have hlow : low C.F S q := wlow hq
    exact ⟨.inl (hP.low_scr hlow), (a.rs.lowOk q hlow).2.1,
      GotApart.mono hP.got fun p hp ↦ by rw [eq_of_inRange_one hp]; exact inRange_le hlow (by omega)⟩
  refine (job_pub hp hw hl ho hF hpc4 (fun i hi ↦ hk _ (a.rs.lowOk _ (frame_low hF hi)).1) hrsp hdf hri hit4 hn htopo4 hpe.tlt
    hpub.topoNw hitLow (fun i hi' ↦ hy.keepLow _ (hK i hi')) hitSt).mono fun st5 ⟨hpc5, h1, h2, _, _, hk5, hs5, hit5, hn5⟩ ↦
      .inl ⟨σ, hc, cp, dp, dJ, ?_, hn5, h1, h2, hown4, fun hT2 ↦ ?_, hpc5⟩
  · have ws : ∀ {o' v : Nat}, o' + 8 ≤ 168 → WordAt st4.data.dmem (slot C.F o') 8 v → WordAt st5.data.dmem (slot C.F o') 8 v :=
      fun {o' _} ho' hw' ↦ hw'.of_agree fun i hi ↦ hs5 _ fun hin ↦ by
        have e : slot C.F o' + BitVec.ofNat 64 i = C.it := eq_of_inRange_one hin
        exact hitLow (e ▸ slot_range_low hF ho' (inRange_off0 (a := slot C.F o') (n := 8) hi (by decide)))
    exact ⟨a, hd, fun p hp ↦ hk5 p (hk p hp), fun q hq ↦
      (hs5 q fun hin ↦ hq (.inr (.inr hin))).trans (hsame q fun h' ↦ hq (h'.elim .inl fun h' ↦ .inr (.inl h'))),
      ⟨ws (by omega) hxw.data, ws (by omega) hxw.dcap, ws (by omega) hxw.dptr, ws (by omega) hxw.dlen, ws (by omega) hxw.tasks,
        ws (by omega) hxw.dst⟩, hit5⟩
  · -- `PoolWayNew` after `IN_TASK`'s write: `IN_TASK` is not `σ`'s and is apart from the GOT slots.
    refine PoolWayNew.of_writeL h hT2 t (hway4 hT2) hk5 hs5 fun q hq ↦ ?_
    have e : q = C.it := eq_of_inRange_one hq
    subst e
    exact ⟨.inr (.inr (.inl hii)), hown4, hfx.2.2.2.2⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.count_end_pub
