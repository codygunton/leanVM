module

public import ProverX64V3Clmul.Ntt.Transform.PoGather
public import ProverX64V3Clmul.Ntt.Transform.PoTile
public import ProverX64V3Clmul.Ntt.Transform.TpJob
public import ProverX64V3Clmul.Ntt.Transpose.Job
import ProverAsm.Heavy

/-!
# `transform`'s transpose, the pool's path: its job is a site of the closure

`DrainEntry.tlm_site` proves `Transpose.Site` of the transpose's job (`Call.tcap`) at `drain`'s entry, and that the
message there is the message at directive 305 (`c305`, `Call.PoolT`), so the claims' tiles are made from the memory at
305.

**The premise** `Call.TpShared` is `Call.PubShared`'s and `Call.ScratchTls`'s clauses on the vtable, for this job's
vtable. No bound on `num_ntts` is needed: the window does not wrap around (`Transpose.Site.chunk_le`). With at most 4096
lanes a tile needs at most 512 lines (`Call.tcap_need`), so no claim stops at a capacity overflow.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.Transpose (TCapture TCaptureAt tlmRegions slotSyms Shared)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The dispatch in the machine's terms, from `drain`'s entry `m`: a claim's stack of `S` bytes, the claims' stacks at
`stk` in the memory `mem`. -/
abbrev Call.tdisp (c : Call) (S : Nat) (σ : RtState) (m : MachineData) (slot : BitVec 64 → Prop)
    (stop : MachineState → Prop) (stk : Nat → BitVec 64) (mem : DataMem) : Disp :=
  dispOf c.rt S c.T c.sc.tbs c.sc.off c.tlmJob c.cell σ c.sc.lines 0 m slot (fun _ => False) stop stk mem

/-- **The `call` slot of the job's vtable** is off all that the call and the pool's threads write, and off the window.
-/
structure Call.TpShared (c : Call) (it : BitVec 64) : Prop where
  vt : c.VtOff it transposeLaneMajorVtableLabel
  window : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
    ¬ InRange (addrOf transposeLaneMajorVtableLabel + BitVec.ofNat 64 vtableCall) 8 q

/-- A byte of the frame that the site does not write. -/
def Call.TpFr (c : Call) (q : BitVec 64) : Prop :=
  InRange c.fbase 632 q ∧ c.fbase.toNat + 88 ≤ q.toNat ∧
    (q.toNat < c.fbase.toNat + 104 ∨ c.fbase.toNat + 112 ≤ q.toNat)

end

end

public section

/-! ## Labels -/

/-- The vtable's `call` slot holds the closure. -/
theorem tlmEntry_eq [Kraken.Labels] :
    vtEntry transposeLaneMajorVtableLabel = Kraken.label! ProverX64V3Clmul.Ntt.Transpose.tlmLabel := by
  unfold vtEntry
  rw [show (transformVtables.lookup transposeLaneMajorVtableLabel).getD "" =
    ProverX64V3Clmul.Ntt.Transpose.tlmLabel by decide +kernel]

/-- `SCRATCH`'s `tls_index`, as the closure's contract names it. -/
theorem tlsIndex_eq [Kraken.Labels] : ProverX64V3Clmul.Ntt.Transpose.tlsIndex = addrOf scratchTlsIndexLabel :=
  congrArg (fun l => (Kraken.label! l).toBitVec)
    (show ProverX64V3Clmul.Ntt.Transpose.scratchSym ++ "@TLSLD" = scratchTlsIndexLabel by decide +kernel)

/-- `SCRATCH`'s offset, as the closure's contract names it. -/
theorem tlsOff_eq [Kraken.Labels] {off : Nat} (h : ScratchDtpoff off) :
    BitVec.ofNat 64 off = (Kraken.label! (ProverX64V3Clmul.Ntt.Transpose.scratchSym ++ "@DTPOFF")).toBitVec :=
  h.trans (congrArg (fun l => (Kraken.label! l).toBitVec)
    (show ProverX64V3Clmul.Ntt.Transpose.scratchSym ++ "@DTPOFF" = scratchDtpoffLabel by decide +kernel).symm)

section
variable [Host] {c : Call} {k S : Nat} {it : BitVec 64} {σ : RtState} {m0 m : MachineData} {o : MachineState}

/-! ## The job's bytes -/

omit [Host] in
/-- A slot of the frame that the site does not write. -/
theorem tp_slot (hnw : NoWrap c.fbase 632) {o n : Nat}
    (h : 88 ≤ o ∧ 0 < n ∧ o + n ≤ 632 ∧ (o + n ≤ 104 ∨ 112 ≤ o)) {q : BitVec 64} (hq : InRange (c.fr o) n q) :
    c.TpFr q := by
  obtain ⟨h1, h2⟩ := fr_slot hnw ⟨h.1, h.2.1, h.2.2.1⟩ hq
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hnw
  have hq1 : InRange (c.fbase + BitVec.ofNat 64 o) n q := hq
  rw [po_in h.2.1 (by omega)] at hq1
  exact ⟨h1, h2, by omega⟩

/-- **A byte that every claim reads** is one of the frame, of the message or of the `tls_index`. -/
theorem tp_reads (hp : Pre c) {q : BitVec 64} (hq : c.tcap.ClaimR (c.fr 176) q) :
    c.TpFr q ∨ InRange c.a.msgPtr (8 * c.a.msg.length) q ∨ TlsByte q := by
  obtain ⟨r, hr, hq⟩ := hq
  simp only [tlmRegions, TCapture.reads, Call.tcap, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inr (.inl hq)
  · have hq : InRange ProverX64V3Clmul.Ntt.Transpose.tlsIndex 16 q := hq
    rw [tlsIndex_eq] at hq
    exact .inr (.inr hq)
  all_goals
    refine .inl (tp_slot hp.fr_nw ⟨Nat.le_of_ble_eq_true rfl, Nat.zero_lt_succ _, Nat.le_of_ble_eq_true rfl, ?_⟩ hq)
    first
    | exact .inl (Nat.le_of_ble_eq_true rfl)
    | exact .inr (Nat.le_of_ble_eq_true rfl)

/-- **The output is in the window**, whose rows are the domain's, as the plan does not read the lanes. -/
theorem Call.tcap_out_le (hp : Pre c) (hrl : ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start) :
    8 * c.tcap.outLen ≤ 8 * (c.a.windowRows * c.a.numNtts) := by
  refine Nat.mul_le_mul_left 8 ?_
  show c.a.numNtts * 2 ^ (c.a.N - c.a.start) ≤ c.a.windowRows * c.a.numNtts
  rw [hp.rows_full hrl, Nat.mul_comm c.a.numNtts]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

/-- **Each byte that a claim uses, but the GOT slots, is free.** -/
theorem DrainEntry.tlm_free (E : DrainEntry tileSite c it k S c.sc.lines σ m0.dmem o m)
    (h : PoolSite tileSite c it c.sc.lines σ m0)
    (hp : Pre c) (hs : c.PubShared it) (hin : c.InlShared it) (ht : c.ScratchTls it)
    (hS : S + drainFrame + 624 ≤ c.S) {q : BitVec 64}
    (hq : c.tcap.ClaimR (c.fr 176) q ∨ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) :
    c.Free S c.sc.lines σ m0.dmem m q := by
  obtain ⟨ev, tb, hN, -, -, hI⟩ := hp.inputs hin
  have inp : InRegions (c.inRs ev tb) q → c.Free S c.sc.lines σ m0.dmem m q := fun hq => by
    obtain ⟨h1, h2, h3, h4, -, -, h7⟩ := hI q hq
    exact E.free_of h tileSite_ok hp hs hS h1 h2 h3 h4 (hp.input_pool hN hq).1 h7
  rcases hq with hq | hq
  · rcases tp_reads hp hq with hq | hq | hq
    · exact E.free_frame h hp hs hS hq.1 (by have := hq.2.1; omega) (tile_inWr hp.fr_nw hq.2.1 hq.2.2)
    · exact inp ⟨_, List.mem_append_right _ List.mem_cons_self, hq⟩
    · exact E.free_of h tileSite_ok hp hs hS (ht.stack q hq) (ht.own q hq) (ht.got q hq) (ht.scr q hq) (ht.pool q hq)
        (BarFix.mapped ht.index.1 hq)
  · exact inp ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
      List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩

/-- The window is apart from what the claims read. -/
theorem Call.tp_window (hp : Pre c) (hin : c.InlShared it) (ht : c.ScratchTls it) {q : BitVec 64}
    (hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) : ¬ c.tcap.ClaimR (c.fr 176) q := by
  obtain ⟨ev, tb, hN, -, -, hI⟩ := hp.inputs hin
  intro hr
  rcases tp_reads hp hr with h | h | h
  · exact (hI q ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
      List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩).1 (hp.fr_stk h.1)
  · exact hp.window_apart hN hq (.inr List.mem_cons_self) h
  · exact ht.window q h hq

/-- **The job's regions**: none wraps around, and the output is apart from the others. -/
theorem Call.TpJob.regions {d : DataMem} (hJ : c.TpJob d) (hp : Pre c)
    (hrl : ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start) (hin : c.InlShared it) (ht : c.ScratchTls it) :
    (∀ r ∈ tlmRegions c.tcap (c.fr 176), NoWrap r.1 r.2) ∧
      ∀ r ∈ (tlmRegions c.tcap (c.fr 176)).tail, Apart c.tcap.out (8 * c.tcap.outLen) r.1 r.2 := by
  have nwT : ∀ r ∈ (tlmRegions c.tcap (c.fr 176)).tail, NoWrap r.1 r.2 ∧ 0 < r.2 := by
    obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, -, hlen, hnl0, -⟩ := hp.args
    have hpos : 0 < 8 * c.a.msg.length := by
      rw [hlen]
      exact Nat.mul_pos (by decide) (Nat.mul_pos hnl0 (Nat.two_pow_pos _))
    intro r hr
    simp only [tlmRegions, TCapture.reads, Call.tcap, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hJ.msgWrap, hpos⟩
    · refine ⟨?_, Nat.zero_lt_succ _⟩
      show NoWrap ProverX64V3Clmul.Ntt.Transpose.tlsIndex 16
      rw [tlsIndex_eq]
      exact ht.index.2.1
    all_goals exact ⟨hp.fr_noWrap (Nat.le_of_ble_eq_true rfl), Nat.zero_lt_succ _⟩
  have hopos : 0 < 8 * c.tcap.outLen := by
    have := hp.lanes_le
    obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, -, -, hnl0, -⟩ := hp.args
    show 0 < 8 * (c.a.numNtts * 2 ^ (c.a.N - c.a.start))
    exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
  refine ⟨fun r hr => ?_, fun r hr => Fragment.apart_of_disjoint hopos (nwT r hr).2 hJ.outWrap (nwT r hr).1
    fun q h1 h2 => Call.tp_window hp hin ht (Nat.lt_of_lt_of_le h1 (Call.tcap_out_le hp hrl)) ⟨r, hr, h2⟩⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hJ.outWrap
  · exact (nwT r hr).1

/-! ## The site -/

omit [Host] in
/-- **A tile of at most 4096 lanes has at most 4096 words**, 512 lines. -/
theorem Call.tcap_need {c : Call} (h0 : 0 < c.a.numNtts) (h : c.a.numNtts ≤ 4096) : c.tcap.need ≤ 512 := by
  have h1 : 4096 / c.a.numNtts ≠ 0 := by have := Nat.div_pos h h0; omega
  have h2 : c.tcap.chunk ≤ 4096 := calc
    _ ≤ (4096 / c.a.numNtts) * c.a.numNtts :=
      Nat.mul_le_mul_right _ (Nat.le_trans (Nat.min_le_left _ _) (Nat.log2_self_le h1))
    _ ≤ 4096 := Nat.div_mul_le_self _ _
  show (c.tcap.chunk + 7) / 8 ≤ 512
  omega

/-- **The transpose's job is a site of its closure** at `drain`'s entry, for a claim's stack of `S` bytes and each legal
place of the claims' stacks; the message in the machine's memory is the one at 305. -/
theorem DrainEntry.tlm_site (E : DrainEntry tileSite c it k S c.sc.lines σ m0.dmem o m)
    (h : PoolSite tileSite c it c.sc.lines σ m0)
    (hJ : c.TpJob m0.dmem) (hp : Pre c)
    (hrl : ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start) (hs : c.PubShared it) (hv : c.TpShared it)
    (hin : c.InlShared it) (ht : c.ScratchTls it) (htl : ∀ q, TlsByte q → m0.dmem.get? q = c.m0.dmem.get? q)
    (hS : S + drainFrame + 624 ≤ c.S) (hroom : c.rt.budget + 304 ≤ S) {slot : BitVec 64 → Prop}
    (hslot : ∀ q, ¬ slot q) {stop : MachineState → Prop}
    (hstop : 2 ^ 55 ≤ c.tcap.need → ∀ st : MachineState,
      st.pc = Kraken.label! ProverAsm.Runtime.X64.Reserve.handleErrorSym → stop st)
    {D : Disp} {stk : Nat → BitVec 64} {mem : DataMem} (hD : D = c.tdisp S σ m slot stop stk mem) (EA : EntryAt D)
    (hB : BarFix D) (P : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) :
    ProverX64V3Clmul.Ntt.Transpose.Site D c.tcap ∧ c.tcap.SameMsg m0.dmem D.mem := by
  have hF : ∀ q, c.tcap.ClaimR (c.fr 176) q ∨ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
      c.Free S c.sc.lines σ m0.dmem m q := fun q hq => E.tlm_free h hp hs hin ht hS hq
  have hout : ∀ q, InRange c.tcap.out (8 * c.tcap.outLen) q →
      InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q := fun q hq =>
    Nat.lt_of_lt_of_le hq (Call.tcap_out_le hp hrl)
  have EO := hp.entryAt tlmVt_mem h.two hs hv.vt
  have L := E.mem.since h tileSite_ok hp hs
  have hdata : D.job.data = c.fr 176 := by rw [hD]; rfl
  -- the bytes but the GOT slots, as `JobOk`
  have hJk : JobOk D (fun q => c.tcap.ClaimR (c.fr 176) q ∨
      InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) (fun _ _ => False) (fun _ _ => False) := by
    subst hD
    refine ⟨fun q hq => (hF q hq).mapped, fun q hq => ?_, fun _ _ _ hq => hq.elim, fun _ _ _ hq => hq.elim⟩
    have f := hF q hq
    obtain ⟨hbar, hid⟩ := free_byte (job := c.tlmJob) (S' := S) (c0 := 0) (stk := stk) (mem := mem) (slot := slot)
      (priv := fun _ => False) (stop := stop) (md := m) h.two EO L E.rdi f.pool f.off.2.1 id
    exact ⟨f.stack, hid, hbar, f.off⟩
  have use : ∀ q, c.tcap.ClaimR (c.fr 176) q → D.mem.get? q = m0.dmem.get? q := fun q hq => by
    refine (hJk.job EA P (.inl hq)).2.1.trans ?_
    rw [hD]
    exact (hF q (.inl hq)).same
  have rd : ∀ r ∈ (tlmRegions c.tcap (c.fr 176)).tail, ∀ q, InRange r.1 r.2 q → c.tcap.ClaimR (c.fr 176) q :=
    fun r hr q hq => ⟨r, hr, hq⟩
  -- the bytes that the claims use
  have reg : ∀ q, c.tcap.ClaimR (c.fr 176) q ∨ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
      ¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧
        ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q := fun q hq =>
    have hj := hJk.job EA P hq
    have ho := hJk.off q hq
    ⟨hj.1, hj.2.2.1, hj.2.2.2, ho.2.2.1, fun w hw hx => ho.2.2.2.2.2 w hw (.inl hx)⟩
  obtain ⟨hNw, hAp⟩ := hJ.regions hp hrl hin ht
  have tlsR : ∀ q, TlsByte q → c.tcap.ClaimR (c.fr 176) q := fun q hq =>
    ⟨(ProverX64V3Clmul.Ntt.Transpose.tlsIndex, 16), List.mem_cons_of_mem _ List.mem_cons_self, by
      rw [tlsIndex_eq]
      exact hq⟩
  have tlsM : ∀ q, TlsByte q → D.mem.get? q = c.m0.dmem.get? q := fun q hq => (use q (tlsR q hq)).trans (htl q hq)
  have hcxa := ht.cxa
  refine ⟨⟨EA.ok P, by rw [hD]; exact tlmEntry_eq, by rw [hD]; exact Nat.le_refl _, ?_, hJ.geometry, ?_, ?_, hJ.align,
    fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, hcxa, by rw [hD]; exact hroom,
    by rw [hD]; exact hstop⟩, fun i hi j hj => ?_⟩
  · -- the closure's words
    rw [hdata]
    exact hJ.capture.move fun r hr q hq =>
      use q (rd r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)) q hq)
  · rw [hdata]
    exact hNw
  · rw [hdata]
    exact hAp
  · -- what the claims use is in place
    rw [hdata] at hq
    rcases hq with (hq | ⟨l, hl, hq⟩) | hq
    · exact reg q (.inl hq)
    · have hsym : l ∈ runtimeSyms ∧ l ≠ "__tls_get_addr" :=
        (show ∀ l ∈ slotSyms, l ∈ runtimeSyms ∧ l ≠ "__tls_get_addr" by decide) l hl
      have hng : ¬ GotApart q 1 := fun ha => ha l hsym.1 (q - gotAddr l).toNat hq (by
        rw [BarFix.at_off]
        exact BarFix.self q)
      obtain ⟨h1, h2, h3⟩ := EA.fix q (.inr (.inr (.inr (.inr (.inr (.inl hng))))))
      have hm : (D.m.dmem.get? q).isSome := by
        rw [hD]
        exact BarFix.mapped (E.rtAt.2.2.1 l hsym.1).1.1 hq
      exact ⟨fun hx => hng ((EA.ok P).loc q hx).1.2.1, P.mapped hm, fun hr => h2 (P.rtMem hr),
        hB.got l hsym.1 hsym.2 q hq, h3⟩
    · exact reg q (.inr (hout q hq))
  · -- no claim writes a byte that the pool's code reads
    have hw := hout q hq
    have f := hF q (.inr hw)
    obtain ⟨ev, tb, hN, -, -, hI⟩ := hp.inputs hin
    have hq' : InRegions (c.inRs ev tb) q := ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
      List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hw⟩
    subst hD
    refine free_write (rt := c.rt) (S' := S) (σ0 := c.σ) (σ := σ) (sc := c.sc) (md := m) (m := c.m0) (job := c.tlmJob)
      (lines := c.sc.lines) (c0 := 0) (stk := stk) (mem := mem) (priv := fun _ => False) (stop := stop) f.pool f.off.2.1
      (hv.window q hw) (fun hr => ?_) (hslot q) ((hp.input_pool hN hq').2 h.two hw)
    rw [E.rsp] at hr
    exact (hI q hq').1 (hp.fr_stk (Nat.lt_of_lt_of_le hr (by decide)))
  · rw [hdata] at hq
    exact (hF q (hq.imp_right (hout q))).off.2.1
  · rw [tlsIndex_eq]
    intro i hi
    have hb : TlsByte (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_ofLt hi
    rw [tlsM _ hb]
    exact ht.index.1 i hi
  · rw [tlsIndex_eq]
    exact ht.index.2.1
  · rw [tlsIndex_eq]
    exact ht.index.2.2.of_agree fun i hi =>
      tlsM _ (LocalJob.inRange_add (k := 8) (n := 16) (by omega) (show 16 ≤ 2 ^ 32 by decide))
  · rw [hD]
    exact tlsOff_eq ht.dtp
  · rw [hD]
    exact hp.pre.2.2.2.1.2.1
  · -- the message
    exact ProverX64V3Clmul.Ntt.Transpose.tile_same hJ.geometry (fun q hq =>
      (use q (rd (c.tcap.msg, 8 * c.tcap.msgLen) List.mem_cons_self q hq)).symm) hi hj

end

end

#guard_axioms DrainEntry.tlm_free
#guard_axioms DrainEntry.tlm_site

end ProverX64V3Clmul.Ntt.Transform
