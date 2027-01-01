module

import ProverAsm.Runtime.X64.CallRuleTac
public import ProverX64V3Clmul.Ntt.Transform.HaPost
public import ProverX64V3Clmul.Ntt.Transform.HaSet
import ProverAsm.Contract.Commit.BlockLog
import ProverAsm.Heavy

/-!
# `transform`'s `hand_over`: from directive 1160 to its dispatch

- `Call.OverAt`: directive 1160 with no layer left (`N ≤ deep_start`): the record `Call.LateM`, the finished rows, and
  the frame's words that the code reads.
- `Call.LateM.rtCall`: the record across a call of the runtime that gives it nothing. `Call.LateM.poolSite`: the record
  gives a site of the pool's dispatch, for each vtable off the window.
- `Call.OverAt.start`: the run to `Call.HandSet`, at 1246 with two tasks and two threads or more, else at the inline
  loop (1356). No stop is on the way. `Call.HandSet.at1246`: at 1246 it is `Call.HandAt`.

**Not covered**: the inline loop from 1356 to 1414, where this thread calls the sink itself.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

@[expose] public section

/-- **At directive 1160**, the runtime at `σ`, the workers' lines `ls`: `deep_start` in RDX, no layer left, the sink's
vtable in R13, the defer flag `0` in RBP, `IN_TASK` `0`, and the frame's words. -/
structure Call.OverAt [Kraken.Labels] (c : Call) (it : BitVec 64) (ls : Nat → BitVec 64 × Nat) (σ : RtState)
    (m : MachineData) : Prop where
  rsp : rspOf m = c.fbase + 8#64
  df : m.df = false
  deep : (reg m .rdx).toNat = planDeepStart c.T c.a.N c.a.numNtts c.a.start
  over : c.a.N ≤ planDeepStart c.T c.a.N c.a.numNtts c.a.start
  sinkVt : reg m .r13 = c.a.sink.vtable
  flag : (reg m .rbp).toNat % 256 = 0
  clear : m.dmem.get? it = some 0
  late : c.LateM it σ ls m.dmem
  rows : ∀ r < c.a.windowRows, ∀ l < c.a.numNtts, BytesAt m.dmem (off c.a.w (8 * (r * c.a.numNtts + l)))
    (codewordAt c.a.N c.a.start c.a.lane (c.a.firstRow + r) l).toBytes
  winAt : WordAt m.dmem (c.fr 24) 8 c.a.win.toNat
  sink : WordAt m.dmem (c.fr 312) 8 c.a.sink.data.toNat
  ret : ∀ q, InRange (rspOf c.m0) 8 q → m.dmem.get? q = c.m0.dmem.get? q
  saved : ∀ y ∈ [(Reg64.rbx, 576), (.r12, 584), (.r13, 592), (.r14, 600), (.r15, 608), (.rbp, 616)],
    WordAt m.dmem (c.fr y.2) 8 (reg c.m0 y.1).toNat
  res : WordAt m.dmem (c.fr 528) 8 (reg c.m0 .rdi).toNat
  plan : planFit (2 ^ 17) c.a.numNtts < 2 ^ 64 ∧
    ∀ y ∈ [(32, c.a.N), (72, c.a.numNtts), (136, c.a.start), (64, c.ds), (168, planFit (2 ^ 17) c.a.numNtts)],
      WordAt m.dmem (c.fr y.1) 8 y.2

end

public section

section
variable [Host] {Stp StpS : MachineState → Prop} {k : Nat} {c : Call} {it : BitVec 64} {σ : RtState} {ls : Nat → BitVec 64 × Nat} {d : DataMem}
  {m : MachineData} {Bad : BitVec 64 → Prop} {Sc Ss : Nat}

/-! ## The record -/

/-- A byte off the pool's memory and off what a worker's start writes is off what the pool's threads may write. -/
theorem Pre.quiet_late (hp : Pre c) (hT : 2 ≤ c.T) {q : BitVec 64} (h1 : ¬ PoolMem c.pool c.wp c.T c.m0.dmem q)
    (h2 : ¬ LateMem c.σ c.T c.sc.tbs q) : ¬ (InRange c.pool poolBytes q ∨ LateFree c.σ c.wp c.T c.sc.tbs q) :=
  fun hx => hx.elim (fun hx => h1 ⟨hT, .inl hx⟩) fun hx => (lateFree_mem hp hT hx).elim h1 h2

/-- **The record across a call of the runtime** that gives it nothing and keeps the live blocks, with `Sc` bytes of
stack below the frame. -/
theorem Call.LateM.rtCall {σ2 : RtState} {m2 : MachineData} (h : c.LateM it σ ls m.dmem) (hp : Pre c)
    (hsh : c.OffShared it) (hin : c.InlShared it) (hs : c.PubShared it) (hSc : Sc + 624 ≤ c.S)
    (hsp : rspOf m = c.fbase) (hpost : RtPost c.rt Sc σ σ2 (fun _ => False) m m2) (hlive : σ2.live = σ.live)
    (hhk : HoleKept m m2) : c.LateM it σ2 ls m2.dmem := by
  have hC := h.core
  have hstk : ∀ q, scratch m Sc q → scratchRet c.m0 c.S q := fun q hq =>
    (hp.callee_stk hSc hsp (BarFix.toRet hq)).1
  have none_gone : ∀ q, (m.dmem.get? q).isNone → c.RtGone q := fun q hq => by
    refine Classical.byContradiction fun hn => ProverAsm.Runtime.not_none_of_some (hC.kept q hn ?_) hq
    cases hm : c.m0.dmem.get? q with
    | none => exact absurd (.inr (.inl (by unfold Unm; rw [hm]; rfl))) hn
    | some v => rfl
  have off : ∀ q, PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off m.dmem q →
      ¬ scratchRet c.m0 c.S q ∧ ¬ σ.own q := fun q hq => by
    rcases hq with hq | ⟨i, hi, hq⟩
    · obtain ⟨hb, hm⟩ := h.bytes_back hp hsh hin (.inl hq)
      obtain ⟨a1, a2, -, a4, -⟩ := hp.pool_off hb
      exact ⟨a1, fun ho => not_gone a2 hm a4 (hC.own q ho)⟩
    · exact ⟨fun hx => hs.scr q (cell_region hi hq) hx, fun ho => ((hC.scratch i hi).2.2.2.1 q hq).1 ho⟩
  have reads : ∀ q, PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off m.dmem q → (m.dmem.get? q).isSome →
      m2.dmem.get? q = m.dmem.get? q := fun q hq hm => hpost.frame q fun hx => by
    obtain ⟨h1, h2⟩ := off q hq
    rcases hx with hx | hx | hx | hx
    · exact h2 hx
    · exact h1 (hstk q hx)
    · exact hx
    · exact ProverAsm.Runtime.not_none_of_some hm hx
  have hready := h.ready hp hsh hin
  -- The workers' `WORKER_ID`s: mapped, none of the runtime's, off the stack.
  have ids : ∀ q, IdMem c.T c.sc.tbs q → m2.dmem.get? q = m.dmem.get? q := fun q hq => hpost.frame q fun hx => by
    obtain ⟨a1, a2, -, a4, -⟩ := hp.pool_off (c.idMem_poolBytes (d := c.m0.dmem) hq)
    have hg := not_gone a2 (hp.ids_off hq).2.2.1 a4
    obtain ⟨i, -, hi, hq'⟩ := hq
    rcases hx with hx | hx | hx | hx
    · exact hg (hC.own q hx)
    · exact a1 (hstk q hx)
    · exact hx
    · exact ProverAsm.Runtime.not_none_of_some (PoolReady.tlsByte hready hi (.inr (.inl hq'))).1 hx
  have hR2 : PoolReady σ2 c.T c.pool c.wp c.cell { c.sc with lines := ls } m2.dmem :=
    PoolReady.of_agree hready hpost.threads hpost.rtAt.2.1 (fun q h1 h2 => hpost.keep.getRt h1 h2) reads
      (fun b hb => by rw [hlive]; exact hb) (fun b hb => by rw [hlive] at hb; exact hb)
      (fun q hq => (hpost.owns q hq).imp_right fun hx => hx.elim id False.elim) ids
  have there : ∀ q, PoolMem c.pool c.wp c.T m.dmem q → (m.dmem.get? q).isSome := fun q hq =>
    PoolReady.reads_mapped hready (.inl (.inl hq))
  refine ⟨⟨hpost.rtAt, hR2.1.2.2.2.1, fun q hq => ?_, hC.lines,
    ⟨hpost.threads.1.trans hC.threads.1, hpost.threads.2.trans hC.threads.2⟩,
    fun b hb hne => by rw [hlive]; exact hC.live b hb hne, fun b hb => by rw [hlive] at hb; exact hC.fresh b hb,
    fun q hg hm => hpost.keep.getRt (fun ho => hg (hC.own q ho)) (hC.kept q hg hm),
    fun p h1 h2 => hhk p h1 (hC.hole p h1 h2), fun q hq => ?_, fun hT => (hC.woken hT).trans (Woken.of_kept
      fun q hq => reads q (.inl (.inl ⟨hT, .inr (.inl hq)⟩)) (there q ⟨hT, .inr (.inl hq)⟩)), hR2.2.2.2.2⟩,
    fun hT => (h.words hT).keep fun q hq => reads q (.inl (.inl ⟨hT, .inl hq⟩)) (there q ⟨hT, .inl hq⟩),
    fun b hb => h.new b (by rw [hlive] at hb; exact hb)⟩
  · rcases hpost.owns q hq with hx | hx | hx
    · exact hC.own q hx
    · exact none_gone q hx
    · exact hx.elim
  · refine (hpost.frame q fun hx => hq ?_).trans (hC.mem q hq)
    rcases hx with hx | hx | hx | hx
    · exact .inl (.inr (.inr (.inr (.inl (hC.own q hx)))))
    · exact .inl (.inr (.inr (.inl (hstk q hx))))
    · exact hx.elim
    · exact .inl (.inr (.inr (.inr (.inl (none_gone q hx)))))

/-- **The call of `__tls_get_addr` for `IN_TASK`**, entered at `d1` with the return address stored: RAX is the thread's
block, and the record goes on. -/
theorem Call.LateM.inTaskCall {d1 : MachineData} (L1 : c.LateM it σ ls d1.dmem) (hp : Pre c) (hsh : c.OffShared it)
    (hin : c.InlShared it) (hs : c.PubShared it) (hti : c.InTaskTls it) (hSc : Sc + 624 ≤ c.S) {tb : BitVec 64}
    (htls : TlsGetAddrSpec c.rt Sc tb) (hplt : PltJmp "__tls_get_addr") (hrsp : rspOf d1 = c.fbase)
    (hrdi : reg d1 .rdi = addrOf inTaskTlsIndexLabel) (hdf : d1.df = false) :
    Eventually (step1 Host.exe) (fun s2 => s2.pc = retOf d1 ∧ rspOf s2.data = c.fbase + 8#64 ∧ s2.data.df = false ∧
      reg s2.data .rax = tb ∧ (∀ r, calleeSaved r = true → reg s2.data r = reg d1 r) ∧
      (∀ i < 632, s2.data.dmem.get? (c.fbase + BitVec.ofNat 64 i) = d1.dmem.get? (c.fbase + BitVec.ofNat 64 i)) ∧
      (∀ q, ¬ scratchRet c.m0 c.S q → ¬ c.RtGone q → s2.data.dmem.get? q = d1.dmem.get? q) ∧
      ∃ σ2, c.LateM it σ2 ls s2.data.dmem) ⟨d1, Kraken.label! "__tls_get_addr@PLT"⟩ := by
  have hC1 := L1.core
  have stk : ∀ q, scratchRet d1 Sc q → scratchRet c.m0 c.S q := fun q hq => (hp.callee_stk hSc hrsp hq).1
  have hpre : RtPre c.rt Sc σ d1 := by
    refine ⟨(hp.callee_ok hSc hrsp fun q hq => hC1.kept q (hp.stk_gone hs hq) (hp.stk_some hq)).1, hC1.rt.1,
      hC1.rt.2.1, fun q hq ho => hp.stk_gone hs (stk q hq) (hC1.own q ho), hC1.rt.2.2, fun l hl i hi hq => ?_⟩
    exact hp.pre.2.2.1.2.2.2.2.2 l hl i hi (stk _ hq)
  have idx : ∀ i < 16, d1.dmem.get? (addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 i) := fun i hi =>
    have hq := ProverAsm.Runtime.inRange_ofLt hi
    hC1.mem _ fun hx => hx.elim (hti.off _ hq) (hti.source _ hq)
  obtain ⟨im, inw, iw⟩ := hti.index
  have hw0 : WordAt d1.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 := iw.of_agree fun i hi => by
    have := idx (8 + i) (by omega)
    rwa [← po_off] at this
  refine (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σ d1 ⟨hpre, by
    rw [hrdi]
    exact fun i hi => by rw [idx i hi]; exact im i hi, by rw [hrdi]; exact inw, by call_rule hdf⟩).bind
    fun s2 ⟨p1, p2, ⟨σ2, hpost, hlive, hrax, hhk⟩, hdf2⟩ => ?_
  have L2 : c.LateM it σ2 ls s2.data.dmem := L1.rtCall hp hsh hin hs hSc hrsp hpost hlive hhk
  have hax : reg s2.data .rax = tb := by
    have hw0' := hw0.2
    rw [hrax, hrdi]
    show tb + BitVec.ofNat 64 (wordOf d1.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8) = tb
    rw [hw0']
    exact BitVec.add_zero _
  -- a byte that the call keeps
  have call : ∀ q, ¬ c.RtGone q → ¬ scratch d1 Sc q → s2.data.dmem.get? q = d1.dmem.get? q := fun q hg hx =>
    hpost.frame q fun hy => by
      rcases hy with hy | hy | hy | hy
      · exact hg (hC1.own q hy)
      · exact hx hy
      · exact hy
      · refine ProverAsm.Runtime.not_none_of_some (hC1.kept q hg ?_) hy
        cases hm : c.m0.dmem.get? q with
        | none => exact absurd (.inr (.inl (by unfold Unm; rw [hm]; rfl))) hg
        | some v => rfl
  have fr2 : ∀ i < 632, s2.data.dmem.get? (c.fbase + BitVec.ofNat 64 i) = d1.dmem.get? (c.fbase + BitVec.ofNat 64 i) :=
    fun i hi => by
      refine call _ (hp.stk_gone hs (hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))) fun hx => ?_
      have hx : InRange (rspOf d1 - BitVec.ofNat 64 Sc) Sc (c.fbase + BitVec.ofNat 64 i) := hx
      obtain ⟨g1, g2, g3, g4⟩ := hp.geo
      have hr1 : rspOf d1 = c.fbase := hrsp
      rw [hr1] at hx
      have e1 : (c.fbase - BitVec.ofNat 64 Sc).toNat = c.fbase.toNat - Sc :=
        ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
      have e2 : (c.fbase + BitVec.ofNat 64 i).toNat = c.fbase.toNat + i := po_add (by omega)
      rw [NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega), e1, e2] at hx
      omega
  exact .done _ ⟨p1, by rw [p2, hrsp], hdf2, hax, hpost.1.1, fr2, fun q h1 h2 =>
    call q h2 fun hx => h1 (stk q (BarFix.toRet hx)), σ2, L2⟩

/-- The memory of the test of `IN_TASK` is well formed: the frame, `TOPOLOGY` and `IN_TASK`'s byte. -/
theorem Call.LateM.flagEnv {d2 : MachineData} {tb : BitVec 64} (L2 : c.LateM it σ ls d2.dmem) (hp : Pre c)
    (hsh : c.OffShared it) (hin : c.InlShared it) (hs : c.PubShared it) (hc : c.CallerOff it)
    (it2 : d2.dmem.get? it = some 0) : (hfEnv c.fbase it tb d2).WFRo := by
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := BitVec.add_zero
  have itR : ¬ InRange c.fbase 632 it := fun hx => hc.itStack (hp.fr_stk hx)
  obtain ⟨hall, hpw⟩ := hp.entry_facts
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hpw hall
  obtain ⟨⟨-, -, -, -, aFT⟩, -⟩ := hpw
  obtain ⟨-, -, -, -, -, nwT, -⟩ := hall
  have aFT : Apart c.fbase 632 (addrOf topologyLabel) 20 := aFT
  have aIF : Apart c.fbase 632 it 1 := ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide)
    fun i hi hx => itR (by
      obtain rfl : i = 0 := by omega
      rwa [z] at hx)
  have aIT : Apart it 1 (addrOf topologyLabel) 20 := ProverX64V3Clmul.Trace.apart_symm
    (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hx => by
      obtain rfl : i = 0 := by omega
      rw [z] at hx
      exact hsh.1 it (.inl (.inr (.inl hx))) rfl)
  have frM : Mapped d2.dmem c.fbase 632 := fun i hi => by
    have hq := hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (a := c.fbase) (n := 632) (by decide) hi)
    exact L2.core.kept _ (hp.stk_gone hs hq) (hp.stk_some hq)
  have tpM : Mapped d2.dmem (addrOf topologyLabel) 20 := fun i hi =>
    PoolReady.reads_mapped (L2.ready hp hsh hin)
      (.inl (.inr (.inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))))
  refine Env.wf_of_ro ⟨⟨frM, hp.fr_nw⟩, ⟨tpM, nwT⟩, ⟨fun i hi => ?_, ?_⟩, trivial⟩ ?_
  · obtain rfl : i = 0 := by omega
    show (d2.dmem.get? (it + BitVec.ofNat 64 0)).isSome
    rw [z, it2]
    rfl
  · show it.toNat + 1 ≤ 2 ^ 64
    have := it.isLt
    omega
  · intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr : r ∉ [1] := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases (show r = 0 ∨ r = 2 by omega) with rfl | rfl <;>
      rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl <;> cases h1 <;> cases h2
    · exact absurd rfl hne
    · exact aFT
    · exact aIF
    · exact ProverX64V3Clmul.Trace.apart_symm aIF
    · exact aIT
    · exact absurd rfl hne

/-- **The record gives a site of the pool's dispatch**, its registers and `IN_TASK`'s address given, and the `call` slot
of its vtable off the window. -/
theorem Call.LateM.poolSite {X : PubSite} (h : c.LateM it σ ls m.dmem) (hX : X.Ok) (hp : Pre c) (hsh : c.OffShared it)
    (hin : c.InlShared it) (hs : c.PubShared it) (hv : c.VtOff it X.vtl)
    (hvw : ∀ q, InRange (addrOf X.vtl + BitVec.ofNat 64 vtableCall) 8 q →
      ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) (hT : 2 ≤ c.T) (hsp : rspOf m = c.fbase + 8#64)
    (hdf : m.df = false) (hn : (reg m X.nR).toNat = X.tasks c) (hi : ItAt X.iR c.fbase it m)
    (hr : X.regs0 c (reg m)) : PoolSite X c it ls σ m := by
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  have L := h.core
  obtain ⟨_, ts, -, hwr, hsrc, -, -, hR, -, hSA⟩ := hp.argRegions
  have nw := fun {q} hx => hR.not_ro hwr (q := q) hx
  have ns := fun {q} hx => hR.not_ro hsrc (q := q) hx
  replace hwr := List.mem_append_left ts hwr
  replace hsrc := List.mem_append_left ts hsrc
  refine ⟨hsp, hdf, hn, hi, hr, hT, L.rt, L.live, h.ready hp hsh hin,
    ⟨fun q hg hm => L.kept q (fun hx => hg (.inl hx)) hm, fun q hq => .inl (L.own q hq),
      fun i hi q hq => .inl (L.lines i hi q hq), L.threads,
      (h.words hT).2.2.2.1.2.trans (hPR.1.2.1 hT).words.2.2.2.1.2.symm, fun i hi hw =>
        (L.woken hT).started (fun q hq => L.mem q (hp.fixed_offS hsh hin (.inr (.inr ⟨hT, hq⟩)))) hi hw,
      fun _ => L.ids_tls hp⟩,
    fun q hq => ?_, fun q hq => ?_, fun q hq => L.kept q (hp.stk_gone hs hq) (hp.stk_some hq)⟩
  · obtain ⟨a1, a2, -, a4, a5⟩ := hSA.2.2.2.2.1 hT q hq
    obtain ⟨p1, p2⟩ := (hPR.2.2.2.1 hT).2.2 q hq
    exact L.mem q (hp.far_lateS a1 (not_gone a2 ((hSA.2.2.2.2.2 hT).1 q (.inr hq)) a4) a4
      (fun hx => absurd (a5 _ hwr hx) (nw hx)) (fun hx => absurd (a5 _ hsrc hx) (ns hx))
      (fun e => hs.itRo hT (e ▸ hq)) fun hT => hp.quiet_late hT p1 p2)
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv hT q hq
    exact L.mem q (hp.far_lateS h2 (not_gone h1 (BarFix.mapped (hp.slotAt hX.vt).1.1 hq) h3) h3 (hvw q hq) h4 h5
      fun hT => hp.quiet_late hT h6 h7)

/-- **The job's bytes are the entry's** in the record's memory. -/
theorem Call.LateM.job_byte (h : c.LateM it σ ls d) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hso : c.SinkOff it) (hC : c.j.Composes c.J c.H) {q : BitVec 64} (hq : JobByte c.J c.H c.m0.dmem q) :
    d.get? q = c.m0.dmem.get? q := by
  have hjo := hP.2.2.2.2.2.2.1
  have S0 : SinkStart (siteParts Unit Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
      c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  obtain ⟨⟨o1, -, o3⟩, o4, o5⟩ := S0.job q hq
  have hm : (c.m0.dmem.get? q).isSome := by
    rcases hq with hq | ⟨b, hb, hq⟩
    · exact hC.mapped _ _ S0.inv hq
    · exact BarFix.mapped (hp.pre.2.2.1.2.2.1.2.2 b (S0.live b hb)).1 hq
  have scr : ¬ InRegions (c.sc.regions c.T) q := fun ⟨r, hr, hx⟩ => by
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    rcases List.mem_cons.mp hr with rfl | hr
    · exact o3 i hi (.inl hx)
    · rw [List.mem_singleton.mp hr] at hx
      exact o3 i hi (.inr hx)
  have win : ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q := fun hx => by
    obtain ⟨-, -, -, -, -, -, hJ, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hp.pre
    have e := ProverAsm.Runtime.eq_add_of_inRange hx
    rcases hq with hq | ⟨b, hb, hq⟩
    · exact hJ _ hx (by rw [e] at hq; exact hq)
    · exact hH _ hx b hb (by rw [e] at hq; exact hq)
  refine h.core.mem q (hp.far_lateS (fun hx => (S0.stk q hx).2 hq) (not_gone o1 hm scr) scr win
    (fun hx => (hjo.source q hx).1 hq) (fun e => hso.inTask.1 (e ▸ hq)) fun hT => hp.late_bytes hT fun hb => ?_)
  exact (poolBytes_late hT hp.pre.2.2.2.1 hb).elim o4 fun hx => o5 ⟨hT, hx⟩

/-! ## At the dispatch -/

/-- **At 1246 with two threads or more** the setup is a site of the dispatch. -/
theorem Call.HandSet.at1246 (h : c.HandSet Ss it ls σ m) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hsh : c.OffShared it) (hin : c.InlShared it) (hs : c.PubShared it) (hv : c.VtOff it handOverVtableLabel)
    (hT : 2 ≤ c.T) : c.HandAt Ss it ls σ m :=
  ⟨h, h.late.poolSite handSite_ok hp hsh hin hs hv
    (fun q hq => hP.2.2.2.2.2.2.1.window _ handVt_mem q hq) hT h.rsp h.df h.tasks h.itw h.flag⟩

/-! ## The setup -/

omit [Host] in
/-- The offsets of the frame's words that the setup keeps for the return. -/
theorem keep_off : ∀ o ∈ [32, 72, 136, 64, 168, 528, 576, 584, 592, 600, 608, 616, 624], ∀ j < 8,
    (∀ ab ∈ hsRanges, ¬ (ab.1 ≤ o + j ∧ o + j < ab.2)) ∧ ¬ (8 ≤ o + j ∧ o + j < 16) ∧ o + j < 632 := by
  decide

/-- The plan with no layer left hands blocks of `log_handover_rows`. -/
theorem Call.OverAt.log (h : c.OverAt it ls σ m) : c.a.blockLog c.T = handLog c.T c.a.N := by
  show (if 0 < planDeepStart c.T c.a.N c.a.numNtts c.a.start ∧
    planDeepStart c.T c.a.N c.a.numNtts c.a.start < c.a.N then _ else _) = _
  rw [ite_eq_right fun hx => absurd h.over (Nat.not_le.mpr hx.2)]
  rfl

/-- **From directive 1160 to the dispatch or the inline loop**, `Sc` bytes of stack for `__tls_get_addr`. -/
theorem Call.OverAt.start (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hit : c.ItOk it) (hsh : c.OffShared it) (hs : c.PubShared it) (hin : c.InlShared it) (hc : c.CallerOff it)
    (hcp : c.CallerPool it) (hti : c.InTaskTls it) (hso : c.SinkOff it) (hC : c.j.Composes c.J c.H)
    (hSc : Sc + 624 ≤ c.S) {tb : BitVec 64} (htls : TlsGetAddrSpec c.rt Sc tb) (hplt : PltJmp "__tls_get_addr")
    (he : it = tb + addrOf inTaskDtpoffLabel) {st : MachineState} (h : c.OverAt it ls σ st.data)
    (hpc : st.pc = Host.addrOf (k + 1160)) :
    Eventually (step1 Host.exe) (fun s => ∃ σ', c.HandSet Ss it ls σ' s.data ∧
      ((s.pc = Host.addrOf (k + 1246) ∧ 2 ≤ c.a.windowRows / 2 ^ c.a.blockLog c.T ∧ 2 ≤ c.T) ∨
        (s.pc = Host.addrOf (k + 1356) ∧ (c.a.windowRows / 2 ^ c.a.blockLog c.T < 2 ∨ c.T = 1)))) st := by
  have hjo := hP.2.2.2.2.2.2.1
  have S0 : SinkStart (siteParts Unit Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
      c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  have L := h.late.core
  have hready := h.late.ready hp hsh hin
  obtain ⟨hall, hpw⟩ := hp.entry_facts
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hpw hall
  obtain ⟨⟨aFW, -, -, -, aFT⟩, -⟩ := hpw
  obtain ⟨-, ⟨nwW, mpW⟩, -, -, -, nwT, -⟩ := hall
  have aFW : Apart c.fbase 632 (reg c.m0 .rdx) 33 := aFW
  have aFT : Apart c.fbase 632 (addrOf topologyLabel) 20 := aFT
  obtain ⟨_, _, -, -, -, hrdx, hwin, -⟩ := hp.argRegions
  rw [hrdx] at aFW nwW mpW
  obtain ⟨w0, w8, -, w24, -, -, -, -⟩ := id hwin
  have hN63 : c.a.N ≤ 63 := by
    obtain ⟨_, _, -, -, -, -, -, h63, -⟩ := hp.args
    exact h63
  have hstart : 1 ≤ c.a.start ∧ c.a.start ≤ c.a.N := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, h1, h2, -⟩ := hp.pre
    exact ⟨h1, h2⟩
  have hds : c.a.start ≤ planDeepStart c.T c.a.N c.a.numNtts c.a.start := Nat.le_max_right _ _
  have hdN := planDeepStart_le (T := c.T) (numNtts := c.a.numNtts) hstart.2
  have hbl := h.log
  have hBf := ProverAsm.Contract.Commit.BlockLog.blockLog_of_pre hp.pre
  obtain ⟨tk, htk⟩ := Nat.dvd_of_mod_eq_zero hBf.2.1
  have hn := hp.num_pos
  have hrows : 0 < c.a.windowRows := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, h, -⟩ := hp.pre
    rcases h with h | ⟨h, -⟩ <;> rw [h] <;> exact Nat.two_pow_pos _
  have htk0 : 0 < tk := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at htk; omega
  have hlen : c.a.windowRows * c.a.numNtts = (c.a.numNtts * 2 ^ c.a.blockLog c.T) * tk := by
    rw [htk, Nat.mul_comm (2 ^ _ * tk), Nat.mul_assoc]
  have hch : c.a.numNtts * 2 ^ c.a.blockLog c.T < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (by rw [hlen]; exact Nat.le_mul_of_pos_right _ htk0) w8.1
  have hc0 : 0 < c.a.numNtts * 2 ^ c.a.blockLog c.T := Nat.mul_pos hn (Nat.two_pow_pos _)
  have htasks : c.a.windowRows * c.a.numNtts / (c.a.numNtts * 2 ^ c.a.blockLog c.T) =
      c.a.windowRows / 2 ^ c.a.blockLog c.T := by
    rw [hlen, Nat.mul_div_cancel_left _ hc0, htk, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  -- the window's header and `TOPOLOGY` are data memory, the header the entry's
  have hdr : ∀ i < 33, st.data.dmem.get? (c.a.win + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.a.win + BitVec.ofNat 64 i) :=
    fun i hi => L.mem _ (hp.header_off hit hin hs hc
      (ProverX64V3Clmul.Runtime.inRange_add (by decide) (show i < windowBytes by unfold windowBytes; omega)) (by
        rw [hrdx]
        exact ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))
  have hw : ∀ {o v : Nat}, o + 8 ≤ 33 → UsizeAt c.m0.dmem (c.a.win + BitVec.ofNat 64 o) v →
      WordAt st.data.dmem (c.a.win + BitVec.ofNat 64 o) 8 v := fun {o v} ho hu =>
    (ProverAsm.Bus.X64.wordAt_of_usizeAt hu).of_agree fun i hi => by
      rw [po_off]
      exact hdr _ (by omega)
  have frM : ∀ {d1 : DataMem} {σ1 : RtState}, c.LateM it σ1 ls d1 → Mapped d1 c.fbase 632 := fun h1 i hi => by
    have hq := hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (a := c.fbase) (n := 632) (by decide) hi)
    exact h1.core.kept _ (hp.stk_gone hs hq) (hp.stk_some hq)
  have tpM : ∀ {d1 : DataMem} {σ1 : RtState}, c.LateM it σ1 ls d1 → Mapped d1 (addrOf topologyLabel) 20 :=
    fun h1 i hi => PoolReady.reads_mapped (h1.ready hp hsh hin)
      (.inl (.inr (.inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))))
  have hwf : ∀ q r, (hsEnv k c.fbase c.a.win q r st.data).WFRo := fun q r => by
    refine Env.wf_of_ro ⟨⟨frM h.late, hp.fr_nw⟩, ⟨tpM h.late, nwT⟩, ⟨fun i hi => ?_, ?_⟩, trivial⟩ ?_
    · show (st.data.dmem.get? (c.a.win + BitVec.ofNat 64 i)).isSome
      rw [hdr i (by omega)]
      exact mpW i (by omega)
    · show c.a.win.toNat + 32 ≤ 2 ^ 64
      have : c.a.win.toNat + 33 ≤ 2 ^ 64 := nwW
      omega
    · intro r r' b b' n n' hr hne h1 h2
      have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
      have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
      have hr : r ∉ [1, 2] := hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      obtain rfl : r = 0 := by omega
      rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h1 <;> cases h2
      · exact aFT
      · show _ ≤ _ ∨ _ ≤ _
        have : c.fbase.toNat + 632 ≤ c.a.win.toNat ∨ c.a.win.toNat + 33 ≤ c.fbase.toNat := aFW
        omega
  obtain ⟨hG, hplan⟩ := h.plan
  rw [show c.a.blockLog c.T = handLog c.T c.a.N from hbl] at hch htasks hlen
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := BitVec.add_zero
  refine (hand_setup (B := c.fbase) (win := c.a.win) (w := c.a.w) (sd := c.a.sink.data) (T := c.T) (N := c.a.N)
    (n := c.a.numNtts) (len := c.a.windowRows * c.a.numNtts) (first := c.a.firstRow) hk hwf hpc h.rsp h.winAt
    (hplan (32, c.a.N) (by simp)) (hplan (72, c.a.numNtts) (by simp)) h.sink hready.1.1 hp.T_lt (by
      have := hw (o := 0) (by decide) (by rw [z]; exact w0)
      rwa [z] at this) (hw (by decide) w8) (hw (by decide) w24) (by rw [h.deep]; omega) (by rw [h.deep]; exact h.over)
      hN63 hn w8.1 w24.1 hch (by rw [hlen, Nat.mul_mod_right])).bind fun s1 H => ?_
  rw [htasks, ← hbl] at H
  -- the record at the call
  have own1 : SameOutside st.data.dmem s1.data.dmem (c.WS it) := fun q hq => by
    by_cases hin' : InRange c.fbase 632 q
    · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hp.fr_nw hin'
      have h624 : 624 ≤ i := Nat.le_of_not_lt fun hlt =>
        hq (.inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hlt))
      refine H.frame i hi fun ab hab hx => ?_
      have hle : ab.2 ≤ 624 := (show ∀ ab ∈ hsRanges, ab.2 ≤ 624 by decide) ab hab
      omega
    · exact H.same q hin'
  have L1 : c.LateM it σ ls s1.data.dmem := h.late.write hp hit hin hs hc hcp H.kept own1
  have itR : ¬ InRange c.fbase 632 it := fun hx => hc.itStack (hp.fr_stk hx)
  have itGone : ¬ c.RtGone it := hp.regs_gone hit hin hs hc hit.2.1 (.inr rfl)
  -- the call
  obtain ⟨d1, pc1⟩ := s1
  have hpc1 : pc1 = Kraken.label! "__tls_get_addr@PLT" := H.pc
  subst hpc1
  refine (L1.inTaskCall hp hsh hin hs hti hSc htls hplt H.rsp H.rdi (H.df.trans h.df)).bind
    fun s2 ⟨p1, p2, hdf2, hax, sv2, fr2, call, σ2, L2⟩ => ?_
  have it2 : s2.data.dmem.get? it = some 0 := (call it hc.itStack itGone).trans ((H.same it itR).trans h.clear)
  have hwf2 := L2.flagEnv (tb := tb) hp hsh hin hs hc it2
  have hr14 : reg s2.data .r14 = BitVec.ofNat 64 (c.a.windowRows / 2 ^ c.a.blockLog c.T) :=
    (sv2 .r14 rfl).trans H.tasks
  have htl : c.a.windowRows / 2 ^ c.a.blockLog c.T < 2 ^ 64 := Nat.lt_of_le_of_lt hp.handTasks_le (by decide)
  have ht14 : (reg s2.data .r14).toNat = c.a.windowRows / 2 ^ c.a.blockLog c.T := by
    rw [hr14, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl]
  refine (hand_flag hk hwf2 (p1.trans H.ret) p2 hax he it2 (L2.ready hp hsh hin).1.1 hp.T_lt).mono
    fun s3 ⟨F, hdst⟩ => ⟨σ2, ?_, by rw [ht14] at hdst; exact hdst⟩
  have L3 : c.LateM it σ2 ls s3.data.dmem := L2.write hp hit hin hs hc hcp F.kept fun q hq => F.same q fun hx =>
    hx.elim (fun hx => hq (.inl (by
      obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (show NoWrap (c.fbase + BitVec.ofNat 64 8) 8 by
        show (c.fbase + BitVec.ofNat 64 8).toNat + 8 ≤ 2 ^ 64
        rw [po_add (by omega)]
        omega) hx
      rw [po_off]
      exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (show 8 + i < 624 by omega))))
      fun hx => hq (.inr (.inr hx))
  -- a byte of the frame after the flag's test
  have fr3 : ∀ i < 632, ¬ (8 ≤ i ∧ i < 16) →
      s3.data.dmem.get? (c.fbase + BitVec.ofNat 64 i) = d1.dmem.get? (c.fbase + BitVec.ofNat 64 i) := fun i hi h8 => by
    refine (F.same _ fun hx => ?_).trans (fr2 i hi)
    rcases hx with hx | hx
    · rw [po_in (by decide) (by omega), po_add (by omega)] at hx
      omega
    · exact itR (by rw [← eq_one hx]; exact ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)
  have old : ∀ o ∈ [32, 72, 136, 64, 168, 528, 576, 584, 592, 600, 608, 616, 624], ∀ j < 8,
      s3.data.dmem.get? (c.fbase + BitVec.ofNat 64 (o + j)) = st.data.dmem.get? (c.fbase + BitVec.ofNat 64 (o + j)) :=
    fun o ho j hj => by
      obtain ⟨a1, a2, a3⟩ := keep_off o ho j hj
      exact (fr3 _ a3 a2).trans (H.frame _ a3 a1)
  have oldW : ∀ {o v : Nat}, o ∈ [32, 72, 136, 64, 168, 528, 576, 584, 592, 600, 608, 616, 624] →
      WordAt st.data.dmem (c.fr o) 8 v → WordAt s3.data.dmem (c.fr o) 8 v := fun {o v} ho hw =>
    hw.of_agree fun j hj => by
      rw [show c.fr o = c.fbase + BitVec.ofNat 64 o from rfl, po_off]
      exact old o ho j hj
  -- the job's words
  have new : ∀ {o v : Nat}, (o, v) ∈ hoWords c.fbase c.a.w c.a.sink.data (reg st.data .r13) (c.a.blockLog c.T)
      c.a.numNtts (c.a.windowRows * c.a.numNtts) c.a.firstRow → 16 ≤ o ∧ o + 8 ≤ 632 → v < 2 ^ 64 →
      UsizeAt s3.data.dmem (c.fr o) v := fun {o v} hm ho hv =>
    ProverAsm.Bus.X64.usizeAt_of_wordAt ((H.words _ hm).of_agree fun j hj => by
      show s3.data.dmem.get? (c.fbase + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
        d1.dmem.get? (c.fbase + BitVec.ofNat 64 o + BitVec.ofNat 64 j)
      rw [po_off]
      exact fr3 _ (by omega) (by omega)) hv
  have fo : ∀ a b, off (c.fr a) b = c.fr (a + b) := c.fr_off
  have hvt : reg st.data .r13 = c.a.sink.vtable := h.sinkVt
  have hbl64 : c.a.blockLog c.T < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans hBf.1 hN63) (by decide)
  -- a byte that nobody writes
  have far : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ c.RtGone q → q ≠ it →
      s3.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 h3 => by
    refine (F.same q fun hx => ?_).trans ((call q h1 h2).trans
      (H.same q fun hx => h1 (hp.fr_stk hx)))
    rcases hx with hx | hx
    · refine h1 (hp.fr_stk ?_)
      rw [po_in (by decide) (by omega)] at hx
      rw [NativeRustcX64.Sym.inRange_iff hB]
      omega
    · exact h3 (eq_one hx)
  have hslot : VtableSlotAt c.m0.dmem c.a.sink.vtable vtableCall c.a.sink.entry := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, hv, -⟩ := hp.pre
    exact hv
  refine ⟨F.rsp, F.df.trans hdf2, (congrArg BitVec.toNat F.tasks).trans ht14, F.itw, ?_, ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩, fun r hr l hl => ?_, fun q hq => ?_⟩, L3, ?_, fun q hq => ?_, fun y hy => ?_, ?_, h.over, ?_⟩
  · rw [F.rbp, sv2 .rbp rfl]
    exact (congrArg (fun x : BitVec 64 => x.toNat % 256) H.rbp).trans h.flag
  · exact new (o := 176) (List.mem_of_getElem? (i := 12) rfl) (by decide) (BitVec.isLt _)
  · exact new (o := 88) (List.mem_of_getElem? (i := 10) rfl) (by decide) (BitVec.isLt _)
  · show UsizeAt _ (off (c.fr 88) 8) _
    rw [fo]
    exact new (o := 96) (List.mem_of_getElem? (i := 11) rfl) (by decide) (BitVec.isLt _)
  · exact new (o := 296) (List.mem_of_getElem? (i := 6) rfl) (by decide) (BitVec.isLt _)
  · exact new (o := 216) (List.mem_of_getElem? (i := 7) rfl) (by decide) (BitVec.isLt _)
  · show UsizeAt _ (off (c.fr 216) 8) _
    rw [fo]
    exact new (o := 224) (List.mem_of_getElem? (i := 8) rfl) (by decide) (by
      show c.a.numNtts * 2 ^ c.a.blockLog c.T < 2 ^ 64
      rw [hbl]
      exact hch)
  · show UsizeAt _ (off (c.fr 216) 16) _
    rw [fo]
    exact new (o := 232) (List.mem_of_getElem? (i := 9) rfl) (by decide) w8.1
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    show UsizeAt _ (off (c.fr 328) y.1) _
    rw [fo]
    rcases hy with rfl | rfl | rfl | rfl
    · exact new (o := 328) (List.mem_of_getElem? (i := 2) rfl) (by decide) (BitVec.isLt _)
    · exact hvt ▸ new (o := 336) (List.mem_of_getElem? (i := 3) rfl) (by decide) (BitVec.isLt _)
    · exact new (o := 344) (List.mem_of_getElem? (i := 4) rfl) (by decide) (BitVec.isLt _)
    · exact new (o := 352) (List.mem_of_getElem? (i := 5) rfl) (by decide) (BitVec.isLt _)
  · exact new (o := 128) (List.mem_of_getElem? (i := 1) rfl) (by decide) w24.1
  · intro i hi
    obtain rfl : i = 0 := by simpa using hi
    have hu := new (o := 152) (v := c.a.blockLog c.T) (List.mem_of_getElem? (i := 0) rfl) (by decide) hbl64
    have hb := ProverAsm.Bus.X64.bytes_of_usizeAt hu 0 (by decide)
    refine hb.trans (congrArg some ?_)
    show NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 (c.a.blockLog c.T)) 0 = UInt8.ofNat (c.a.blockLog c.T)
    unfold NativeRustcX64.Sym.byteOf
    rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbl64]
  · refine ⟨hslot.1.of_agree fun i hi => L3.core.mem _ ?_, hslot.2⟩
    have hq := ProverX64V3Clmul.Runtime.inRange_add (a := c.a.sink.vtable + BitVec.ofNat 64 vtableCall) (n := 8)
      (by decide) hi
    obtain ⟨a1, a2, -, a4, a5, -⟩ := hjo.slot _ hq
    obtain ⟨b1, b2⟩ := hjo.slotArgs _ hq
    exact hp.far_lateS a1 (not_gone a2 (hslot.1.1 i hi) a4) a4 b1 b2 (hso.slotIt _ hq) fun hT => hp.late_bytes hT a5
  · intro j hj
    have hj8 : j < 8 := by
      have hj : j < (codewordAt c.a.N c.a.start c.a.lane (c.a.firstRow + r) l).toBytes.length := hj
      rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at hj
    have hlt : 8 * (r * c.a.numNtts + l) + j < 8 * (c.a.windowRows * c.a.numNtts) := by
      have := Nat.mul_le_mul_right c.a.numNtts (Nat.succ_le_of_lt hr)
      rw [Nat.succ_mul] at this
      omega
    have hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts))
        (off c.a.w (8 * (r * c.a.numNtts + l)) + BitVec.ofNat 64 j) := by
      rw [show ∀ x, off c.a.w x = c.a.w + BitVec.ofNat 64 x from fun _ => rfl, po_off]
      exact ProverAsm.Runtime.inRange_ofLt hlt
    obtain ⟨q1, q2⟩ := hp.window_quiet hin hq
    exact (far _ q2 q1 fun e => (hp.regs_free hit hin hs hc (.inr e)).1 hq).trans (h.rows r hr l hl j hj)
  · exact L3.job_byte hp hP hso hC hq
  · -- the window is the whole domain
    obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, hr, -⟩ := hp.pre
    rcases hr with hr | ⟨-, hr⟩
    · exact hr
    · exfalso
      obtain ⟨a1, -, a3, a4⟩ := hr
      have hov := h.over
      generalize planDeepStart c.T c.a.N c.a.numNtts c.a.start = ds at *
      generalize planFit (2 ^ 17) c.a.numNtts = g at *
      omega
  · -- the return address
    have top : c.fbase + BitVec.ofNat 64 624 = rspOf c.m0 := BitVec.sub_add_cancel _ _
    refine Eq.trans ?_ (h.ret q hq)
    obtain ⟨j, hj, rfl⟩ := Fragment.off_of_inRange (show NoWrap (rspOf c.m0) 8 from hp.geo.2.1) hq
    rw [← top, po_off]
    exact old 624 (by decide) j hj
  · refine oldW ?_ (h.saved y hy)
    revert y
    decide
  · exact oldW (by decide) h.res
  · refine ⟨hG, fun y hy => oldW ?_ (hplan y hy)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp

end

end

#guard_axioms Call.LateM.rtCall
#guard_axioms Call.LateM.poolSite
#guard_axioms Call.HandSet.at1246
#guard_axioms Call.OverAt.start

end ProverX64V3Clmul.Ntt.Transform
