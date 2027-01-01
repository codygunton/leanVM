module

import ProverAsm.Runtime.X64.CallRuleTac
public import ProverX64V3Clmul.Ntt.RowsDisp.Head
import ProverAsm.Heavy

/-!
# The dispatches of `rows`: the call of `__tls_get_addr` before a job

`HeadOk` is what the code around the job needs beside `Pre`, `TaskOk` and `OutOk`: `IN_TASK`'s byte is `0` at the base,
and its `tls_index` is in place.

- `Call.Rec.inTaskCall`: the record across the call of `__tls_get_addr`.
- `tls_head`: from a head to the return of that call, `Fresh` there.
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.Transform (po_add po_in po_off eq_one)

set_option Elab.async false

@[expose] public section

/-- **`IN_TASK` at the base**: its byte is `0`, and its `tls_index` is in place, off the call's stack. -/
structure HeadOk [Kraken.Labels] (c : Call) : Prop where
  zero : c.m0.dmem.get? c.it = some 0
  idx : Mapped c.m0.dmem (addrOf inTaskTlsIndexLabel) 16
  idxNw : NoWrap (addrOf inTaskTlsIndexLabel) 16
  idxW : WordAt c.m0.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0
  idxOff : ∀ q, InRange (addrOf inTaskTlsIndexLabel) 16 q → ¬ scratchRet c.m0 c.S q

/-- **After the call of `__tls_get_addr`**, from `d` at the head: the record, `IN_TASK`'s byte, which is `0`, the
callee-saved registers and the frame, but for the call's return slot. -/
structure Fresh [Kraken.Labels] (c : Call) (O : BitVec 64 → Prop) (σ : RtState) (ls : Nat → BitVec 64 × Nat)
    (d d' : MachineData) : Prop where
  rsp : rspOf d' = c.fbase + 8#64
  df : d'.df = false
  regs : ∀ r ∈ Open.callee, reg d' r = reg d r
  record : c.Rec O σ ls d'.dmem
  zero : d'.dmem.get? c.it = some 0
  frame : ∀ i, 8 ≤ i → i < 616 → d'.dmem.get? (c.fr i) = d.dmem.get? (c.fr i)

end

public section

section
variable [Host] {k Sc : Nat} {X : PubSite} {c : Call} {O : BitVec 64 → Prop} {σ : RtState}
  {ls : Nat → BitVec 64 × Nat} {tb : BitVec 64}

/-- The threads are fewer than `2^60`. -/
theorem Pre.T_lt (hp : Pre X c) : c.T < 2 ^ 60 := by
  rcases Nat.lt_or_ge c.T 2 with h2 | h2
  · omega
  · have hnw : c.wp.toNat + 24 * c.T ≤ 2 ^ 64 :=
      (ProverX64V3Clmul.Runtime.PoolAt.array (hp.entry.ready.1.2.1 h2).pool).2
    omega

/-- `IN_TASK`'s byte is none of the frame's. -/
theorem TaskOk.frame (hi : TaskOk c) (hp : Pre X c) : ¬ InRange c.fbase 616 c.it := fun hx => hi.stack (hp.fr_stk hx)

/-- **The call of `__tls_get_addr` for `IN_TASK`**, entered at `d1` with the return address stored: RAX is the thread's
block, and the record goes on. -/
theorem Call.Rec.inTaskCall {d1 : MachineData} (L1 : c.Rec O σ ls d1.dmem) (hp : Pre X c) (hi : TaskOk c)
    (hO : OutOk c O) (hh : HeadOk c) (hSc : Sc + 608 ≤ c.S) (htls : TlsGetAddrSpec c.rt Sc tb)
    (hplt : PltJmp "__tls_get_addr") (hrsp : rspOf d1 = c.fbase) (hrdi : reg d1 .rdi = addrOf inTaskTlsIndexLabel)
    (hdf : d1.df = false)
    (hidx : ∀ q, InRange (addrOf inTaskTlsIndexLabel) 16 q → d1.dmem.get? q = c.m0.dmem.get? q) :
    Eventually (step1 Host.exe) (fun s2 => s2.pc = retOf d1 ∧ rspOf s2.data = c.fbase + 8#64 ∧ s2.data.df = false ∧
      reg s2.data .rax = tb ∧ (∀ r, calleeSaved r = true → reg s2.data r = reg d1 r) ∧
      (∀ i < 616, s2.data.dmem.get? (c.fr i) = d1.dmem.get? (c.fr i)) ∧
      (∀ q, ¬ scratchRet c.m0 c.S q → ¬ c.Gone q → s2.data.dmem.get? q = d1.dmem.get? q) ∧
      ∃ σ2, c.Rec O σ2 ls s2.data.dmem) ⟨d1, Kraken.label! "__tls_get_addr@PLT"⟩ := by
  have stk : ∀ q, scratchRet d1 Sc q → scratchRet c.m0 c.S q := fun q hq => (hp.callee_stk hSc hrsp hq).1
  have hpre : RtPre c.rt Sc σ d1 := by
    refine ⟨(hp.callee_ok hSc hrsp fun q hq => L1.kept q (hp.stk_gone hq) (hp.stk_some hq)).1, L1.rt.1,
      L1.rt.2.1, fun q hq ho => hp.stk_gone (stk q hq) (L1.own q ho), L1.rt.2.2, fun l hl i hi hq => ?_⟩
    exact hp.entry.rt.2.2.2.2.2 l hl i hi (stk _ hq)
  have idx : ∀ i < 16, d1.dmem.get? (addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 i) := fun i hi =>
    hidx _ (ProverAsm.Runtime.inRange_ofLt hi)
  have hw0 : WordAt d1.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 := hh.idxW.of_agree fun i hi => by
    have := idx (8 + i) (by omega)
    rwa [← po_off] at this
  refine (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σ d1 ⟨hpre, by
    rw [hrdi]
    exact fun i hi => by rw [idx i hi]; exact hh.idx i hi, by rw [hrdi]; exact hh.idxNw, by call_rule hdf⟩).bind
    fun s2 ⟨p1, p2, ⟨σ2, hpost, hlive, hrax, hhk⟩, hdf2⟩ => ?_
  have L2 : c.Rec O σ2 ls s2.data.dmem := L1.rtCall hp hi hO hSc hrsp hpost hlive hhk
  have hax : reg s2.data .rax = tb := by
    have hw0' := hw0.2
    rw [hrax, hrdi]
    show tb + BitVec.ofNat 64 (wordOf d1.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8) = tb
    rw [hw0']
    exact BitVec.add_zero _
  -- a byte that the call keeps
  have call : ∀ q, ¬ c.Gone q → ¬ ProverAsm.Runtime.scratch d1 Sc q → s2.data.dmem.get? q = d1.dmem.get? q :=
    fun q hg hx => hpost.frame q fun hy => by
      rcases hy with hy | hy | hy | hy
      · exact hg (L1.own q hy)
      · exact hx hy
      · exact hy
      · exact ProverAsm.Runtime.not_none_of_some (L1.kept q hg (gone_some hg)) hy
  have fr2 : ∀ i < 616, s2.data.dmem.get? (c.fr i) = d1.dmem.get? (c.fr i) := fun i hi => by
    refine call _ (hp.stk_gone (hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))) fun hx => ?_
    have hx : InRange (rspOf d1 - BitVec.ofNat 64 Sc) Sc (c.fbase + BitVec.ofNat 64 i) := hx
    obtain ⟨g1, g2, g3, g4⟩ := hp.geo
    rw [hrsp] at hx
    have e1 : (c.fbase - BitVec.ofNat 64 Sc).toNat = c.fbase.toNat - Sc :=
      ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
    have e2 : (c.fbase + BitVec.ofNat 64 i).toNat = c.fbase.toNat + i := po_add (by omega)
    rw [NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega), e1, e2] at hx
    omega
  exact .done _ ⟨p1, by rw [p2, hrsp], hdf2, hax, hpost.1.1, fr2, fun q h1 h2 =>
    call q h2 fun hx => h1 (stk q (BarFix.toRet hx)), σ2, L2⟩

/-- The memory of the head's walk is well formed: the frame. -/
theorem Call.Rec.tcEnv_wf {ret : Nat} {d : MachineData} (L : c.Rec O σ ls d.dmem) (hp : Pre X c) :
    (tcEnv k ret c.fbase d).WFRo := by
  refine Env.wf_of_ro ⟨⟨fun i hi => ?_, hp.fr_nw⟩, trivial⟩ fun r r' b b' n n' _ hne h1 h2 => ?_
  · have hq := hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (a := c.fbase) (n := 616) (by decide) hi)
    exact L.kept _ (hp.stk_gone hq) (hp.stk_some hq)
  · have hr : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have hr' : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    exact absurd (show r = r' by omega) hne

/-- The memory of the test of `IN_TASK` is well formed: the frame, `TOPOLOGY` and `IN_TASK`'s byte. -/
theorem Call.Rec.fgEnv_wf {d : MachineData} (L : c.Rec O σ ls d.dmem) (hp : Pre X c) (hi : TaskOk c) (hO : OutOk c O) :
    (fgEnv c.fbase c.it tb d).WFRo := by
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := BitVec.add_zero
  have itR := hi.frame hp
  have stat : ∀ {q}, InRange (addrOf topologyLabel) 20 q →
      PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q := fun hq => .inl (.inr (.inl hq))
  have aFT : Apart c.fbase 616 (addrOf topologyLabel) 20 := ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide)
    (by decide) fun i hi hx => (hp.pool_off (stat (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))).1
    (hp.fr_stk hx)
  have aIF : Apart c.fbase 616 c.it 1 := ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide)
    fun i hi hx => itR (by
      obtain rfl : i = 0 := by omega
      rwa [z] at hx)
  have aIT : Apart c.it 1 (addrOf topologyLabel) 20 := ProverX64V3Clmul.Trace.apart_symm
    (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i h1 hx => by
      obtain rfl : i = 0 := by omega
      rw [z] at hx
      exact hi.pool (stat hx))
  have frM : Mapped d.dmem c.fbase 616 := fun i hi => by
    have hq := hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (a := c.fbase) (n := 616) (by decide) hi)
    exact L.kept _ (hp.stk_gone hq) (hp.stk_some hq)
  have tpM : Mapped d.dmem (addrOf topologyLabel) 20 := fun i h =>
    PoolReady.reads_mapped (L.ready hp hi hO)
      (.inl (.inr (.inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) h))))
  refine Env.wf_of_ro ⟨⟨frM, hp.fr_nw⟩, ⟨tpM, hp.entry.shared.2.1⟩, ⟨fun i h => ?_, ?_⟩, trivial⟩ ?_
  · obtain rfl : i = 0 := by omega
    rw [z]
    exact L.kept _ hi.gone hi.some
  · show c.it.toNat + 1 ≤ 2 ^ 64
    have := c.it.isLt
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

/-- **The call of `__tls_get_addr` at a head**, `Sc` bytes of stack for it, from the call's own run. -/
theorem tls_head {ret : Nat} (hp : Pre X c) (hi : TaskOk c) (hO : OutOk c O) (hh : HeadOk c)
    (hSc : Sc + 608 ≤ c.S) (htls : TlsGetAddrSpec c.rt Sc (c.sc.tbs 0)) (hplt : PltJmp "__tls_get_addr")
    {st : MachineState} (hm : st.data.dmem = c.m0.dmem) (hdf : st.data.df = false)
    (hc : Eventually (step1 Host.exe) (TlsAt k ret c.fbase st.data) st) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + ret) ∧ reg s.data .rax = c.sc.tbs 0 ∧
      ∃ σ, Fresh c O σ c.sc.lines st.data s.data) st := by
  have hB : c.fbase.toNat + 616 ≤ 2 ^ 64 := hp.fr_nw
  have L0 : c.Rec O c.σ c.sc.lines st.data.dmem := by
    rw [hm]
    exact Call.Rec.base hp
  have slot : ∀ q, InRange c.fbase 8 q → scratchRet c.m0 c.S q := fun q hq =>
    hp.fr_stk (Nat.lt_of_lt_of_le hq (by decide))
  refine hc.bind fun s1 A => ?_
  have L1 : c.Rec O c.σ c.sc.lines s1.data.dmem := L0.code hp hi A.kept fun q hq =>
    A.mem q fun hx => hq (.inl (slot q hx))
  obtain ⟨d1, pc1⟩ := s1
  have q1 : pc1 = Kraken.label! "__tls_get_addr@PLT" := A.pc
  subst q1
  refine (L1.inTaskCall hp hi hO hh hSc htls hplt A.rsp A.rdi (A.df.trans hdf) fun q hq => ?_).mono
    fun s2 ⟨p1, p2, hdf2, hax, sv2, fr2, call, σ2, L2⟩ => ⟨p1.trans A.ret, hax, σ2, ?_⟩
  · rw [← hm]
    exact A.mem q fun hx => hh.idxOff q hq (slot q hx)
  exact {
    rsp := p2
    df := hdf2
    regs := fun r hr => by
      have h2 : calleeSaved r = true := by
        simp only [Open.callee, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      exact (sv2 r h2).trans (A.regs r hr)
    record := L2
    zero := by
      rw [call _ hi.stack hi.gone, A.mem _ fun hx => hi.stack (slot _ hx), hm]
      exact hh.zero
    frame := fun i h8 hlt => (fr2 i hlt).trans (A.mem _ fun hx => by
      have hx : InRange c.fbase 8 (c.fbase + BitVec.ofNat 64 i) := hx
      rw [NativeRustcX64.Sym.inRange_iff (by omega), po_add (by omega)] at hx
      omega) }

end

end

#guard_axioms Call.Rec.inTaskCall
#guard_axioms tls_head

end ProverX64V3Clmul.Ntt.RowsDisp
