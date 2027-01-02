module

public import ProverX64V3Clmul.Ntt.Transform.DiSite
public import ProverX64V3Clmul.Ntt.Transform.DpStart
public import ProverX64V3Clmul.Ntt.Transform.HaEnd
import ProverAsm.Contract.Commit.BlockLog
import ProverAsm.Heavy

/-!
# `transform`'s deep pass, the inline call: from 1149 to 1156

- `Call.DeepSet.aloneEnd`: from the closure's return, the state at the job's end (`Call.EndAt`), the defer flag `1`.
- `Call.DeepSet.inline`: from 1149 to a stop, or to that state at 1156, `IN_TASK`'s address in RBX. The pool's path ends
  in the same state.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.Deep (IpArgs IpAt IpRun IpFin IpGlob Alone)

set_option Elab.async false

public section

section
variable [Host] {Stp StpS : MachineState → Prop} {S Ss : Nat} {c : Call} {it ev tb : BitVec 64} {σ : RtState} {ls : Nat → BitVec 64 × Nat}
  {e s : MachineData} {Bad : BitVec 64 → Prop} {k k' ka kf kr N0 : Nat} {γ : Ghost} {st : MachineState}

/-- **At the closure's return**: the sink has had each block, and the frame has the words for `transform`'s return. The
closure's entry `e` differs from the state `s` at 1149 in its return address. -/
theorem Call.DeepSet.aloneEnd (h : c.DeepSet it ls σ s) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hC : c.j.Composes c.J c.H) (hs : c.PubShared it) (hS : S + 1384 ≤ c.S) (L : c.LateM it σ ls e.dmem)
    (hsp : rspOf e = c.fbase) (hbp : reg e .rbp = reg s .rbp) (hsame : SameOutside s.dmem e.dmem (InRange c.fbase 8))
    (F : IpFin (c.deepDisp Stp S σ ls e) c.deepClaim e (γ.tok 0) st)
    (A : Alone (c.deepDisp Stp S σ ls e) (c.ipArgs ev tb) k ka kf (c.sinkPart Ss) c.m0.dmem c.deepClaim e
      (c.a.windowRows / 2 ^ c.a.blockLog c.T) γ st.data.dmem) :
    ∃ bs ls' σ', c.EndAt it true bs ls' σ' st.data := by
  have S0 : SinkStart (c.sinkPart Ss) c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  have LC := L.core
  obtain ⟨_, _, -, -, -, -, h0⟩ := hp.topo
  obtain ⟨g1, g2, g3, g4⟩ := hp.geo
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  have low : ∀ {q}, InRange c.fbase 8 q → scratchRet c.m0 c.S q := fun {q} hq =>
    hp.fr_stk (show InRange c.fbase 632 q from Nat.lt_of_lt_of_le hq (by decide))
  have hj : ∀ q, JobByte c.J c.H c.m0.dmem q → e.dmem.get? q = c.m0.dmem.get? q := fun q hq =>
    (hsame q fun hx => (S0.stk q (low hx)).2 hq).trans (h.job q hq)
  obtain ⟨eH, hiff⟩ := jobByte_same S0.reads hj
  have eH : c.H e.dmem = c.H c.m0.dmem := eH
  have hiff : ∀ q, JobByte c.J c.H e.dmem q ↔ JobByte c.J c.H c.m0.dmem q := hiff
  have gone : ∀ q, LocalJob.S0 (c.deepDisp Stp S σ ls e) q → c.RtGone q := fun q hq => LC.rt_gone q (by
    rcases src_iff.1 hq with h | h | ⟨i, hi, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · have hi : i < 1 := hi
      exact .inr (.inr ⟨i, by omega, h⟩))
  have stk : ∀ q, scratchRet e S q → scratchRet c.m0 c.S q ∧ q.toNat < c.fbase.toNat + 8 := fun q hq =>
    hp.callee_stk (N := S) (by omega) hsp hq
  -- a byte that the run does not write
  have same : ∀ q, ¬ JobByte c.J c.H c.m0.dmem q → ¬ (scratchRet c.m0 c.S q ∧ q.toNat < c.fbase.toNat + 8) →
      ¬ InRegions (c.sc.regions c.T) q → ¬ c.RtGone q → st.data.dmem.get? q = e.dmem.get? q := fun q h1 h2 h3 h4 =>
    A.same q fun hx => by
      rcases hx with hx | hx | hx | hx
      · exact h1 ((hiff q).1 hx)
      · exact h2 (stk q hx)
      · exact h3 (cell_region h0 hx)
      · exact h4 (gone q hx)
  -- a byte of the frame above the call's slot
  have fr : ∀ i, 8 ≤ i → i < 632 → st.data.dmem.get? (c.fbase + BitVec.ofNat 64 i) =
      s.dmem.get? (c.fbase + BitVec.ofNat 64 i) := fun i h8 hi => by
    have hq := hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (a := c.fbase) (n := 632) (by decide) hi)
    refine (same _ (S0.stk _ hq).2 (fun hx => ?_) (fun hx => hs.scr _ hx hq) (hp.stk_gone hs hq)).trans
      (hsame _ fun hx => ?_)
    · have := hx.2
      rw [po_add (by omega)] at this
      omega
    · rw [NativeRustcX64.Sym.inRange_iff (by omega), po_add (by omega)] at hx
      omega
  have word : ∀ {o v : Nat}, 8 ≤ o ∧ o + 8 ≤ 632 → WordAt s.dmem (c.fr o) 8 v → WordAt st.data.dmem (c.fr o) 8 v :=
    fun {o v} ho hw => hw.of_agree fun i hi => by
      show st.data.dmem.get? (c.fbase + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        s.dmem.get? (c.fbase + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
      rw [po_off]
      exact fr _ (by omega) (by omega)
  have top : c.fbase + BitVec.ofNat 64 624 = rspOf c.m0 := BitVec.sub_add_cancel _ _
  have retIn : ∀ q, InRange (rspOf c.m0) 8 q → ∃ i, 624 ≤ i ∧ i < 632 ∧ q = c.fbase + BitVec.ofNat 64 i := by
    intro q hq
    rw [← top] at hq
    have h1 : (c.fbase + BitVec.ofNat 64 624).toNat = c.fbase.toNat + 624 := po_add (by omega)
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (show NoWrap (c.fbase + BitVec.ofNat 64 624) 8 by
      unfold NoWrap
      omega) hq
    exact ⟨624 + i, by omega, by omega, po_off _ _ _⟩
  have ret : ∀ q, InRange (rspOf c.m0) 8 q → st.data.dmem.get? q = c.m0.dmem.get? q := fun q hq => by
    refine Eq.trans ?_ (h.words.ret q hq)
    obtain ⟨i, h1, h2, rfl⟩ := retIn q hq
    exact fr i (by omega) h2
  have notRet : ∀ q, q.toNat < c.fbase.toNat + 8 → ¬ InRange (rspOf c.m0) 8 q := fun q hq hr => by
    obtain ⟨i, h1, h2, rfl⟩ := retIn q hr
    rw [po_add (by omega)] at hq
    omega
  -- the pool's bytes
  have pool : ∀ q, PoolMem c.pool c.wp c.T c.m0.dmem q → st.data.dmem.get? q = e.dmem.get? q := fun q hq => by
    obtain ⟨a1, a2, -, a4, -⟩ := hp.pool_off (.inl (.inl hq))
    exact same q (fun hx => (S0.job q hx).2.1 (.inl hq)) (fun hx => a1 hx.1) a4
      (not_gone a2 (hp.reads_some (.inl hq)) a4)
  -- the workers' `WORKER_ID`s
  have ids : ∀ q, IdMem c.T c.sc.tbs q → st.data.dmem.get? q = e.dmem.get? q := fun q hq => by
    obtain ⟨a1, a2, -, a4, -⟩ := hp.pool_off (c.idMem_poolBytes (d := c.m0.dmem) hq)
    have hm := (hp.ids_off hq).2.2.1
    obtain ⟨i, hi0, hi, hq'⟩ := hq
    exact same q (fun hx => (S0.job q hx).2.2 ⟨by omega, .inr ⟨i, hi0, hi, hq'⟩⟩) (fun hx => a1 hx.1) a4
      (not_gone a2 hm a4)
  -- the runtime's step for the caller's workers
  have hjob : JobHeap σ c.T c.sc.tbs c.sc.off ls c.H e.dmem := fun b hb => by
    have hb' : b ∈ c.H c.m0.dmem := by rw [← eH]; exact hb
    have h1 := S0.live b hb'
    have first : InRange b.1 b.2 b.1 := by simpa [InRange] using (hp.pre.2.2.1.2.2.1.2.2 b h1).2.2.2.2.1
    exact ⟨LC.live b h1 fun i hi e => (S0.job b.1 (.inr ⟨b, hb', first⟩)).1.2.2 i hi (.inr (by rw [← e]; exact first)),
      fun q hq => (LC.job_off hp hP hC (.inr ⟨b, hb', hq⟩)).2⟩
  obtain ⟨f1, f2, f3, f4, f5⟩ := F
  obtain ⟨σ', ls', ⟨r1, r2, r3, r4, r5, r6, r7⟩, hnew, hhole, hkept, hheap⟩ := A.runtime rfl rfl h0 LC.scratch f5
    (fun w hw _ q hq => ⟨fun hx => (S0.job q ((hiff q).1 hx)).1.2.2 w hw (.inl hq),
      fun hx => hs.scr q (cell_region hw hq) (stk q hx).1⟩) hjob rfl st.data rfl
  have rtm := LC.rt_gone
  have R : c.LateRt (c.HandW it) σ' ls' st.data.dmem := by
    refine ⟨r1, r2, fun p hx => rtm p (r5 p hx), fun i hi p hx => rtm p (r3 i hi p hx),
      ⟨r7.1.trans LC.threads.1, r7.2.trans LC.threads.2⟩,
      fun b hb hne => r4 b (LC.live b hb hne) fun i hi => LC.old_ne hp hb hne hi, fun b hb hnb p hx => ?_,
      fun p hg hm => hkept p (fun hx => hg (rtm p hx)) (LC.kept p hg hm),
      fun p hp0 hu => hhole p hp0 (LC.hole p hp0 hu), fun q hq => ?_, fun hT => ?_,
      LC.ids.of_same (fun hT q hq => pool q ⟨hT, .inr (.inl hq)⟩) ids⟩
    · by_cases hl : b ∈ σ.live
      · exact LC.fresh b hl hnb p hx
      · exact rtm p (r6 b hb hl p hx)
    · refine (same q (fun hx => hq (.inr (.inl hx))) (fun hx => hq (.inl (.inl (.inr (.inr (.inl hx.1))))))
        (fun hx => hq (.inl (.inl (.inr (.inr (.inr (.inr (.inl hx)))))))) fun hx =>
          hq (.inl (.inl (.inr (.inr (.inr (.inl hx))))))).trans (LC.mem q fun hx => hq (.inl hx))
    · exact (LC.woken hT).trans (Woken.of_kept fun q hq => pool q ⟨hT, .inr (.inl hq)⟩)
  refine ⟨_, ls', σ', f2.trans (by rw [hsp]), f4, ?_, R, fun hT => (L.words hT).keep fun q hq => pool q ⟨hT, .inl hq⟩,
    fun b hb hn => ?_, hheap, fun q ⟨b, hb, hx⟩ => ?_,
    ⟨List.Perm.refl _, (ProverAsm.Contract.Commit.BlockLog.blockLog_of_pre hp.pre).2.1⟩, ?_, h.words.half, ret,
    fun y hy => word ?_ (h.words.saved y hy), word (by decide) h.words.res, ?_⟩
  · have hb : reg st.data .rbp = reg s .rbp := (f3 .rbp rfl).trans hbp
    rw [hb]
    exact h.flag
  · by_cases hl : b ∈ σ.live
    · obtain ⟨i, hi, e⟩ := (L.new b hl hn).resolve_left List.not_mem_nil
      exact hnew b hb (.inr ⟨i, hi, e⟩)
    · exact hnew b hb (.inl hl)
  · rcases A.rep.1.2 b hb with h1 | h1
    · have h1 : b ∈ c.H e.dmem := h1
      rw [eH] at h1
      exact .inl ⟨b, h1, hx⟩
    · exact .inr (h1 q hx)
  · -- memory is the sink's effects on the entry's
    obtain ⟨d, d1, d2⟩ := A.rel
    refine ⟨d, d1, fun q hq => d2 q fun ⟨hx, hx'⟩ => hq ⟨hx, ?_⟩⟩
    rcases hx' with (hx' | hx' | hx') | hx'
    · obtain ⟨a1, a2⟩ := stk q hx'
      exact .inl (.inl (hp.scr_of a1 (notRet q a2)))
    · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨0, h0, .inl hx'⟩)))))
    · rcases gone q hx' with hx' | hx' | ⟨i, hi, hx'⟩
      · exact .inl (.inr (.inl hx'))
      · exact .inl (.inr (.inr (.inl hx')))
      · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx'⟩)))))
    · refine Classical.byContradiction fun hn => ?_
      have hx' : e.dmem.get? q ≠ c.m0.dmem.get? q := hx'
      have hr : ¬ InRange (rspOf c.m0) 8 q := fun hr => by
        refine hx' (Eq.trans (hsame q fun hx => ?_) (h.words.ret q hr))
        rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hx
        exact notRet q (by omega) hr
      refine hx' (LC.mem q fun hl => ?_)
      by_cases hi : q = it
      · exact hn (.inr (.inr (.inr hi)))
      · exact hn ((hl.free hp hr hi).imp_right fun h => h.imp_right .inl)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨p3, p4, p5, p6⟩ := h.words.plan
    refine ⟨p3, p4, fun y hy => word ?_ (p5 y hy), fun r hr l hl j hj => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp
    · refine Eq.trans ?_ (p6 r hr l hl j hj)
      have hj8 : j < 8 := by
        rw [ite_eq_left rfl, ProverAsm.Commit.X64.Keep.length_toBytes] at hj
        exact hj
      have hlt : 8 * (r * c.a.numNtts + l) + j < 8 * (c.a.windowRows * c.a.numNtts) := by
        have := Nat.mul_le_mul_right c.a.numNtts (Nat.succ_le_of_lt hr)
        rw [Nat.succ_mul] at this
        omega
      have hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts))
          (c.a.w + BitVec.ofNat 64 (8 * (r * c.a.numNtts + l)) + BitVec.ofNat 64 j) := by
        rw [po_off]
        exact ProverAsm.Runtime.inRange_ofLt hlt
      have g : IpGlob (c.deepDisp Stp S σ ls e) (c.ipArgs ev tb) _ st.data.dmem γ := A.rep.2.2.2
      refine (g.words _ (.inl ⟨_, Call.ip_win, hq⟩)).trans (hsame _ fun hx => ?_)
      exact (hp.window_facts.2.2 _ hq).1 (low hx)

/-- **The deep pass on this thread**, from 1149 to a stop, or to 1156 with the job's end. -/
theorem Call.DeepSet.inline (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hit : c.ItOk it) (hsh : c.OffShared it) (hs : c.PubShared it) (hi : c.InlShared it) (hc : c.CallerOff it)
    (hcp : c.CallerPool it) (hso : c.SinkOff it) (ht : c.ScratchTls it) (hw0 : c.a.w ≠ 0)
    (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N) (hb : ∀ q, (c.ipArgs ev tb).R q → c.IpByte q)
    (hk' : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code k')
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hL : ProverX64V3Clmul.Ntt.GatheredRun.RunLayersWide N0) (hlib : LoneLib c.rt (c.sc.tbs 0))
    (hstp : ∀ st, StpS st → Stp st)
    (hnull : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → Stp st) (hnl : c.a.numNtts ≤ 4096)
    (hsink : ProverAsm.Commit.X64.Keep.Sink.SinkSpecTo StpS c.rt Ss c.a.sink c.j c.J c.H) (hst : c.j.Steps) (hC : c.j.Composes c.J c.H)
    (h1 : Ss + 160 ≤ S) (h2 : c.rt.budget + 288 ≤ S) (h3 : c.rt.budget + N0 + 208 ≤ S) (hS : S + 1384 ≤ c.S)
    {st0 : MachineState} (h : c.DeepSet it ls σ st0.data) (hpc : st0.pc = Host.addrOf (k + 1149)) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ st.pc = Host.addrOf (k + 1156) ∧ reg st.data .rbx = it ∧
      ∃ bs ls' σ', c.EndAt it true bs ls' σ' st.data) st0 := by
  have S0 : SinkStart (c.sinkPart Ss) c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  have hpos : 0 < c.a.windowRows / 2 ^ c.a.blockLog c.T := Nat.div_pos
    (Nat.le_of_dvd hp.rows_pos (Nat.dvd_of_mod_eq_zero
      (ProverAsm.Contract.Commit.BlockLog.blockLog_of_pre hp.pre).2.1)) (Nat.two_pow_pos _)
  have low : ∀ {q}, InRange c.fbase 8 q → scratchRet c.m0 c.S q := fun hq =>
    hp.fr_stk (show InRange c.fbase 632 _ from Nat.lt_of_lt_of_le hq (by decide))
  have hmap : Mapped st0.data.dmem c.fbase 632 := fun i hi => by
    have hq := hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (a := c.fbase) (n := 632) (by decide) hi)
    exact h.late.core.kept _ (hp.stk_gone hs hq) (hp.stk_some hq)
  refine (di_enter hk hp.fr_nw hmap hpc h.rsp (by rw [h.tasks]; exact hpos)).bind
    fun ⟨e, pc⟩ ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ => ?_
  have e1 : pc = vtEntry deepInPlaceVtableLabel := e1
  subst e1
  have L : c.LateM it σ ls e.dmem := h.late.write hp hit hi hs hc hcp e9 fun q hq =>
    e10 q fun hx => hq (.inl (Nat.lt_of_lt_of_le hx (by decide)))
  have hj : ∀ q, JobByte c.J c.H c.m0.dmem q → e.dmem.get? q = c.m0.dmem.get? q := fun q hq =>
    (e10 q fun hx => (S0.stk q (low hx)).2 hq).trans (h.job q hq)
  have hE : c.DeepEnv e.dmem := h.env.keep fun i h40 hi _ => e10 _ fun hx => by
    have hx : InRange c.fbase 8 (c.fbase + BitVec.ofNat 64 i) := hx
    rw [NativeRustcX64.Sym.inRange_iff (by omega), po_add (by omega)] at hx
    omega
  have hR : c.RowsD e.dmem := fun r hr l hl j hj' => by
    refine (e10 _ fun hx => ?_).trans (h.rows r hr l hl j hj')
    rw [ProverAsm.Commit.X64.Keep.length_toBytes] at hj'
    have hlt : 8 * (r * c.a.numNtts + l) + j < 8 * (c.a.windowRows * c.a.numNtts) := by
      have := Nat.mul_le_mul_right c.a.numNtts (Nat.succ_le_of_lt hr)
      rw [Nat.succ_mul] at this
      omega
    refine (hp.window_facts.2.2 _ ?_).1 (low hx)
    show InRange _ _ (c.a.w + BitVec.ofNat 64 (8 * (r * c.a.numNtts + l)) + BitVec.ofNat 64 j)
    rw [po_off]
    exact ProverAsm.Runtime.inRange_ofLt hlt
  have H := Call.ip_run (S := S) L hp hP hi hso hs ht hN hb hk' hka hkf hkr hL hlib hstp hnull hnl hsink hst hC h.lt hw0 h1 h2 h3 hS e3
    hE hR hj
  refine (L.deepAlone hp hC H hsh hi hs hS e3 e4 e5 (by rw [e6]; exact h.tasks) (e8.trans h.df) hj).mono
    fun st h' => h'.imp_right fun ⟨γ, F, A⟩ => ⟨F.1.trans e2, ?_, ?_⟩
  · exact (F.2.2.1 .rbx rfl).trans ((e7 .rbx (by simp)).trans h.itr)
  · exact h.aloneEnd hp hP hC hs hS L e3 (e7 .rbp (by simp)) e10 F A

end

end

#guard_axioms Call.DeepSet.aloneEnd
#guard_axioms Call.DeepSet.inline

end ProverX64V3Clmul.Ntt.Transform
