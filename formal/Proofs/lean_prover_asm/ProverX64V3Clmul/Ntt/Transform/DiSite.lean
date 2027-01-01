module

public import ProverX64V3Clmul.Ntt.Deep.IpAloneEnd
public import ProverX64V3Clmul.Ntt.Transform.DpArgs
public import ProverX64V3Clmul.Ntt.Transform.DpPool
public import ProverX64V3Clmul.Ntt.Transform.LoRoom
import ProverAsm.Contract.Commit.BlockLog
import ProverAsm.Heavy

/-!
# `transform`'s deep pass, the inline call: its run at the site

The claim of all tasks is stated for a dispatch of one worker (`loneDisp`), at the closure's entry `e`.

- `lone_barFix`, `lone_place`: the places of the dispatch's own bytes and of the sink's.
- `Call.ip_run`: what the run needs (`IpRun`). `Call.LateM.deepAlone`: the run, from the closure's entry to its return.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.Deep (IpArgs IpAt IpRun IpFin Alone ip_alone)

set_option Elab.async false

@[expose] public section

/-- The deep pass's job. -/
def Call.deepJob [Kraken.Labels] (c : Call) : Job :=
  ⟨c.fr 128, addrOf deepInPlaceVtableLabel, c.a.windowRows / 2 ^ c.a.blockLog c.T, vtEntry deepInPlaceVtableLabel⟩

/-- **The dispatch of one worker** for the deep pass's closure, entered at `e` with `S` bytes of stack. -/
abbrev Call.deepDisp [Kraken.Labels] (c : Call) (Stp : MachineState → Prop) (S : Nat) (σ : RtState) (ls : Nat → BitVec 64 × Nat)
    (e : MachineData) : Disp :=
  loneDisp c.rt S c.sc.tbs c.sc.off c.deepJob c.cell σ ls e Stp

/-- The sink's places and blocks. -/
abbrev Call.sinkPart [Kraken.Labels] (c : Call) (Ss : Nat) : SinkParts Unit :=
  siteParts Unit Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk

/-- The claim of all tasks. -/
abbrev Call.deepClaim (c : Call) : Claim := ⟨0, c.a.windowRows / 2 ^ c.a.blockLog c.T, 0⟩

end

public section

/-- The pool's bytes of the dispatch of one worker are apart from what its claim may change. -/
theorem lone_barFix [Kraken.Labels] {Stp : MachineState → Prop} {rt : Runtime} {S off : Nat} {tbs : Nat → BitVec 64} {cell : BitVec 64}
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {e : MachineData} {job : Job}
    (R : LoneRoom rt S tbs off cell σ lines e) : BarFix (loneDisp rt S tbs off job cell σ lines e Stp) := by
  have E := R.entryOk (job := job) (stop := Stp)
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun l hl hne q hq => (R.got_free hl hne hq).2.2.2.1⟩
  · obtain ⟨h1, h2, h3, h4⟩ := E.bar q hq
    exact ⟨fun h => h1 (.inr h), h2, h3, h4⟩
  · obtain ⟨h1, h2, h3⟩ := E.fix q hq
    exact ⟨fun h => h1 (.inr h), h2, h3⟩

section
variable [Host] {Stp StpS : MachineState → Prop} {S Ss : Nat} {c : Call} {it ev tb : BitVec 64} {W : BitVec 64 → Prop} {σ : RtState}
  {ls : Nat → BitVec 64 × Nat} {e : MachineData} {Bad : BitVec 64 → Prop} {k ka kf kr N0 : Nat}

/-- **The job's bytes are off the runtime's state** at each record of the runtime. -/
theorem Call.LateRt.job_off (L : c.LateRt W σ ls e.dmem) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hC : c.j.Composes c.J c.H) {q : BitVec 64} (hq : JobByte c.J c.H c.m0.dmem q) :
    ¬ c.RtGone q ∧ OffRt σ c.T c.sc.tbs c.sc.off ls q := by
  have S0 : SinkStart (c.sinkPart Ss) c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  obtain ⟨⟨o1, o2, o3⟩, -⟩ := S0.job q hq
  have hm : (c.m0.dmem.get? q).isSome := by
    rcases hq with hq | ⟨b, hb, hq⟩
    · exact hC.mapped _ _ S0.inv hq
    · exact BarFix.mapped (hp.pre.2.2.1.2.2.1.2.2 b (S0.live b hb)).1 hq
  have hg : ¬ c.RtGone q := by
    rintro (hx | hx | ⟨i, hi, hx⟩)
    · exact o1 hx
    · exact ProverAsm.Runtime.not_none_of_some hm hx
    · exact o3 i hi (.inr hx)
  exact ⟨hg, fun h => hg (L.own q h), o2, fun i hi h => h.elim (fun h => o3 i hi (.inl h)) fun h =>
    hg (L.lines i hi q h)⟩

/-- **The places of the sink's bytes** for the dispatch of one worker. -/
theorem lone_place {job : Job} (L : c.LateRt W σ ls e.dmem) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hC : c.j.Composes c.J c.H) (hs : c.PubShared it) (hS : S + 1384 ≤ c.S) (hsp : rspOf e = c.fbase)
    (hj : ∀ q, JobByte c.J c.H c.m0.dmem q → e.dmem.get? q = c.m0.dmem.get? q) :
    JobPlace (loneDisp c.rt S c.sc.tbs c.sc.off job c.cell σ ls e Stp) (c.sinkPart Ss) := by
  have S0 : SinkStart (c.sinkPart Ss) c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  obtain ⟨_, _, -, -, -, -, h0⟩ := hp.topo
  have R := L.loneRoom hp hs hS hsp
  obtain ⟨eH, hiff⟩ := jobByte_same S0.reads hj
  have eH : c.H e.dmem = c.H c.m0.dmem := eH
  have stat : ∀ {q}, DispatchStatics c.cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q →
      DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := fun h => by
    rcases h with (h | h | h) | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
  refine ⟨fun q hq => ?_, fun q hq _ => ?_, fun b hb => ?_, fun b hb q hin hf => ?_, fun q hq => ?_⟩
  · have hq : JobByte c.J c.H c.m0.dmem q := (hiff q).1 hq
    obtain ⟨hg, o1, o2, o3⟩ := L.job_off hp hP hC hq
    obtain ⟨-, h2, -⟩ := S0.job q hq
    have hm : (e.dmem.get? q).isSome := by
      refine Option.isSome_iff_ne_none.mpr fun hn => hg (L.rt_gone q (.inr (.inl ?_)))
      rw [hn]
      rfl
    obtain ⟨f1, f2⟩ := R.free (job := job) (.inl fun h => (S0.stk q (hp.lone_stk hS hsp h)).2 hq)
      (fun h => h2 (.inr (.inr (.inr (.inl h))))) fun h => LoneRoom.slot_got h o2
    obtain ⟨f3, f4⟩ := LoneRoom.off_mem (e := e) (tbs := c.sc.tbs) (off := c.sc.off) (σ := σ) (lines := ls)
      ⟨o1, o2, fun i hi => o3 i (by omega)⟩ hm
    exact ⟨f1, hm, fun h => f3 (src_iff.1 h), f2, f4⟩
  · have hq : JobByte c.J c.H c.m0.dmem q := (hiff q).1 hq
    obtain ⟨-, -, o2, -⟩ := L.job_off hp hP hC hq
    obtain ⟨-, h2, -⟩ := S0.job q hq
    exact R.unfixed (fun h => (S0.stk q (hp.lone_stk hS hsp h)).2 hq) (fun h => h2 (stat h)) o2
  · have hb : b ∈ c.H c.m0.dmem := by rw [← eH]; exact hb
    have h1 := S0.live b hb
    have first : InRange b.1 b.2 b.1 := by simpa [InRange] using (hp.pre.2.2.1.2.2.1.2.2 b h1).2.2.2.2.1
    exact L.live b h1 fun i hi e => (S0.job b.1 (.inr ⟨b, hb, first⟩)).1.2.2 i hi (.inr (by rw [← e]; exact first))
  · obtain ⟨h1, h2, h3⟩ := S0.fresh q hf
    have hns : ¬ LoneStk S e q := fun h => (S0.stk q (hp.lone_stk hS hsp h)).1 hf
    have hg : GotApart q 1 := fun l hl i hi h => L.rt.2.2.2.1 b hb l hl i hi (by rw [BarFix.one h]; exact hin)
    obtain ⟨f1, f2⟩ := R.free (job := job) (.inl hns) (fun h => h1 (.inr (.inr (.inr (.inl h)))))
      fun h => LoneRoom.slot_got h hg
    exact ⟨f1, f2, R.unfixed hns (fun h => h1 (stat h)) hg⟩
  · refine S0.src q (L.rt_gone q ?_)
    rcases src_iff.1 hq with h | h | ⟨i, hi, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · have hi : i < 1 := hi
      exact .inr (.inr ⟨i, by omega, h⟩)

/-- **What the run needs**, at the closure's entry `e`. -/
theorem Call.ip_run (L : c.LateM it σ ls e.dmem) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hi : c.InlShared it) (hso : c.SinkOff it) (hs : c.PubShared it) (ht : c.ScratchTls it)
    (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N) (hb : ∀ q, (c.ipArgs ev tb).R q → c.IpByte q)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code k)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hL : ProverX64V3Clmul.Ntt.GatheredRun.RunLayersWide N0) (hlib : LoneLib c.rt (c.sc.tbs 0))
    (hstp : ∀ st, StpS st → Stp st)
    (hnull : ∀ st, ClaimNull (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → Stp st) (hnl : c.a.numNtts ≤ 4096)
    (hsink : ProverAsm.Commit.X64.Keep.Sink.SinkSpecTo StpS c.rt Ss c.a.sink c.j c.J c.H) (hst : c.j.Steps) (hC : c.j.Composes c.J c.H)
    (hlt : c.ds < c.a.N) (hw0 : c.a.w ≠ 0) (h1 : Ss + 160 ≤ S) (h2 : c.rt.budget + 288 ≤ S)
    (h3 : c.rt.budget + N0 + 208 ≤ S) (hS : S + 1384 ≤ c.S) (hsp : rspOf e = c.fbase) (he : c.DeepEnv e.dmem)
    (hr : c.RowsD e.dmem) (hj : ∀ q, JobByte c.J c.H c.m0.dmem q → e.dmem.get? q = c.m0.dmem.get? q) :
    IpRun Stp (c.deepDisp Stp S σ ls e) (c.ipArgs ev tb) k ka kf kr N0 (c.sinkPart Ss) Bad c.deepClaim e := by
  have S0 : SinkStart (c.sinkPart Ss) c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  have R := L.core.loneRoom hp hs hS hsp
  obtain ⟨_, _, -, -, -, -, h0⟩ := hp.topo
  obtain ⟨g1, g2, g3, g4⟩ := hp.geo
  have hpos : 0 < c.a.windowRows / 2 ^ c.a.blockLog c.T := Nat.div_pos
    (Nat.le_of_dvd hp.rows_pos (Nat.dvd_of_mod_eq_zero
      (ProverAsm.Contract.Commit.BlockLog.blockLog_of_pre hp.pre).2.1)) (Nat.two_pow_pos _)
  refine { site := ?_, place := lone_place L.core hp hP hC hs hS hsp hj, reads := S0.reads, comp := hC, steps := hst
           sink := hsink.mono hstp, lib := hlib, stop := fun _ h => h, co := ⟨hpos, Nat.le_refl _, Nat.zero_lt_one⟩
           start := rfl, first := rfl, rsp := rfl }
  refine Call.ip_at (D := c.deepDisp Stp S σ ls e) (P := c.sinkPart Ss) hp hP hlt hw0 ht hN hk hka hkf hkr hL R.entryOk
    (lone_barFix R) hnl hnull rfl (show 1 ≤ c.T by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    h1 h2 h3 (fun w _ => ?_) (fun q hq => ?_) hb (fun q hq => Call.ip_rsGot hp hP hi ht hN hq) (fun q hq => ?_)
    (fun q hq => L.ip_in hp hP hi hso ht hN hb hq) he hr
    (jobByte_same S0.reads hj).1
  · show S ≤ (rspOf e).toNat ∧ (rspOf e).toNat + 8 ≤ 2 ^ 64
    rw [hsp, g4]
    omega
  · have h := R.stacks hq
    refine (hP.1 q (hp.lone_stk hS hsp ?_)).1
    unfold LoneStk
    omega
  · obtain ⟨b1, b2, b3, b4, b5, -, -, b8⟩ := hb q hq
    rcases b8 with b8 | ⟨l, hl, hx⟩
    · have h : ¬ LoneStk S e q ∨ (rspOf e).toNat + 8 ≤ q.toNat := by
        by_cases h : LoneStk S e q
        · have := (b1 (hp.lone_stk hS hsp h)).1
          rw [hsp]
          exact .inr (by omega)
        · exact .inl h
      obtain ⟨a1, a2, a3, a4, a5⟩ := L.core.lone_byte (Stp := Stp) (job := c.deepJob) hp hs hS hsp h b4 b8 (not_gone b2 b5 b3) b3 b5
      exact ⟨a1, a2, fun h => a3 (src_iff.1 h), a4, a5⟩
    · have hsym : l ∈ runtimeSyms ∧ l ≠ "__tls_get_addr" := by
        simp only [ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [runtimeSyms], by decide⟩
      obtain ⟨a1, a2, a3, a4, a5⟩ := R.got_free (job := c.deepJob) (stop := Stp) hsym.1 hsym.2 hx
      exact ⟨a1, a2, fun h => a3 (src_iff.1 h), a4, a5⟩

/-- **The deep pass's closure on this thread**, from its entry on all tasks to a stop, or to its return. -/
theorem Call.LateM.deepAlone (L : c.LateM it σ ls e.dmem) (hp : Pre c) (hC : c.j.Composes c.J c.H)
    (H : IpRun Stp (c.deepDisp Stp S σ ls e) (c.ipArgs ev tb) k ka kf kr N0 (c.sinkPart Ss) Bad c.deepClaim e)
    (hsh : c.OffShared it) (hi : c.InlShared it) (hs : c.PubShared it) (hS : S + 1384 ≤ c.S) (hsp : rspOf e = c.fbase)
    (hdi : reg e .rdi = c.fr 128) (hsi : reg e .rsi = 0)
    (hdx : (reg e .rdx).toNat = c.a.windowRows / 2 ^ c.a.blockLog c.T) (hdf : e.df = false)
    (hj : ∀ q, JobByte c.J c.H c.m0.dmem q → e.dmem.get? q = c.m0.dmem.get? q) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ ∃ γ, IpFin (c.deepDisp Stp S σ ls e) c.deepClaim e (γ.tok 0) st ∧
      Alone (c.deepDisp Stp S σ ls e) (c.ipArgs ev tb) k ka kf (c.sinkPart Ss) c.m0.dmem c.deepClaim e
        (c.a.windowRows / 2 ^ c.a.blockLog c.T) γ st.data.dmem) ⟨e, vtEntry deepInPlaceVtableLabel⟩ := by
  have hPR := L.ready hp hsh hi
  obtain ⟨hst, hal⟩ := hp.callee_ok (N := S) (by omega) hsp fun q hq =>
    L.core.kept q (hp.stk_gone hs hq) (hp.stk_some hq)
  obtain ⟨-, inv, ready⟩ := hp.job_ready hC hj
  refine ip_alone H ⟨hdi, by rw [hsi]; rfl, hdx, hst, hal, fun _ _ hx => hx, hPR.1.2.2.1, trivial, trivial, hdf⟩
    (fun h => h.elim) rfl inv ready fun q hq => hj q ((jobByte_same H.reads hj).2 q |>.1 hq)

end

end

#guard_axioms lone_place
#guard_axioms Call.ip_run
#guard_axioms Call.LateM.deepAlone

end ProverX64V3Clmul.Ntt.Transform
