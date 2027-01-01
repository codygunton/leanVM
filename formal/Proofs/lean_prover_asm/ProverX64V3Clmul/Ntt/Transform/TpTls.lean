module

import ProverAsm.Runtime.X64.CallRuleTac
public import ProverX64V3Clmul.Ntt.Transform.TpLate
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Transform.TpAfter
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# `transform`: the gathered passes' call of `__tls_get_addr` after a transpose

`Call.s438t`: from directive 438 with the record `Call.Late` to 439. `Call.tls_site` (`Tls1.lean`) cannot serve: it
starts from the runtime state of `transform`'s entry, and after a transpose the runtime is at another one.

RAX is the thread's block again (ghost `47`, equal to ghost `30`, which the transpose's own call gave). The record holds
after the call, at the runtime state that the call leaves.

`Call.InlT.toEnd` and `Call.PoolT.toEnd` run the transpose's two paths to `Call.TpEnd`: 439, or past the passes (820),
with the record.

**The premise** `Call.InTaskTls` is what `TransformPre` does not say: `IN_TASK`'s `tls_index` is in place at the entry
and is none of the bytes that may differ after the transpose, nor in the source's record. `Call.Entry.of_pre`
(`WholePre.lean`) gives it from `TransformPreOnce`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.Transpose (tlmStack)

set_option Elab.async false

@[expose] public section

/-- **After the gathered passes' `__tls_get_addr`** (directive `439`) after a transpose: `c438t`'s registers and words,
RAX the thread's block (ghost `47`). -/
def c439t : Cut2 :=
  teBase 1 439 [(.rax, .var 47), (.rbx, itS), (.rbp, .var 21), (.r12, .var 2), (.r14, .lit 1)]
    [⟨7, 0, 1, .lit 0⟩, ⟨0, 320, 8, .ptr 3 16⟩]

sym_walk w438t := run AdditiveNttF64Transform.code jt [439] c438t.i c438t.S

theorem w438t_0 : callOk2 [] [(.rax, 47)] [] c438t c439t 8 w438t.S0 dirtyG [] [] = true := by
  decide +kernel

theorem w438t_cov : (c438t.dirty ++ dirtyG ++ []).all (covered [] (exOf [(.rax, 47)] []) c438t c439t) = true := by
  decide +kernel

/-- RSP and RDI at the callee's entry. -/
theorem w438t_regs : w438t.S0.reg .rsp = some (.ptr 0 0) ∧
    w438t.S0.reg .rdi = some (.label inTaskTlsIndexLabel) := by
  decide +kernel

/-- The ghosts after the call but RAX's are those before it. -/
theorem gC_47 [Host] {A : Cut2} {k : Nat} {g : Nat → BitVec 64} {d d2 : MachineData} {j : Nat} (hj : j ≠ 47) :
    gC [] [(.rax, 47)] [] (A.envAt k g d) d2 j = g j := by
  have e : ((47 : Nat) == j) = false := beq_eq_false_iff_ne.mpr (Ne.symm hj)
  unfold gC
  simp only [List.find?, e]
  rfl

/-- **`IN_TASK`'s `tls_index` at the entry**: in place, not in the source's record, and none of the bytes that may
differ after the transpose. -/
structure Call.InTaskTls [Kraken.Labels] (c : Call) (it : BitVec 64) : Prop where
  index : TlsIndexAt c.m0.dmem (addrOf inTaskTlsIndexLabel)
  source : ∀ q, InRange (addrOf inTaskTlsIndexLabel) 16 q → ¬ InRange (reg c.m0 .r8) 32 q
  off : ∀ q, InRange (addrOf inTaskTlsIndexLabel) 16 q → ¬ c.LateW it q

section
variable [Host]

/-- **At directive 439 after a transpose**, with the record. -/
def Call.At439t (c : Call) (k : Nat) (it : BitVec 64) (s : MachineState) : Prop :=
  ∃ g σ ls, At2 k c.m0 fsz c.Out (fun _ _ => False) c439t (fun g d => c.TiledAt it g d ∧ g 47 = g 30) g s
    (rtRel c.RtGone) ∧ c.Late it σ ls s.data.dmem

/-- **At directive 820 after a transpose**, no gathered pass, with the record. -/
def Call.At820t (c : Call) (k : Nat) (it : BitVec 64) (s : MachineState) : Prop :=
  ∃ g σ ls, At2 k c.m0 fsz c.Out (fun _ _ => False) c820t (c.TiledAt it) g s (rtRel c.RtGone) ∧
    c.Late it σ ls s.data.dmem

/-- **The end of the transpose's part**: at 439 if the plan has a gathered pass, else at 820. -/
def Call.TpEnd (c : Call) (k : Nat) (it : BitVec 64) (s : MachineState) : Prop :=
  (c.a.start < planDeepStart c.T c.a.N c.a.numNtts c.a.start ∧ c.At439t k it s) ∨
    (planDeepStart c.T c.a.N c.a.numNtts c.a.start ≤ c.a.start ∧ c.At820t k it s)

end

end

public section

section
variable [Host] {k : Nat} {c : Call} {Sc S' : Nat} {it tb : BitVec 64}

/-- **The record across a call of the runtime** that gives it nothing and keeps the live blocks, with `Sc` bytes of
stack below the frame. -/
theorem Call.Late.rtCall {σ σ2 : RtState} {ls : Nat → BitVec 64 × Nat} {m m2 : MachineData}
    (h : c.Late it σ ls m.dmem) (hp : Pre c) (hrl : ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start)
    (hsh : c.OffShared it) (hin : c.InlShared it) (hs : c.PubShared it) (hSc : Sc + 624 ≤ c.S)
    (hsp : rspOf m = c.fbase) (hpost : RtPost c.rt Sc σ σ2 (fun _ => False) m m2) (hlive : σ2.live = σ.live)
    (hhk : HoleKept m m2) : c.Late it σ2 ls m2.dmem := by
  have hC := h.core
  have hstk : ∀ q, scratch m Sc q → scratchRet c.m0 c.S q := fun q hq =>
    (hp.callee_stk hSc hsp (BarFix.toRet hq)).1
  have none_gone : ∀ q, (m.dmem.get? q).isNone → c.RtGone q := fun q hq => by
    refine Classical.byContradiction fun hn => ProverAsm.Runtime.not_none_of_some (hC.kept q hn ?_) hq
    cases hm : c.m0.dmem.get? q with
    | none => exact absurd (.inr (.inl (by unfold Unm; rw [hm]; rfl))) hn
    | some v => rfl
  have reads : ∀ q, PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off m.dmem q → (m.dmem.get? q).isSome →
      m2.dmem.get? q = m.dmem.get? q := fun q hq hm => hpost.frame q fun hx => by
    obtain ⟨h1, h2⟩ := h.reads_off hp hsh hin hs hq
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
  refine ⟨⟨⟨hpost.rtAt, hR2.1.2.2.2.1, fun q hq => ?_, hC.lines,
    ⟨hpost.threads.1.trans hC.threads.1, hpost.threads.2.trans hC.threads.2⟩,
    fun b hb hne => by rw [hlive]; exact hC.live b hb hne, fun b hb => by rw [hlive] at hb; exact hC.fresh b hb,
    fun q hg hm => hpost.keep.getRt (fun ho => hg (hC.own q ho)) (hC.kept q hg hm),
    fun p h1 h2 => hhk p h1 (hC.hole p h1 h2), fun q hq => ?_, fun hT => (hC.woken hT).trans (Woken.of_kept
      fun q hq => reads q (.inl (.inl ⟨hT, .inr (.inl hq)⟩)) (there q ⟨hT, .inr (.inl hq)⟩)), hR2.2.2.2.2⟩,
    hC.out.keep hp hrl fun q hq => hpost.frame q fun hx => ?_⟩,
    fun hT => (h.words hT).keep fun q hq => reads q (.inl (.inl ⟨hT, .inl hq⟩)) (there q ⟨hT, .inl hq⟩),
    fun b hb => h.new b (by rw [← hlive]; exact hb)⟩
  · rcases hpost.owns q hq with hx | hx | hx
    · exact hC.own q hx
    · exact none_gone q hx
    · exact hx.elim
  · refine (hpost.frame q fun hx => hq ?_).trans (hC.mem q hq)
    rcases hx with hx | hx | hx | hx
    · exact .inr (.inr (.inr (.inl (hC.own q hx))))
    · exact .inr (.inr (.inl (hstk q hx)))
    · exact hx.elim
    · exact .inr (.inr (.inr (.inl (none_gone q hx))))
  · obtain ⟨w1, w2⟩ := hp.window_quiet hin hq
    rcases hx with hx | hx | hx | hx
    · exact w1 (hC.own q hx)
    · exact w2 (hstk q hx)
    · exact hx
    · exact w1 (none_gone q hx)

/-- **The gathered passes' call of `__tls_get_addr` after a transpose**, from 438 to 439, under the callee's contract
for `Sc` bytes of stack. No stop is on the way. -/
theorem Call.s438t (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hsh : c.OffShared it)
    (hs : c.PubShared it) (hin : c.InlShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) (hti : c.InTaskTls it)
    (hSc : Sc + 624 ≤ c.S) (htls : TlsGetAddrSpec c.rt Sc tb) (hplt : PltJmp "__tls_get_addr")
    (he : it = tb + addrOf inTaskDtpoffLabel) {g : Nat → BitVec 64} {s : MachineState} {σ : RtState}
    {ls : Nat → BitVec 64 × Nat}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c438t (c.TiledAt it) g s (rtRel c.RtGone))
    (hL : c.Late it σ ls s.data.dmem) : Eventually (step1 Host.exe) (c.At439t k it) s := by
  have hT := hA.p
  have hrl := hT.plan.noLanes
  have h17 : g 17 = c.fbase := by
    show g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have h8 : g 8 = reg c.m0 .r8 := hA.fixed.regs .r8
  have h30 : g 30 = tb := by
    have e : g 30 + addrOf inTaskDtpoffLabel = tb + addrOf inTaskDtpoffLabel := (hT.tls.trans hT.addr).trans he
    have := congrArg (fun x : BitVec 64 => x - addrOf inTaskDtpoffLabel) e
    simpa only [BitVec.add_sub_cancel] using this
  have hw : writesWithin w438t.S0 dirtyG = true := by
    have := w438t_0
    simp only [callOk2, Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  have r0 : (c438t.envAt k g s.data).regions[0]? = some (g 17, fsz + 8) := rfl
  refine At2.walk (cuts := [439]) (jt := jt) hk hA w438t ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  -- the callee's entry
  have hk1 : Kept s.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hL1 : c.Late it σ ls st1.data.dmem := hL.write hp hrl hit hin hs hc hcp hk1
    ((hm.sameOutside_within hA.wf hw).mono fun a ha => Call.wd_of_lim (k := k) (A := c438t) rfl h17 h8 hT.addr ha)
  have hC := hL1.core
  have hsp : rspOf st1.data = c.fbase := by
    have h0 : rspOf st1.data = (c438t.envAt k g s.data).base 0 + BitVec.ofInt 64 0 := hm.regs .rsp _ w438t_regs.1
    rw [h0, Env.base_eq r0, h17, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hdi : reg st1.data .rdi = addrOf inTaskTlsIndexLabel := hm.regs .rdi _ w438t_regs.2
  have stk : ∀ q, scratchRet st1.data Sc q → scratchRet c.m0 c.S q := fun q hq => (hp.callee_stk hSc hsp hq).1
  have hpre : RtPre c.rt Sc σ st1.data := by
    refine ⟨(hp.callee_ok hSc hsp fun q hq => hC.kept q (hp.stk_gone hs hq) (hp.stk_some hq)).1, hC.rt.1, hC.rt.2.1,
      fun q hq ho => hp.stk_gone hs (stk q hq) (hC.own q ho), hC.rt.2.2, fun l hl i hi hq => ?_⟩
    exact hp.pre.2.2.1.2.2.2.2.2 l hl i hi (stk _ hq)
  -- the `tls_index` is the entry's
  have idx : ∀ i < 16, st1.data.dmem.get? (addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 i) := fun i hi =>
    hC.mem _ (hti.off _ (ProverAsm.Runtime.inRange_ofLt hi))
  obtain ⟨im, inw, iw⟩ := hti.index
  have hmap : Mapped st1.data.dmem (addrOf inTaskTlsIndexLabel) 16 := fun i hi => by
    rw [idx i hi]
    exact im i hi
  have hw0 : WordAt st1.data.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 := iw.of_agree fun i hi => by
    have := idx (8 + i) (by omega)
    rwa [← po_off] at this
  -- a byte of the cut's regions
  have byte : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c438t.envAt k g s.data).regions[r]? = some (b, n) → ∀ i < n,
      InRegions c.regs (b + BitVec.ofNat 64 i) ∨ b + BitVec.ofNat 64 i = it := fun r b n hb i hi => by
    by_cases hr : r ∈ c438t.born
    · have hr : r ∈ [7] := hr
      obtain rfl := List.mem_singleton.mp hr
      have h7 : (c438t.envAt k g s.data).regions[7]? = some (g 81, 1) := rfl
      have hb1 : (g 81, 1) = (b, n) := Option.some.inj (h7.symm.trans hb)
      cases hb1
      obtain rfl : i = 0 := by omega
      exact .inr ((BitVec.add_zero _).trans hT.addr)
    · exact .inl (Classical.not_not.mp (hA.outer r b n hb hr i hi))
  have off1 : ∀ q, InRegions c.regs q ∨ q = it → ¬ c.σ.own q ∧ ¬ scratch st1.data Sc q := by
    rintro q (hq | rfl)
    · obtain ⟨h1, h2⟩ := hp.regs_off harg hSc hq
      refine ⟨h1, fun hx => h2 ?_⟩
      have hx : InRange (rspOf st1.data - BitVec.ofNat 64 Sc) Sc q := hx
      rw [hsp] at hx
      exact hx
    · exact ⟨hit.2.1, fun hx => hc.itStack (stk _ (BarFix.toRet hx))⟩
  have gone : ∀ q, InRegions c.regs q ∨ q = it → ¬ c.RtGone q := fun q hq =>
    hp.regs_gone hit hin hs hc (off1 q hq).1 hq
  refine Eventually.mono (At2.call (B := c439t) (H' := fun _ _ => False)
    (P' := fun g d => (c.TiledAt it g d ∧ g 47 = g 30) ∧ ∃ σ2, c.Late it σ2 ls d.dmem) hA hm hpc
    (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σ)
    ⟨hpre, by rw [hdi]; exact hmap, by rw [hdi]; exact inw, by call_rule (hm.df.trans hT.df)⟩ rfl
    (Rc := fun a => σ.own a ∨ scratch st1.data Sc a ∨ (fun _ => False) a ∨ (st1.data.dmem.get? a).isNone) w438t_0
    fun st2 ⟨⟨σ2, hpost, hlive, hrax, hhk⟩, hdf2⟩ => ?_)
    fun s2 hB => ⟨_, hB.p.2.choose, ls, { hB with p := hB.p.1 }, hB.p.2.choose_spec⟩
  have gs : ∀ j, j ≠ 47 → gC [] [(.rax, 47)] [] (c438t.envAt k g s.data) st2.data j = g j := fun j hj => gC_47 hj
  have hax : gC [] [(.rax, 47)] [] (c438t.envAt k g s.data) st2.data 47 = tb := by
    have h47 : gC [] [(.rax, 47)] [] (c438t.envAt k g s.data) st2.data 47 = reg st2.data .rax := rfl
    rw [h47, hrax, hdi, hw0.2]
    exact BitVec.add_zero _
  have hstk : gC [] [(.rax, 47)] [] (c438t.envAt k g s.data) st2.data 17 + 632#64 =
      gC [] [(.rax, 47)] [] (c438t.envAt k g s.data) st2.data 19 := by
    rw [gs 17 (by decide), gs 19 (by decide)]
    exact hT.stk
  have hdtp : gC [] [(.rax, 47)] [] (c438t.envAt k g s.data) st2.data 30 + addrOf inTaskDtpoffLabel =
      gC [] [(.rax, 47)] [] (c438t.envAt k g s.data) st2.data 81 := by
    rw [gs 30 (by decide), gs 81 (by decide)]
    exact hT.tls
  refine ⟨CallEff.of_rt (Rel := c.RtGone) hpost (KeptOff.rel hC.kept) (fun a h => .inl (hC.own a h))
      (fun a h => .inl fun hr => gone a (.inl hr) h) (fun a h => .inl fun hr => (off1 a (.inl hr)).2 h)
      (fun _ h => h.elim) (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
    fun x hx => absurd hx List.not_mem_nil, fresh2_none (by decide), tp_alias (B := c439t) rfl rfl hstk hdtp,
    fun q hq => absurd hq List.not_mem_nil, fun a h => ?_,
    ⟨⟨hdf2, hT.plan.congr fun j hj _ => gs j (by omega), (gs 81 (by decide)).trans hT.addr, hstk, hdtp⟩, ?_⟩, σ2,
    hL1.rtCall hp hrl hsh hin hs hSc hsp hpost hlive hhk⟩
  · rcases h with h | h | h
    · exact gone _ (byte r b n hr i hi) (hC.own _ h)
    · exact (off1 _ (byte r b n hr i hi)).2 h
    · exact h
  · rcases covered_cov (H' := fun _ => False) (gC_gok _ _ _ _ _) w438t_cov (fun _ h => h) a h with h | h
    · exact .inl h
    · exact h.elim
  · rw [hax, gs 30 (by decide), h30]

/-- **From 438 or 820 with the record** to the end of the transpose's part, the code's writes since the record given. -/
theorem Call.toEnd (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hsh : c.OffShared it)
    (hs : c.PubShared it) (hin : c.InlShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) (hti : c.InTaskTls it)
    (hSc : Sc + 624 ≤ c.S) (htls : TlsGetAddrSpec c.rt Sc tb) (hplt : PltJmp "__tls_get_addr")
    (he : it = tb + addrOf inTaskDtpoffLabel) {s : MachineState} {d : DataMem}
    (hL : ∃ σ ls, c.Late it σ ls d)
    (h : (c.a.start < planDeepStart c.T c.a.N c.a.numNtts c.a.start ∧ c.LandsR k c.RtGone c438t (c.TiledAt it) s) ∨
      (planDeepStart c.T c.a.N c.a.numNtts c.a.start ≤ c.a.start ∧ c.LandsR k c.RtGone c820t (c.TiledAt it) s))
    (hk1 : Kept d s.data.dmem) (hs1 : SameOutside d s.data.dmem (c.WD it)) :
    Eventually (step1 Host.exe) (c.TpEnd k it) s := by
  obtain ⟨σ, ls, hL⟩ := hL
  rcases h with ⟨h1, g, hA⟩ | ⟨h1, g, hA⟩
  · have hL1 := hL.write hp hA.p.plan.noLanes hit hin hs hc hcp hk1 hs1
    exact (Call.s438t hp hk hit harg hsh hs hin hc hcp hti hSc htls hplt he hA hL1).mono fun _ h => .inl ⟨h1, h⟩
  · exact .done _ (.inr ⟨h1, g, σ, ls, hA, hL.write hp hA.p.plan.noLanes hit hin hs hc hcp hk1 hs1⟩)

/-- **The inline path of the transpose** (424) to 439 or 820, with the record. -/
theorem Call.InlT.toEnd {kt : Nat} (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    (hkt : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code kt)
    (hcal : ProverX64V3Clmul.Ntt.Transpose.TlmCallees c.rt S' (c.sc.tbs 0)) (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    (hsh : c.OffShared it) (hs : c.PubShared it) (hin : c.InlShared it) (ht : c.ScratchTls it) (hc : c.CallerOff it)
    (hcp : c.CallerPool it) (hti : c.InTaskTls it) (hS : tlmStack S' + 624 ≤ c.S)
    (htls : TlsGetAddrSpec c.rt Sc tb) (hplt : PltJmp "__tls_get_addr") (he : it = tb + addrOf inTaskDtpoffLabel)
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c424 (c.InlT Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun s' => AtStop s' ∨ c.TpEnd k it s') s := by
  refine (Call.InlT.to438 hk hkt hcal hp hit harg hSc hsh hs hin ht hc hS hA).bind fun s1 h => ?_
  rcases h with h | ⟨σ, st, hI, h1, h2, h3⟩
  · exact .done _ (.inl h)
  · exact (Call.toEnd hp hk hit harg hsh hs hin hc hcp hti hSc htls hplt he (hI.late hp hSc hsh hin hS hA) h1 h2
      h3).mono fun _ h => .inr h

/-- **The pool's path of the transpose** (305) to 439 or 820, with the record. -/
theorem Call.PoolT.toEnd {kt kr ka kf S : Nat} (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    (hkt : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code kt)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    (hsh : c.OffShared it) (hs : c.PubShared it) (hv : c.TpShared it) (hin : c.InlShared it) (ht : c.ScratchTls it)
    (hc : c.CallerOff it) (hcp : c.CallerPool it) (hti : c.InTaskTls it) (hS : S + drainFrame + 624 ≤ c.S)
    (hroom : c.rt.budget + 304 ≤ S) (hd : DrainSpecMachine c.rt S c.cell c.sc.off)
    (htls : TlsGetAddrSpec c.rt Sc tb) (hplt : PltJmp "__tls_get_addr") (he : it = tb + addrOf inTaskDtpoffLabel)
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c305 (c.PoolT Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun s' => AtStop s' ∨ c.TpEnd k it s') s := by
  refine (Call.PoolT.to438 hk hkt hkr hka hkf hp hit harg hSc hsh hs hv hin ht hc hcp hS hroom hd hA).bind
    fun s1 h => ?_
  rcases h with h | ⟨σ, m, st, st1, hI, hrel, h1, h2, h3⟩
  · exact .done _ (.inl h)
  · exact (Call.toEnd hp hk hit harg hsh hs hin hc hcp hti hSc htls hplt he (hI.late hp hSc hsh hin hs hS hA hrel) h1 h2
      h3).mono fun _ h => .inr h

end

end

#guard_axioms Call.s438t
#guard_axioms Call.InlT.toEnd
#guard_axioms Call.PoolT.toEnd

end ProverX64V3Clmul.Ntt.Transform
