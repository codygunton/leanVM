module

public import ProverX64V3Clmul.Ntt.Transform.HaOver
public import ProverX64V3Clmul.Ntt.Transform.HaJoin
public import ProverX64V3Clmul.Ntt.Transform.TpPool
import ProverX64V3Clmul.Runtime.ReservePcsSeg
import ProverAsm.Contract.Commit.BlockLog
import ProverAsm.Heavy

/-!
# `transform`'s `hand_over`, the pool's path: from directive 1246 to the return

- `Call.Handed.record`: after the wait and the release of the locks, the runtime's record (`Call.LateRt`), the `Pool`'s
  words (`PoolWords`), and the new live blocks: the job's heap and the workers' lines.
- `Call.HandAt.returns`: the run from 1246 to the return address, with `TransformPost`. No pass was deferred.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

@[expose] public section

/-- **The bytes that may differ from `transform`'s entry** after `hand_over`: those before it, the job's, and the
result. -/
def Call.HandW [Kraken.Labels] (c : Call) (it q : BitVec 64) : Prop :=
  c.LateS it q ∨ JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q ∨ InRange (reg c.m0 .rdi) 48 q

end

public section

section
variable [Host] {k kh S Ss : Nat} {c : Call} {it : BitVec 64} {ls ls' : Nat → BitVec 64 × Nat} {σ σ' : RtState}
  {Bad : BitVec 64 → Prop} {bs : List Nat} {s m : MachineData} {st : MachineState} {d : DataMem}

/-- **The job's bytes and `Fresh`** are none of the pool's bytes, and not on the call's stack. -/
theorem Pre.job_off (hp : Pre c)
    (hP : TransformPreOnce Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hT : 2 ≤ c.T) {q : BitVec 64}
    (hq : PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q ∨ scratchRet c.m0 c.S q) :
    ¬ (JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q) := by
  have S0 : SinkStart (siteParts Unit Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
      c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  rcases hq with hq | hq
  · rcases poolBytes_late hT hPR hq with hr | hr
    · exact fun h => h.elim (fun h => (S0.job q h).2.1 hr) fun h => (S0.fresh q h).1 hr
    · exact fun h => h.elim (fun h => (S0.job q h).2.2 ⟨hT, hr⟩) fun h => (S0.fresh q h).2.2 ⟨hT, hr⟩
  · exact fun h => h.elim (S0.stk q hq).2 (S0.stk q hq).1

/-- What the runtime may change from `drain`'s entry on may be released since `transform`'s entry. -/
theorem Call.LateRt.gone_of {W : BitVec 64 → Prop} {m : MachineData} (L : c.LateRt W σ ls s.dmem)
    (hk : Kept s.dmem m.dmem) {p : BitVec 64} (hx : RtMem σ c.T ls m.dmem p) : c.RtGone p := by
  rcases hx with hx | hx | ⟨i, hi, hx⟩
  · exact L.own p hx
  · refine Classical.byContradiction fun hn => ProverAsm.Runtime.not_none_of_some (hk p (L.kept p hn ?_)) hx
    cases hm : c.m0.dmem.get? p with
    | none => exact absurd (.inr (.inl (by unfold Unm; rw [hm]; rfl))) hn
    | some v => rfl
  · exact L.lines i hi p hx

/-- **A block of the entry** that was no worker's line is no line later. -/
theorem Call.LateRt.old_ne {W : BitVec 64 → Prop} (L : c.LateRt W σ ls d) (hp : Pre c) {b : BitVec 64 × Nat}
    (hb : b ∈ c.σ.live) (hne : ∀ i < c.T, b ≠ lineBlock (c.sc.lines i)) {i : Nat} (hi : i < c.T) :
    b ≠ lineBlock (ls i) := fun e => by
  have hla : LiveApart c.σ c.m0.dmem := hp.pre.2.2.1.2.2.1
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  have hbm := hla.2.2 b hb
  have hq : InRange b.1 b.2 b.1 := by simpa [InRange] using hbm.2.2.2.2.1
  rcases L.lines i hi b.1 (by rw [← e]; exact hq) with hx | hx | ⟨j, hj, hx⟩
  · refine hla.1 b hb 0 hbm.2.2.2.2.1 ?_
    rw [show b.1 + BitVec.ofNat 64 0 = b.1 from BitVec.add_zero _]
    exact hx
  · exact ProverAsm.Runtime.not_none_of_some (BarFix.mapped hbm.1 hq) hx
  · have h0 : 0 < (c.sc.lines j).2 := by
      have hx : (b.1 - (lineBlock (c.sc.lines j)).1).toNat < lineBytes * (c.sc.lines j).2 := hx
      exact Nat.pos_of_ne_zero fun h0 => by rw [h0] at hx; omega
    have hl := ((hPR.1.2.2.2.1 j hj).2.1 h0)
    exact Fragment.not_apart hbm.2.1 (hla.2.2 _ hl).2.1 hq hx (live_apart hla.2.1 b hb _ hl (hne j hj))

/-- **After the wait and the release**, `d` the memory: the record, the `Pool`'s words and the new live blocks. -/
theorem Call.Handed.record (H : c.Handed it k S ls σ s.dmem m σ' ls' bs st) (h : c.HandAt Ss it ls σ s) (hp : Pre c)
    (hP : TransformPreOnce Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hs : c.PubShared it) (hS : S + drainFrame + 624 ≤ c.S) (hrel : Released c.pool st.data.dmem d) :
    c.LateRt (c.HandW it) σ' ls' d ∧ PoolWords c.pool c.wp c.T d ∧
      NewLiveIn c.σ σ' c.T c.sc.lines ls' (c.H st.data.dmem) := by
  obtain ⟨_, E⟩ := id H.entry
  have two := h.site.two
  have L := h.late.core
  have PP := h.site.pool
  have hb := ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := H.step
  have rtm : ∀ p, RtMem σ c.T ls m.dmem p → c.RtGone p := fun p hx => L.gone_of E.mem.kept hx
  have some : ∀ p, ¬ c.RtGone p → (c.m0.dmem.get? p).isSome := fun p hn => by
    cases hm : c.m0.dmem.get? p with
    | none => exact absurd (.inr (.inl (by unfold Unm; rw [hm]; rfl))) hn
    | some v => rfl
  have core : c.LateRt (c.HandW it) σ' ls' st.data.dmem := by
    refine ⟨r1, r2, fun p hx => rtm p (r5 p hx), fun i hi p hx => rtm p (r3 i hi p hx),
      ⟨r7.1.trans L.threads.1, r7.2.trans L.threads.2⟩,
      fun b hb hne => r4 b (L.live b hb hne) fun i hi => L.old_ne hp hb hne hi, fun b hb hnb p hx => ?_,
      fun p hg hm => H.kept p (fun hx => hg (rtm p hx)) (E.mem.kept p (L.kept p hg hm)),
      fun p hp0 hu => H.hole p hp0 ?_, fun q hq => ?_, fun _ => ?_⟩
    · by_cases hl : b ∈ σ.live
      · exact L.fresh b hl hnb p hx
      · exact rtm p (r6 b hb hl p hx)
    · rw [E.mem.same p fun hx => ?_]
      · exact L.hole p hp0 hu
      · rcases hx with hx | hx
        · exact ProverAsm.Runtime.not_none_of_some (hp.stk_some (hp.fr_stk (handSite_ok.inWr hx))) hu
        · exact ProverAsm.Runtime.not_none_of_some (hp.reads_some (.inl ⟨two, .inl hx⟩)) hu
    · have n1 : ¬ c.LateW it q := fun hx => hq (.inl (.inl hx))
      have ng : ¬ c.RtGone q := fun hx => n1 (.inr (.inr (.inr (.inl hx))))
      have nst : ¬ scratchRet c.m0 c.S q := fun hx => n1 (.inr (.inr (.inl hx)))
      have npl : ¬ InRange c.pool poolBytes q := fun hx => n1 (.inr (.inr (.inr (.inr (.inr ⟨two, .inl hx⟩)))))
      have low : ∀ {o : Nat}, o + 8 ≤ 640 → ¬ InRange (c.pool + BitVec.ofNat 64 o) 8 q := fun ho hx =>
        npl (BarFix.sub hx ho (by decide))
      refine (H.same q (fun hx => ng (L.own q hx)) (fun i hi hx => hx.elim
        (fun hx => n1 (.inr (.inr (.inr (.inr (.inl (cell_region hi hx))))))) fun hx => ng (L.lines i hi q hx))
        (E.mem.kept q (L.kept q ng (some q ng))) (fun hx => nst (hp.callee_stk hS E.rsp (BarFix.toRet hx)).1)
        ⟨low (by decide), fun hx => hx.elim (low (by decide)) (low (by decide))⟩ (fun hx => n1 (.inr (.inr (.inr (.inr
          (.inr ⟨two, .inr (hx.imp_left fun hx => lateMem_same L.threads hx)⟩)))))) fun hx => hq (.inr
            (hx.imp_right .inl))).trans ((E.mem.same q fun hx => ?_).trans (L.mem q fun hx => hq (.inl hx)))
      exact hx.elim (fun hx => nst (hp.fr_stk (handSite_ok.inWr hx))) npl
    · have hw := H.woken
      rw [L.threads.2] at hw
      exact (L.woken two).trans ((Woken.of_kept fun q hq => E.mem.arr h.site handSite_ok hp hs hq).trans hw)
  refine ⟨core.write hrel.kept (W' := InRange c.pool poolBytes) hrel.far fun q hq => ?_,
    H.same.words E h.site handSite_ok hp hs hS (fun _ hq => hp.job_off hP two (.inl hq)) H.waited hrel,
    fun b hb hn => ?_⟩
  · have hr : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := .inl ⟨two, .inl hq⟩
    obtain ⟨-, a2, a3, a4, -⟩ := hp.pool_off (.inl hr)
    exact ⟨not_gone a2 (hp.reads_some hr) a4, a3, a4, fun _ hx =>
      ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers hb.2
        (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2 hx hq,
      .inl (.inl (.inr (.inr (.inr (.inr (.inr ⟨two, .inl hq⟩))))))⟩
  · by_cases hl : b ∈ σ.live
    · exact H.new b hb (.inr ((h.late.new b hl hn).resolve_left List.not_mem_nil))
    · exact H.new b hb (.inl hl)

/-! ## The frame's end -/

/-- A byte of the call's stack below the return address is in the stack that a dispatch may write. -/
theorem Pre.scr_of (hp : Pre c) {q : BitVec 64} (h : scratchRet c.m0 c.S q) (hn : ¬ InRange (rspOf c.m0) 8 q) :
    scratch c.m0 c.S q := by
  obtain ⟨g1, g2, -, -⟩ := hp.geo
  have h1 := hp.stk_iff.mp h
  have e : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S :=
    ProverAsm.Commit.X64.toNat_sub_ofNat g1
  rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hn
  unfold scratch
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e]; omega), e]
  omega

/-- What the pool's threads may write is the pool's memory or `LateMem`. -/
theorem lateFree_mem (hp : Pre c) (hT : 2 ≤ c.T) {q : BitVec 64} (h : LateFree c.σ c.wp c.T c.sc.tbs q) :
    PoolMem c.pool c.wp c.T c.m0.dmem q ∨ LateMem c.σ c.T c.sc.tbs q := by
  rcases h with h | ⟨i, h0, hi, h⟩
  · exact .inr h
  refine .inl ⟨hT, .inr (.inl ?_)⟩
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  have hnw : c.wp.toNat + 24 * c.T ≤ 2 ^ 64 := (ProverX64V3Clmul.Runtime.PoolAt.array (hPR.1.2.1 hT).pool).2
  have hx : InRange (c.wp + BitVec.ofNat 64 (24 * i)) 24 q := h
  rw [po_in (by decide) (by omega)] at hx
  show InRange c.wp (24 * c.T) q
  rw [NativeRustcX64.Sym.inRange_iff hnw]
  omega

/-- **A byte that the code before `hand_over` may change** is one that `transform`'s contract does not state, but for
the return address and `IN_TASK`. -/
theorem Call.LateW.free (hp : Pre c) {q : BitVec 64} (h : c.LateW it q) (hn : ¬ InRange (rspOf c.m0) 8 q)
    (hi : q ≠ it) : DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q ∨
      InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q ∨ InRange c.a.src 32 q := by
  have hr8 : reg c.m0 .r8 = c.a.src := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, hr8, -⟩ := hp.pre
    exact hr8
  rcases h with (h | h | h) | h | h | h | ⟨r, hr, h⟩ | ⟨hT, h⟩
  · exact .inl (.inl (hp.scr_of (hp.fr_stk (Nat.lt_of_lt_of_le h (by decide))) hn))
  · rw [hr8] at h
    exact .inr (.inr (Nat.lt_of_lt_of_le h (by decide)))
  · exact absurd (eq_one h) hi
  · exact .inr (.inl h)
  · exact .inl (.inl (hp.scr_of h hn))
  · rcases h with h | h | ⟨i, hi, h⟩
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr h⟩)))))
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inl h⟩)))))
    · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr h⟩)))))
  · rcases h with h | h
    · exact .inl (.inr (.inr (.inr (.inl (.inl ⟨hT, .inl h⟩)))))
    · exact .inl (.inr (.inr (.inr (.inl ((lateFree_mem hp hT h).imp_right fun h => ⟨hT, h⟩)))))

omit [Host] in
/-- The popped registers are the callee-saved ones. -/
theorem endRegs_saved : ∀ r, calleeSaved r = true → ∃ y ∈ endRegs, y.1 = r := by
  intro r
  cases r <;> decide

/-- The same with the source's record. -/
theorem Call.LateS.free (hp : Pre c) {q : BitVec 64} (h : c.LateS it q) (hn : ¬ InRange (rspOf c.m0) 8 q)
    (hi : q ≠ it) : DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q ∨
      InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q ∨ InRange c.a.src 32 q := by
  rcases h with h | h
  · exact h.free hp hn hi
  · obtain ⟨-, -, -, -, -, -, -, -, hr8, -⟩ := hp.args
    rw [hr8] at h
    exact .inr (.inr h)

/-- **`transform` from `hand_over`'s dispatch to the return.** -/
theorem Call.HandAt.returns (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    (hkh : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0.code kh) (hp : Pre c)
    (hP : TransformPreOnce Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hBad : ∀ q, Bad q → InHole q) (hit : c.ItOk it) (hsh : c.OffShared it) (hs : c.PubShared it)
    (hv : c.VtOff it handOverVtableLabel) (hin : c.InlShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it)
    (hso : c.SinkOff it) (hS : S + drainFrame + 624 ≤ c.S) (hbud : c.rt.budget ≤ S) (hSs : Ss + 32 ≤ S)
    (hd : DrainSpecMachine c.rt S c.cell c.sc.off) (hst : c.j.Steps) (hC : c.j.Composes c.J c.H)
    (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q) {s : MachineState}
    (h : c.HandAt Ss it ls σ s.data) (hpc : s.pc = Host.addrOf (k + 1246)) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
      TransformPost c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.H c.m0 st.data) s := by
  refine (h.handed hk hkh hp hP hBad hs hv hin hso hS hbud hSs hd hst hC hfr hpc).bind fun st h' => ?_
  rcases h' with h' | ⟨m, σ', ls', bs, H⟩
  · exact .done _ (.inl h')
  obtain ⟨_, E⟩ := id H.entry
  have two := h.site.two
  have hjo := hP.2.2.2.2.2.2.1
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  have S0 : SinkStart (siteParts Unit Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
      c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  have hWP : ∀ q, PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q →
      ¬ (JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q) := fun _ hq => hp.job_off hP two (.inl hq)
  have hWS : ∀ q, scratchRet c.m0 c.S q → ¬ (JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q) := fun _ hq =>
    hp.job_off hP two (.inr hq)
  -- the registers and the frame at the end of the wait
  obtain ⟨hsp, haft, hdf⟩ := handSite_ok.at_out hk H.regs H.pc
  have haft : ∀ r ∈ [Reg64.rbx, .rbp], reg st.data r = reg m r := haft
  have hsp : rspOf st.data = c.fbase + 8#64 := by rw [hsp, E.rsp]
  have hbx : reg st.data .rbx = c.pool := (haft _ List.mem_cons_self).trans E.pool
  have hbp : (reg st.data .rbp).toNat % 256 = 0 := by
    rw [haft _ (List.mem_cons_of_mem _ List.mem_cons_self)]
    exact E.regs
  have fw : ∀ {o v : Nat}, 8 ≤ o ∧ o + 8 ≤ 632 → WordAt m.dmem (c.fbase + BitVec.ofNat 64 o) 8 v →
      WordAt st.data.dmem (c.fbase + BitVec.ofNat 64 o) 8 v := fun ho hw => hw.of_agree fun i hi => by
    rw [po_off]
    exact H.same.frame E h.site handSite_ok hp hs hS hWS (by omega) (by omega)
  have hpc' : st.pc = Host.addrOf (k + 1306) :=
    H.pc.trans (congrArg (fun i => Host.addrOf i) (Nat.add_assoc k 1287 19))
  refine (hand_join hk (E.env_wf h.site hp hs H.kept) hpc' hsp hbx (fw (by decide) (E.mem.lockw 104 rfl))
    (H.same.waitEnd E h.site handSite_ok hp hs hS hWP)).bind fun s1 ⟨p1, p2, p3, p4, hrel⟩ => ?_
  obtain ⟨R, hPW, hnew⟩ := H.record h hp hP hs hS hrel
  -- a byte of the frame after the release
  have fs : ∀ {i : Nat}, 28 ≤ i ∧ (i < 104 ∨ 112 ≤ i) ∧ i < 632 →
      s1.data.dmem.get? (c.fbase + BitVec.ofNat 64 i) = s.data.dmem.get? (c.fbase + BitVec.ofNat 64 i) :=
    fun {i} hi => by
      have hfr := ProverX64V3Clmul.Runtime.inRange_add (a := c.fbase) (n := 632) (by decide) hi.2.2
      have hnp : ¬ InRange c.pool poolBytes (c.fbase + BitVec.ofNat 64 i) := fun hx =>
        (h.site.stack_off hp hs (hp.fr_stk hfr)).1 ⟨two, .inl hx⟩
      have ha : (c.fbase + BitVec.ofNat 64 i).toNat = c.fbase.toNat + i := po_add (by omega)
      refine (hrel.far _ hnp).trans ((H.same.frame E h.site handSite_ok hp hs hS hWS (by omega) hi.2.2).trans
        (E.mem.same _ fun hx => hx.elim (hand_inWr hp.fr_nw (by omega) (by omega)) hnp))
  have word : ∀ {o v : Nat}, 28 ≤ o ∧ (o + 8 ≤ 104 ∨ 112 ≤ o) ∧ o + 8 ≤ 632 → WordAt s.data.dmem (c.fr o) 8 v →
      WordAt s1.data.dmem (c.fbase + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw => by
    have hw : WordAt s.data.dmem (c.fbase + BitVec.ofNat 64 o) 8 v := hw
    refine hw.of_agree fun i hi => ?_
    rw [po_off]
    exact fs (by omega)
  have hitw : WordAt s1.data.dmem (c.fbase + BitVec.ofNat 64 8) 8 it.toNat := (fw (by decide) E.mem.itw).of_agree
    fun i hi => hrel.far _ fun hx => (h.site.stack_off hp hs (hp.fr_stk (by
      rw [po_off]
      exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega)))).1 ⟨two, .inl hx⟩
  -- the result's bytes
  have rR : ∀ {q}, InRange (reg c.m0 .rdi) 48 q → InRegions c.regs q := fun hq =>
    ⟨(reg c.m0 .rdi, 48), by simp [Call.regs], hq⟩
  obtain ⟨hfacts, -⟩ := hp.entry_facts
  have hrn : NoWrap (reg c.m0 .rdi) 48 := (hfacts (reg c.m0 .rdi, 48) (by simp)).1
  have rOff : ∀ {q}, InRange (reg c.m0 .rdi) 48 q → ¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧
      ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q := fun {q} hq => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, hR, -, -, -, hSA, -⟩ := hp.pre
    have hr : (reg c.m0 .rdi, 48) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++
        tableRegions transformTables := List.mem_append_left _ (by simp [TransformArgs.regions])
    obtain ⟨h1, h2, h3⟩ := region_off hp hR hr hq
    exact ⟨h1, h2, h3, fun hx => (hSA.2.2.2.1 q hx).2.2.2 ⟨_, List.mem_append_right _ hr, hq⟩⟩
  have rGone : ∀ {q}, InRange (reg c.m0 .rdi) 48 q → ¬ c.RtGone q := fun hq =>
    hp.regs_gone hit hin hs hc (rOff hq).2.1 (.inl (rR hq))
  have iGone : ¬ c.RtGone it := hp.regs_gone hit hin hs hc hit.2.1 (.inr rfl)
  have iR : ¬ InRange (reg c.m0 .rdi) 48 it := fun hx => hit.1 (rR hx)
  -- the walk's memory
  have hwf : (endEnv c.fbase it (reg c.m0 .rdi) s1.data).WFRo := by
    have a01 : Apart c.fbase 632 it 1 := ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide)
      fun i hi hx => hc.itStack (hp.fr_stk (by
        obtain rfl : i = 0 := by omega
        rwa [show it + BitVec.ofNat 64 0 = it from BitVec.add_zero _] at hx))
    have a02 : Apart c.fbase 632 (reg c.m0 .rdi) 48 := ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide)
      (by decide) fun i hi hx => (rOff (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)).1 (hp.fr_stk hx)
    have a12 : Apart it 1 (reg c.m0 .rdi) 48 := ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide)
      (by decide) fun i hi hx => iR (by
        rw [← eq_one hx]
        exact ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)
    refine Env.wf_of_ro (env := endEnv c.fbase it (reg c.m0 .rdi) s1.data) ⟨⟨fun i hi => ?_, hp.fr_nw⟩,
      ⟨fun i hi => ?_, ?_⟩, ⟨fun i hi => ?_, hrn⟩, trivial⟩ ?_
    · have hq := hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (a := c.fbase) (n := 632) (by decide) hi)
      exact R.kept _ (hp.stk_gone hs hq) (hp.stk_some hq)
    · obtain rfl : i = 0 := by omega
      rw [show it + BitVec.ofNat 64 0 = it from BitVec.add_zero _]
      exact R.kept _ iGone hit.2.2.1
    · have := it.isLt
      unfold NoWrap
      omega
    · have hq := ProverX64V3Clmul.Runtime.inRange_add (a := reg c.m0 .rdi) (n := 48) (by decide) hi
      exact R.kept _ (rGone hq) (hp.regs_free hit hin hs hc (.inl (rR hq))).2.2
    · intro r r' b b' n n' _ hne h1 h2
      have hr : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
      have hr' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl <;> cases h1 <;> cases h2
      · exact absurd rfl hne
      · exact a01
      · exact a02
      · exact ProverX64V3Clmul.Trace.apart_symm a01
      · exact absurd rfl hne
      · exact a12
      · exact ProverX64V3Clmul.Trace.apart_symm a02
      · exact ProverX64V3Clmul.Trace.apart_symm a12
      · exact absurd rfl hne
  have load : ∀ {o v : Nat}, WordAt s1.data.dmem (c.fbase + BitVec.ofNat 64 o) 8 v →
      (endEnv c.fbase it (reg c.m0 .rdi) s1.data).load 0 o 8 = BitVec.ofNat 64 v := fun hw =>
    ProverX64V3Clmul.Trace.eval_load (env := endEnv c.fbase it (reg c.m0 .rdi) s1.data) (r := 0) hw
  -- the return address
  have top : c.fbase + BitVec.ofNat 64 624 = rspOf c.m0 := BitVec.sub_add_cancel _ _
  have hret : Int64.ofBitVec ((endEnv c.fbase it (reg c.m0 .rdi) s1.data).load 0 624 8) = retOf c.m0 := by
    have hm : Mapped c.m0.dmem (rspOf c.m0) 8 := fun j hj => hp.stk_some (hp.fr_stk (by
      rw [← top, po_off]
      exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega)))
    have e : (endEnv c.fbase it (reg c.m0 .rdi) s1.data).load 0 624 8 = (retOf c.m0).toBitVec :=
      ProverX64V3Clmul.Runtime.ReservePcsSeg.load_w8 (b := c.fbase) (n := 632) rfl (by
        rw [top]
        refine (ProverX64V3Clmul.Runtime.ReservePcsSeg.W8.of_ret hm).move fun j hj => ?_
        show s1.data.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) = _
        refine Eq.trans ?_ (h.ret _ (ProverX64V3Clmul.Runtime.inRange_add (by decide) hj))
        rw [← top, po_off]
        exact fs (by omega))
    rw [e]
    exact Int64.ofBitVec_toBitVec _
  refine (hand_end hk hwf p1 p2 hitw (word (by decide) h.res) (by rw [p4]; exact hbp)).mono
    fun s2 ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ => .inr ⟨q1.trans hret, ?_, ?_⟩
  · rw [q2, ← top, po_off]
  have rSub : ∀ {q}, InRange (reg c.m0 .rdi) 41 q → InRange (reg c.m0 .rdi) 48 q := fun hq =>
    Nat.lt_of_lt_of_le hq (by decide)
  have R2 : c.LateRt (c.HandW it) σ' ls' s2.data.dmem := R.write q5 q6 fun q hq => by
    rcases hq with hq | hq
    · obtain ⟨Q, -⟩ := hp.wd_quiet hit hin hs hc hcp (.inr (.inr hq))
      exact ⟨Q.gone, Q.got, Q.scr, Q.array, .inl (.inl Q.late)⟩
    · have hq := rSub hq
      obtain ⟨-, -, o3, o4⟩ := rOff hq
      exact ⟨rGone hq, o3, (hp.regs_free hit hin hs hc (.inl (rR hq))).2.1,
        fun hT hx => o4 (.inl (.inl ⟨hT, .inr (.inl hx)⟩)), .inr (.inr (.inr hq))⟩
  have hfix : ∀ q, PoolFixed c.T c.wp c.cell q → ¬ c.HandW it q := fun q hq hx => by
    have hr : PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q := .inl (fixed_reads hq)
    rcases hx with hx | hx | hx | hx
    · exact hp.fixed_offS hsh hin hq hx
    · exact hWP q hr (.inl hx)
    · exact hWP q hr (.inr hx)
    · exact (rOff hx).2.2.2 hr
  have iPool : ¬ InRange c.pool poolBytes it := fun hx => hcp.it (.inl (.inl ⟨two, .inl hx⟩))
  have rPool : ∀ {q}, InRange (reg c.m0 .rdi) 48 q → ¬ InRange c.pool poolBytes q := fun hq hx =>
    (rOff hq).2.2.2 (.inl (.inl ⟨two, .inl hx⟩))
  have ready := R2.ready hp (fun _ => hPW.keep fun q hq => q6 q fun hx => hx.elim
    (fun hx => iPool (by rw [← eq_one hx]; exact hq)) fun hx => rPool (rSub hx) hq) hfix
  -- a byte that the code after the wait does not write
  have late : ∀ {q}, ¬ InRange c.pool poolBytes q → q ≠ it → ¬ InRange (reg c.m0 .rdi) 48 q →
      s2.data.dmem.get? q = st.data.dmem.get? q := fun {q} h1 h2 h3 =>
    (q6 q fun hx => hx.elim (fun hx => h2 (eq_one hx)) fun hx => h3 (rSub hx)).trans (hrel.far q h1)
  -- the job's bytes at the end of the wait
  have jOff : ∀ {q}, JobByte c.J c.H st.data.dmem q → JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q := fun hq =>
    hq.elim (fun hq => .inl (.inl hq)) fun hq => (H.grown _ hq).imp_left .inr
  have jLate : ∀ q, JobByte c.J c.H st.data.dmem q → s2.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    late (fun hx => hWP q (.inl (.inl ⟨two, .inl hx⟩)) (jOff hq))
      (fun e => (jOff hq).elim (by rw [e]; exact hso.inTask.1) (by rw [e]; exact hso.inTask.2))
      fun hx => (jOff hq).elim (hjo.result q hx).1 (hjo.result q hx).2
  obtain ⟨eH, -⟩ := jobByte_same S0.reads jLate
  have eH : c.H s2.data.dmem = c.H st.data.dmem := eH
  obtain ⟨d, e1, e2⟩ := H.rel
  obtain ⟨deep, maxG, g1, g2, g3, g4⟩ := h.plan
  have hBf := ProverAsm.Contract.Commit.BlockLog.blockLog_of_pre hp.pre
  -- the result's words
  have resW : ∀ {a o v : Nat}, (a, o) ∈ endWords → 28 ≤ o ∧ (o + 8 ≤ 104 ∨ 112 ≤ o) ∧ o + 8 ≤ 632 → v < 2 ^ 64 →
      WordAt s.data.dmem (c.fr o) 8 v → UsizeAt s2.data.dmem (off (reg c.m0 .rdi) a) v :=
    fun {a o v} hm ho hv hw => by
      have hx := q8 _ hm
      rw [load (word ho hw), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at hx
      exact ProverAsm.Bus.X64.usizeAt_of_wordAt hx hv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, hwinA, -, -, hsN, hN63, -, -, -, -⟩ := id hp.pre
  have lt64 : ∀ {x : Nat}, x ≤ c.a.N → x < 2 ^ 64 := fun hx => by omega
  have sv : ∀ y ∈ endRegs, reg s2.data y.1 = reg c.m0 y.1 := fun y hy => by
    have ho : ∀ y ∈ endRegs, 28 ≤ y.2 ∧ (y.2 + 8 ≤ 104 ∨ 112 ≤ y.2) ∧ y.2 + 8 ≤ 632 := by decide
    rw [q4 y hy, load (word (ho y hy) (h.saved y hy)), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨σ', ls', false, deep, maxG, bs, d, ⟨H.order, hBf.2.1⟩, ?_, ⟨⟨R2.rt, fun b hb hns _ => R2.live b hb
    fun i hi e => hns (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e.symm⟩), ready, fun q hq => ?_,
    fun i hi p hx => .inl (R2.lines i hi p hx), fun b hb hnb p hx => .inl (R2.fresh b hb hnb p hx), fun p hx => ?_,
    R2.threads⟩, ⟨fun r hr => ?_, R2.kept⟩, q3.trans (p3.trans hdf), fun q hq => ?_⟩, fun b hb => ?_, ?_, ?_, ?_, ?_,
    ?_, g1, g2, fun j hj => ?_, fun e => absurd e Bool.false_ne_true, fun hlt => absurd h.whole (Nat.ne_of_lt hlt),
    fun r hr l hl j hj => ?_⟩
  · rw [← runBlocks_eq]
    exact e1
  · exact PoolMem.back R2.woken (fun hT q hq => R2.mem q (hfix q (.inr (.inr ⟨hT, hq⟩)))) hq
  · rcases R2.own p hx with hx | hx | ⟨i, hi, hx⟩
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), hx⟩)
  · obtain ⟨y, hy, rfl⟩ := endRegs_saved r hr
    exact sv y hy
  · -- memory
    have nr : ¬ InRange (reg c.m0 .rdi) 48 q := fun hx => hq (.inr (.inl hx))
    by_cases hi : q = it
    · subst hi
      refine q7.trans (hso.clear.symm.trans (Eq.symm ?_))
      refine (S0.agree _ _ e1 q (fun hx => hso.inTask.1 (.inl hx)) hso.inTask.2
        fun ⟨w, hw, hx⟩ => hc.itScr (cell_region hw hx)).trans ?_
      exact runBlocks_off hC (fun hx => hso.inTask.1 (.inl hx)) hso.inTask.2 bs _ fun hx => hso.inTask.1 (.inr hx)
    by_cases hD : DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q
    · -- in a new block of the job's heap
      have hN : NewLive c.σ σ' c.T c.sc.lines ls' q := Classical.not_not.mp fun hn => hq (.inl ⟨hD, hn⟩)
      obtain ⟨b, hb, hbn, hbl, hbq⟩ := hN
      have hbH : b ∈ c.H st.data.dmem := (hnew b hb hbn).resolve_right fun ⟨i, hi, e⟩ => hbl i hi e
      have hj : JobByte c.J c.H st.data.dmem q := .inr ⟨b, hbH, hbq⟩
      exact (jLate q hj).trans (e2 q fun hx => hx.2 hj)
    · have npl : ¬ InRange c.pool poolBytes q := fun hx => hD (.inr (.inr (.inr (.inl (.inl ⟨two, .inl hx⟩)))))
      have nW : c.LateS it q → InRange (rspOf c.m0) 8 q := fun hx => Classical.byContradiction fun hn =>
        (hx.free hp hn hi).elim hD fun hx => hq (.inr (.inr hx))
      have low : ∀ {o : Nat}, o + 8 ≤ 640 → ¬ InRange (c.pool + BitVec.ofNat 64 o) 8 q := fun ho hx =>
        npl (BarFix.sub hx ho (by decide))
      -- not a byte of the return address, for what the dispatch frees
      have nRet : InRange (rspOf c.m0) 8 q → ¬ q.toNat < c.fbase.toNat + 8 := fun hx => by
        rw [← top] at hx
        have hx : InRange (c.fbase + BitVec.ofNat 64 624) 8 q := hx
        rw [po_in (by decide) (by omega)] at hx
        omega
      refine (late npl hi nr).trans (e2 q fun ⟨hx, _⟩ => ?_)
      rcases hx with hx | hx | hx | hx | hx | hx | ⟨w, hw, hx⟩
      · refine hx ?_
        by_cases hr : InRange (rspOf c.m0) 8 q
        · refine (E.mem.same q fun hw => hw.elim (fun hw => ?_) npl).trans (h.ret q hr)
          have hfr := handSite_ok.inWr hw
          rw [NativeRustcX64.Sym.inRange_iff hB] at hfr
          rw [← top] at hr
          have hr : InRange (c.fbase + BitVec.ofNat 64 624) 8 q := hr
          rw [po_in (by decide) (by omega)] at hr
          exact hand_inWr hB (by omega) (by omega) hw
        · have n1 : ¬ c.LateS it q := fun hx => hr (nW hx)
          refine (E.mem.same q fun hw => hw.elim (fun hw => ?_) npl).trans (h.late.core.mem q n1)
          exact n1 (.inl (.inr (.inr (.inl (hp.fr_stk (handSite_ok.inWr hw))))))
      · obtain ⟨x1, x2⟩ := hp.callee_stk hS E.rsp (BarFix.toRet hx)
        exact nRet (nW (.inl (.inr (.inr (.inl x1))))) x2
      · exact low (by decide) hx
      · exact hx.elim (low (by decide)) (low (by decide))
      · rcases (lateFree_mem (c := c) hp two (hx.imp_left fun hx => lateMem_same h.late.core.threads hx)) with hx | hx
        · exact hD (.inr (.inr (.inr (.inl (.inl hx)))))
        · exact hD (.inr (.inr (.inr (.inl (.inr ⟨two, hx⟩)))))
      · rcases h.late.core.gone_of E.mem.kept hx with hx | hx | ⟨i, hi, hx⟩
        · exact hD (.inr (.inl hx))
        · exact hD (.inr (.inr (.inl hx)))
        · exact hD (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩)))))
      · exact hD (.inr (.inr (.inr (.inr (.inl ⟨w, hw, .inl hx⟩)))))
  · rw [eH] at hb
    exact H.heap b hb
  · have hx := resW (a := 0) (o := 32) (v := c.a.N) (by decide) (by decide) (lt64 (Nat.le_refl _))
      (g4 (32, c.a.N) (by simp))
    rwa [show off (reg c.m0 .rdi) 0 = reg c.m0 .rdi from BitVec.add_zero _] at hx
  · exact resW (a := 8) (o := 72) (by decide) (by decide) hwinA.2.2.1.1 (g4 (72, c.a.numNtts) (by simp))
  · exact resW (a := 16) (o := 136) (by decide) (by decide) (lt64 hsN) (g4 (136, c.a.start) (by simp))
  · exact resW (a := 24) (o := 64) (by decide) (by decide) (lt64 g2) (g4 (64, deep) (by simp))
  · exact resW (a := 32) (o := 168) (by decide) (by decide) g3 (g4 (168, maxG) (by simp))
  · have hj : j < 1 := hj
    obtain rfl : j = 0 := by omega
    rw [show off (reg c.m0 .rdi) 40 + BitVec.ofNat 64 0 = off (reg c.m0 .rdi) 40 from BitVec.add_zero _]
    exact q9
  · -- the rows
    have hj8 : j < 8 := by
      have hj : j < (codewordAt c.a.N c.a.start c.a.lane (c.a.firstRow + r) l).toBytes.length := hj
      rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at hj
    have hlt : 8 * (r * c.a.numNtts + l) + j < 8 * (c.a.windowRows * c.a.numNtts) := by
      have := Nat.mul_le_mul_right c.a.numNtts (Nat.succ_le_of_lt hr)
      rw [Nat.succ_mul] at this
      omega
    refine Eq.trans ?_ (h.win.rows r hr l hl j hj)
    have hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts))
        (off c.a.w (8 * (r * c.a.numNtts + l)) + BitVec.ofNat 64 j) := by
      rw [show ∀ x, off c.a.w x = c.a.w + BitVec.ofNat 64 x from fun _ => rfl, po_off]
      exact ProverAsm.Runtime.inRange_ofLt hlt
    obtain ⟨f, f1, f2⟩ := hand_rs (Ss := Ss) E h.site hp hs hin hso hjo hS S0.stk hfr
      ⟨winRegion c.a.w c.a.numNtts c.a.windowRows, by simp [ProverX64V3Clmul.Ntt.HandOver.HoArgs.rs, Call.hoArgs], hq⟩
    have hrw : ¬ InRange (reg c.m0 .rdi) 48 (off c.a.w (8 * (r * c.a.numNtts + l)) + BitVec.ofNat 64 j) := fun hx =>
      (hp.regs_free hit hin hs hc (.inl (rR hx))).1 hq
    have hP1 : ¬ InRange c.pool poolBytes (off c.a.w (8 * (r * c.a.numNtts + l)) + BitVec.ofNat 64 j) := fun hx =>
      f.pool (.inl (.inl ⟨two, .inl hx⟩))
    refine (late hP1 (fun e => (hp.regs_free hit hin hs hc (.inr e)).1 hq) hrw).trans
      ((H.same.far E h.site handSite_ok hp hs f.pool f.off.1 f.off.2.2 f.mapped f.stack
        fun hx => hx.elim f1 f2).trans f.same)

end

end

#guard_axioms Call.Handed.record
#guard_axioms Call.HandAt.returns

end ProverX64V3Clmul.Ntt.Transform
