module

public import ProverX64V3Clmul.Ntt.Transform.WpGathered
public import ProverX64V3Clmul.Ntt.Transform.HaPost
import ProverAsm.Heavy

/-!
# `transform`: the record after a pass whose source is in the window

- `Call.WGathered.same`: a byte that neither the claims nor the pool's threads write is as at `drain`'s entry.
- `Call.WGathered.late`: after the wait and the release of the locks, the record between two passes holds again, at the
  runtime's new state and the workers' new lines.
- `Call.WaitSame.regs_same`: the bytes of the cuts' regions are as at the site's first directive.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.GatheredRun

set_option Elab.async false

public section

/-- **New live blocks over two steps** of the runtime, none but the workers' lines. -/
theorem newLive_trans {σ0 σ1 σ2 : RtState} {T : Nat} {l0 l1 l2 : Nat → BitVec 64 × Nat}
    (h1 : NewLiveIn σ0 σ1 T l0 l1 []) (h2 : NewLiveIn σ1 σ2 T l1 l2 []) : NewLiveIn σ0 σ2 T l0 l2 [] :=
  fun b hb hn => by
    refine h2 b hb ?_
    by_cases hl : b ∈ σ1.live
    · rcases h1 b hl hn with h | h
      · exact absurd h List.not_mem_nil
      · exact .inr h
    · exact .inl hl

section
variable [Host] {k : Nat} {c : Call} {S s : Nat} {inP : Bool} {it ev tb : BitVec 64} {σ : RtState} {stream : Bool}
  {ls : Nat → BitVec 64 × Nat} {s0 m : MachineData} {st : MachineState} {d : DataMem}

/-- The window's words do not wrap around. -/
theorem Pre.window_nw (hp : Pre c) : 8 * (c.a.windowRows * c.a.numNtts) ≤ 2 ^ 64 := by
  obtain ⟨_, _, -, -, hwin, -⟩ := hp.args
  exact Nat.le_trans (Nat.le_add_left _ _) hwin.2.2.2.2.2.1

/-- **What a pass leaves as it was**: the bytes off the window, the pool's and its threads', the scratches and the
stack. -/
theorem Call.WGathered.same (h : c.WGathered it k S s inP ev tb stream σ ls s0.dmem m st) (hp : Pre c)
    (hl : c.LayerOk s) : c.WaitSame S σ ls (InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts))) m st.data.dmem := by
  obtain ⟨_, E⟩ := id h.entry
  obtain ⟨σ', ls', P⟩ := id h.post
  obtain ⟨cs, hcs, hrun⟩ := P.run
  intro q h1 h2 h3 h4 h5 h6 h7
  have e1 := (GJob.runClaims_eff (y := c.wjob s inP ev tb stream) (hl.gp_ok hp) hp.window_nw cs hcs.pairwise m.dmem
    h.win).1 q fun _ _ hw => h7 hw.win
  refine (hrun q fun hx => ?_).trans e1
  rw [E.rdi] at hx
  rcases hx with hx | (hx | hx) | (⟨i, hi, hx⟩ | hx) | ⟨hx | hx | ⟨i, hi, hx⟩, -⟩
  · exact h4 hx
  · exact h5.1 hx
  · exact h5.2 hx
  · exact h2 i hi (.inl hx)
  · exact h6 hx
  · exact h1 hx
  · exact ProverAsm.Runtime.not_none_of_some h3 hx
  · exact h2 i hi (.inr hx)

/-- What a dispatch may release is released from the entry's memory. -/
theorem Call.LateP.gone {X : PubSite} {o : MachineState} (L : c.LateP it σ ls s0.dmem)
    (E : DrainEntry X c it k S ls σ s0.dmem o m) {q : BitVec 64} (hq : RtMem σ c.T ls m.dmem q) : c.RtGone q := by
  rcases hq with hx | hx | ⟨i, hi, hx⟩
  · exact L.core.own q hx
  · refine Classical.byContradiction fun hn => ProverAsm.Runtime.not_none_of_some
      (E.mem.kept q (L.core.kept q hn ?_)) hx
    cases hm : c.m0.dmem.get? q with
    | none => exact absurd (.inr (.inl (by unfold Unm; rw [hm]; rfl))) hn
    | some v => rfl
  · exact L.core.lines i hi q hx

/-- The `Pool`'s bytes are quiet but for the `Pool`'s words. -/
theorem Pre.pool_quiet (hp : Pre c) {X : PubSite} (hS0 : PoolSite X c it ls σ s0) {q : BitVec 64}
    (hq : InRange c.pool poolBytes q) : ¬ c.RtGone q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q ∧
      (2 ≤ c.T → ¬ InRange c.wp (workerBytes * c.T) q) ∧ c.LateW it q := by
  have hT := hS0.two
  have PP := hS0.pool
  have hr : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := .inl ⟨hT, .inl hq⟩
  obtain ⟨-, a2, a3, a4, -⟩ := hp.pool_off (.inl hr)
  exact ⟨not_gone a2 (hp.reads_some hr) a4, a3, a4, fun _ hx =>
    ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2
      (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2 hx hq, .inr (.inr (.inr (.inr (.inr ⟨hT, .inl hq⟩))))⟩

/-- **The record after a pass on the pool**, `s0` the state at the site's first directive, `d` the memory after the
release of the locks. -/
theorem Call.WGathered.late (h : c.WGathered it k S s inP ev tb stream σ ls s0.dmem m st)
    (hS0 : PoolSite (winSite s) c it ls σ s0) (L : c.LateP it σ ls s0.dmem) (hp : Pre c) (hl : c.LayerOk s)
    (hin : c.InlShared it) (hs : c.PubShared it) (hS : S + drainFrame + 624 ≤ c.S)
    (hrel : Released c.pool st.data.dmem d) : ∃ σ' ls', c.LateP it σ' ls' d := by
  obtain ⟨_, E⟩ := id h.entry
  obtain ⟨σ', ls', P⟩ := id h.post
  have hT := hS0.two
  have hX := winSite_ok s
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := P.step
  have rtm : ∀ p, RtMem σ c.T ls m.dmem p → c.RtGone p := fun p hx => L.gone E hx
  have some : ∀ p, ¬ c.RtGone p → (c.m0.dmem.get? p).isSome := fun p hn => by
    cases hm : c.m0.dmem.get? p with
    | none => exact absurd (.inr (.inl (by unfold Unm; rw [hm]; rfl))) hn
    | some v => rfl
  have core : c.LateRt (c.LateW it) σ' ls' st.data.dmem := by
    refine ⟨r1, r2, fun p hx => rtm p (r5 p hx), fun i hi p hx => rtm p (r3 i hi p hx),
      ⟨r7.1.trans L.core.threads.1, r7.2.trans L.core.threads.2⟩,
      fun b hb hne => r4 b (L.core.live b hb hne) fun i hi => L.core.old_ne hp hb hne hi, fun b hb hnb p hx => ?_,
      fun p hg hm => P.saved.2 p (fun hx => hg (rtm p hx)) (E.mem.kept p (L.core.kept p hg hm)),
      fun p hp0 hu => P.hole p hp0 ?_, fun q hq => ?_, fun _ => ?_, P.ids c.wp E.there.array.1 E.there.vals⟩
    · by_cases hl : b ∈ σ.live
      · exact L.core.fresh b hl hnb p hx
      · exact rtm p (r6 b hb hl p hx)
    · rw [E.mem.same p fun hx => ?_]
      · exact L.core.hole p hp0 hu
      · rcases hx with hx | hx
        · exact ProverAsm.Runtime.not_none_of_some (hp.stk_some (hp.fr_stk (hX.inWr hx))) hu
        · exact ProverAsm.Runtime.not_none_of_some (hp.reads_some (.inl ⟨hT, .inl hx⟩)) hu
    · have ng : ¬ c.RtGone q := fun hx => hq (.inr (.inr (.inr (.inl hx))))
      have nst : ¬ scratchRet c.m0 c.S q := fun hx => hq (.inr (.inr (.inl hx)))
      have npl : ¬ InRange c.pool poolBytes q := fun hx => hq (.inr (.inr (.inr (.inr (.inr ⟨hT, .inl hx⟩)))))
      have low : ∀ {o : Nat}, o + 8 ≤ 640 → ¬ InRange (c.pool + BitVec.ofNat 64 o) 8 q := fun ho hx =>
        npl (BarFix.sub hx ho (by decide))
      refine (h.same hp hl q (fun hx => ng (L.core.own q hx)) (fun i hi hx => hx.elim
        (fun hx => hq (.inr (.inr (.inr (.inr (.inl (cell_region hi hx))))))) fun hx => ng (L.core.lines i hi q hx))
        (E.mem.kept q (L.core.kept q ng (some q ng))) (fun hx => nst (hp.callee_stk hS E.rsp (BarFix.toRet hx)).1)
        ⟨low (by decide), fun hx => hx.elim (low (by decide)) (low (by decide))⟩ (fun hx => hq (.inr (.inr (.inr (.inr
          (.inr ⟨hT, .inr (hx.imp_left fun hx => lateMem_same L.core.threads hx)⟩)))))) fun hx => hq (.inr
            (.inl hx))).trans ((E.mem.same q fun hx => ?_).trans (L.core.mem q hq))
      exact hx.elim (fun hx => nst (hp.fr_stk (hX.inWr hx))) npl
    · have hw := h.woken
      rw [L.core.threads.2] at hw
      exact (L.core.woken hT).trans ((Woken.of_kept fun q hq => E.mem.arr hS0 hX hp hs hq).trans hw)
  exact ⟨σ', ls', core.write hrel.kept (W' := InRange c.pool poolBytes) hrel.far (fun _ hq => hp.pool_quiet hS0 hq)
      fun _ hq => hp.pool_not_id hT hq,
    fun _ => (h.same hp hl).words E hS0 hX hp hs hS (fun _ hq hx => (hp.window_off hin hx).1 hq) h.waited hrel,
    newLive_trans L.new P.new⟩

/-! ## The cuts' regions -/

/-- **The bytes of the cuts' regions**, but the site's words of the frame, are after the wait as at the site's first
directive, and are not the pool's. -/
theorem Call.WaitSame.regs_same {X : PubSite} {o : MachineState}
    (h : c.WaitSame S σ ls (InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts))) m d)
    (E : DrainEntry X c it k S ls σ s0.dmem o m) (hS0 : PoolSite X c it ls σ s0) (hX : X.Ok) (hp : Pre c)
    (hit : c.ItOk it) (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q)
    (hs : c.PubShared it) (hin : c.InlShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it)
    (hS : S + drainFrame + 624 ≤ c.S) {q : BitVec 64} (hq : InRegions c.regs q ∨ q = it) (hw : ¬ X.InWr c.fbase q) :
    d.get? q = s0.dmem.get? q ∧ ¬ InRange c.pool poolBytes q := by
  have PP := hS0.pool
  have F := E.sinceFacts hS0 hX hp hs
  obtain ⟨f1, f2, f3⟩ := hp.regs_free hit hin hs hc hq
  have pool : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q → ¬ InRange c.pool poolBytes q :=
    fun h1 hx => h1 (.inl (.inl ⟨hS0.two, .inl hx⟩))
  have go : ¬ InRange c.pool poolBytes q → d.get? q = m.dmem.get? q →
      d.get? q = s0.dmem.get? q ∧ ¬ InRange c.pool poolBytes q := fun h1 h2 =>
    ⟨h2.trans (E.mem.same q fun hx => hx.elim hw h1), h1⟩
  -- off the stack
  have off1 : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q → ¬ c.σ.own q → ¬ scratchRet c.m0 c.S q →
      d.get? q = s0.dmem.get? q ∧ ¬ InRange c.pool poolBytes q := fun h1 h2 h3 => by
    obtain ⟨g1, g2, g3⟩ := F.off q h3 h2 f3 (by rwa [List.append_nil])
    exact go (pool h1) (h.far E hS0 hX hp hs h1 g1 g2 g3
      (fun hx => h3 (hp.callee_stk hS E.rsp (BarFix.toRet hx)).1) f1)
  -- an argument's region
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, hntt, hrdx, -, -, -, -, -, -, -, -, hr8, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, -, -, -, hSA, -⟩ := hp.pre
  have hl : c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables =
      (reg c.m0 .rdi, 48) :: (c.a.win, windowBytes) :: (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) ::
        (c.a.src, 32) :: ((c.a.msgPtr, 8 * c.a.msg.length) :: (nttRegions (reg c.m0 .rsi) ev tb c.a.N ++
          tableRegions transformTables)) := by
    simp only [TransformArgs.regions, List.cons_append, List.nil_append]
  have arg : ∀ r', r' ∈ (reg c.m0 .rdi, 48) :: (c.a.win, windowBytes) ::
      (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) :: (c.a.src, 32) :: ((c.a.msgPtr, 8 * c.a.msg.length) ::
        (nttRegions (reg c.m0 .rsi) ev tb c.a.N ++ tableRegions transformTables)) → InRange r'.1 r'.2 q →
      d.get? q = s0.dmem.get? q ∧ ¬ InRange c.pool poolBytes q := fun r' hr' hx => by
    have hr' : r' ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables := by
      rw [hl]
      exact hr'
    obtain ⟨g1, g2, -⟩ := region_off hp hR hr' hx
    exact off1 (fun hP => (hSA.2.2.2.1 q hP).2.2.2 ⟨r', List.mem_append_right _ hr', hx⟩) g2 g1
  rcases hq with ⟨r, hr, hx⟩ | rfl
  · simp only [Call.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases ha : InRange (off (rspOf c.m0) 8) 8 q
      · exact off1 (hcp.arg q ha) (harg q ha).1 (harg q ha).2
      · -- the frame
        obtain ⟨g1, g2, g3, g4⟩ := hp.geo
        have hfr : InRange c.fbase 632 q := by
          have hx : (q - c.fbase).toNat < 640 := hx
          have ha : ¬ (q - (rspOf c.m0 + BitVec.ofNat 64 8)).toNat < 8 := ha
          show (q - c.fbase).toNat < 632
          rw [BitVec.toNat_sub, g4] at hx ⊢
          rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at ha
          have := q.isLt
          have := (rspOf c.m0).isLt
          omega
        have hst := hp.fr_stk hfr
        obtain ⟨o1, -, -, o4, o5⟩ := hS0.stack_off hp hs hst
        have hlow : c.fbase.toNat + 8 ≤ q.toNat := by
          refine Nat.le_of_not_lt fun hlt => hw (hX.slotWr ?_)
          have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
          rw [NativeRustcX64.Sym.inRange_iff hB] at hfr
          rw [NativeRustcX64.Sym.inRange_iff (by omega)]
          omega
        refine go (fun hx => o1 ⟨hS0.two, .inl hx⟩) (h.far E hS0 hX hp hs
          (fun hP => (hSA.2.2.2.1 q hP).1 hst) o4 o5 (E.mem.kept q (hS0.stk q hst)) (fun hx => ?_) f1)
        have := (hp.callee_stk hS E.rsp (BarFix.toRet hx)).2
        omega
    · refine arg _ (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      show InRange c.a.win windowBytes q
      rw [← hrdx]
      exact Nat.lt_of_lt_of_le hx (by decide : 33 ≤ windowBytes)
    · exact arg (reg c.m0 .rsi, nttBytes) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (by simp [nttRegions]))))))) hx
    · rw [hr8] at hx
      exact arg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hx
    · exact arg _ List.mem_cons_self hx
    · -- `TOPOLOGY`
      have hn : ¬ InRange c.pool poolBytes q := fun hP => PP.not_statics ⟨hS0.two, .inl hP⟩ (.inl hx)
      refine go hn (h.shared E hS0 hX hp hs hS
        (fun _ hq hx => (hp.window_off hin hx).1 hq) (.inr (.inl hx)) f3
        ⟨fun hx => hn (BarFix.sub hx (by decide) (by decide)), fun hx => hx.elim
          (fun hx => hn (BarFix.sub hx (by decide) (by decide))) fun hx => hn (BarFix.sub hx (by decide) (by decide))⟩)
  · exact off1 hcp.it hit.2.1 hc.itStack

end

end

#guard_axioms Call.WGathered.late
#guard_axioms Call.WaitSame.regs_same

end ProverX64V3Clmul.Ntt.Transform
