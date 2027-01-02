module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.SiteJob
public import ProverAsm.Runtime.ClaimAlloc
public import ProverAsm.Runtime.X64.DrainCause
import ProverAsm.Runtime.Order
import ProverAsm.Runtime.EndState
import ProverAsm.Heavy

/-!
# `Plan::new`'s dispatch in `execute_once` (x86-64): the memory at the end of the wait, and the claims' safety

From the site before the publication (`Pt`, its entry the same memory), the opening (`AtOpen`) and the view `m` of `drain`'s call (`AtCall`):

- `view_same`: the publication and the window leave the pool's threads, the array and the statics as they were;
- `end_keep`, `end_fixed`, `end_woken`, `end_ids`, `end_live`, `end_thr`, `end_off`, `end_map`: what a job's end (`JobEnd`) leaves of the frame, the pool,
  the statics, the runtime's blocks;
- `plan_safe`: **the claims are safe on the machine** for each cause of a refused request and each legal place of their stacks, and each real end is a `JobEnd`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64.DispSite
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverAsm.Model.Execute (RHint)

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sd : Nat} {σ : RtState} {T : Nat} {pool wp cell F : BitVec 64} {sc : Scratches} {mE : MachineData}
  {l l1 : Nat → BitVec 64 × Nat} {s m : MachineData} {o : MachineState} {job : Job} {J Wr : BitVec 64 → Prop} {σ1 : RtState} {d : DataMem}
  {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop} {q : BitVec 64}

omit [Host] in
/-- The window writes no word of the frame. -/
theorem noPriv : ¬ PrivW site F q := fun ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil

/-- **What the pool's threads may write** is of the pool's bytes, off the `Pool`. -/
theorem late_pool (P : Pt site rt S σ T pool wp cell sc mE F Sd l σ s) (h : LateFree σ wp T sc.tbs q) :
    PoolBytes σ T pool wp cell sc.tbs mE.dmem q ∧ ¬ InRange pool poolBytes q ∧ (InRange wp (workerBytes * T) q ∨ LateMem σ T sc.tbs q) := by
  obtain ⟨_, E⟩ := P.entry
  have hT := P.two
  have PF := since_facts hT E P.since P.live
  have PP := E.ready.1.2.1 hT
  have hanw : NoWrap wp (workerBytes * T) := (P.rt.2.1.2.2 _ PF.live.2.1).2.1
  have hpnw : NoWrap pool poolBytes := (P.rt.2.1.2.2 _ PF.live.1).2.1
  rcases h with h | ⟨i, -, hi, h⟩
  · exact ⟨(PF.late q h).1, (E.ready.2.2.1 hT q h).1, .inr h⟩
  · have ha : InRange wp (workerBytes * T) q := by
      have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      unfold NoWrap workerBytes at hanw
      unfold InRange workerBytes at h ⊢
      unfold workerBytes at h1
      bv_omega
    exact ⟨P.arr_in ha, fun hin ↦ not_both_of_apart PP.workers hpnw hanw hin ha, .inl ha⟩

/-- A byte of the pool and its threads, or of the function's frame: data memory at the opening, off the runtime. -/
theorem firm_byte (P : Pt site rt S σ T pool wp cell sc mE F Sd l σ s) (O : ProverAsm.Runtime.X64.DispSite.AtOpen site k rt σ T pool wp cell sc mE [] F l σ s o)
    (A : AtCall site k rt S T pool wp cell sc mE F Sd l σ job J Wr s o m)
    (h : PoolBytes σ T pool wp cell sc.tbs mE.dmem q ∨ scratchRet mE S q) : (m.dmem.get? q).isSome ∧ OffRt σ T sc.tbs sc.off l q := by
  rw [A.mapO]
  exact h.elim (fun h ↦ (P.pool_byte O.since h).2.symm) fun h ↦ P.stk_byte O.since h

omit [Host] in
/-- Such a byte is none of the runtime's memory. -/
theorem not_rtMem [Kraken.Labels] (h1 : (m.dmem.get? q).isSome) (h2 : OffRt σ T sc.tbs sc.off l q) : ¬ RtMem σ T l m.dmem q := by
  rintro (h | h | ⟨i, hi, h⟩)
  · exact h2.1 h
  · rw [← Option.not_isSome, h1] at h; cases h
  · exact h2.2.2 i hi (.inr h)

/-- The bytes of `drain`'s stack are below the frame. -/
theorem low_call (P : Pt site rt S σ T pool wp cell sc mE F Sd l σ s) (A : AtCall site k rt S T pool wp cell sc mE F Sd l σ job J Wr s o m)
    (h : scratchRet m (Sd + drainFrame) q) : F.toNat - (Sd + drainFrame + 8) ≤ q.toNat ∧ q.toNat < F.toNat := by
  have hF := P.top
  have hSd := P.low
  have hF8 : (F - 8#64).toNat = F.toNat - 8 := Fragment.sub_toNat (n := 8) (by omega)
  have e : (rspOf m - BitVec.ofNat 64 (Sd + drainFrame)).toNat = F.toNat - 8 - (Sd + drainFrame) := by
    rw [A.rspm, Fragment.sub_toNat (by rw [hF8]; omega), hF8]
  unfold scratchRet at h
  rw [Sym.inRange_iff (by rw [e]; omega), e] at h
  omega

/-- **The publication and the window leave as it was** a byte of the pool and its threads, or of the statics, off the `Pool`. -/
theorem view_same (P : Pt site rt S σ T pool wp cell sc mE F Sd l σ s) (O : ProverAsm.Runtime.X64.DispSite.AtOpen site k rt σ T pool wp cell sc mE [] F l σ s o)
    (A : AtCall site k rt S T pool wp cell sc mE F Sd l σ job J Wr s o m) (hb : PoolBytes σ T pool wp cell sc.tbs mE.dmem q)
    (np : ¬ InRange pool poolBytes q) : m.dmem.get? q = s.dmem.get? q := by
  have hns := (P.pool_byte P.since hb).1
  have hF := P.top
  have hSd := P.low
  refine (A.view q fun h ↦ ?_).trans (O.keep q np fun h ↦ hns (P.frame (frW_frame site_ok h)).1)
  rcases h with h | h | h | h
  · have hF8 : (F - 8#64).toNat = F.toNat - 8 := Fragment.sub_toNat (n := 8) (by omega)
    rw [Sym.inRange_iff (by rw [hF8]; omega), hF8] at h
    have hN : site.N = 2888 := rfl
    exact hns (P.stk q (by omega) (by omega))
  · exact np (Nat.lt_of_lt_of_le h (by decide))
  · exact np (BarFix.sub h (by decide) (by decide))
  · exact noPriv h

/-- **What a dispatch leaves as in the view**: a byte of the pool and its threads, or of the frame, that is none of the counts, that no thread writes
at a late start. -/
theorem end_keep (P : Pt site rt S σ T pool wp cell sc mE F Sd l σ s) (O : ProverAsm.Runtime.X64.DispSite.AtOpen site k rt σ T pool wp cell sc mE [] F l σ s o)
    (A : AtCall site k rt S T pool wp cell sc mE F Sd l σ job J Wr s o m)
    (hW : ∀ q, Wr q → ¬ scratchRet mE S q ∧ ¬ PoolBytes σ T pool wp cell sc.tbs mE.dmem q)
    (E : JobEnd rt T wp sc Sd l σ Wr End m d σ1 l1) (hb : PoolBytes σ T pool wp cell sc.tbs mE.dmem q ∨ scratchRet mE S q ∧ F.toNat ≤ q.toNat)
    (hc : ¬ (InRange (pool + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts pool q)) (hl : ¬ LateFree σ wp T sc.tbs q) : d.get? q = m.dmem.get? q := by
  obtain ⟨h1, h2⟩ := firm_byte P O A (hb.imp_right And.left)
  refine E.loc q ?_ fun h ↦ hb.elim (hW q h).2 fun hs ↦ (hW q h).1 hs.1
  rintro (h | h | h | h)
  · obtain ⟨a1, a2⟩ := low_call P A (show scratchRet m (Sd + drainFrame) q by unfold scratch at h; unfold scratchRet; unfold InRange at h ⊢; omega)
    exact hb.elim (fun hb ↦ (P.pool_byte P.since hb).1 (P.stk q a1 (by omega))) fun hs ↦ by omega
  · rw [A.rdim] at h; exact hc h
  · exact hl h
  · exact not_rtMem h1 h2 h

/-- **The dispatch's fixed bytes** are as before the publication. -/
theorem end_fixed (P : Pt site rt S σ T pool wp cell sc mE F Sd l σ s) (O : ProverAsm.Runtime.X64.DispSite.AtOpen site k rt σ T pool wp cell sc mE [] F l σ s o)
    (A : AtCall site k rt S T pool wp cell sc mE F Sd l σ job J Wr s o m)
    (hW : ∀ q, Wr q → ¬ scratchRet mE S q ∧ ¬ PoolBytes σ T pool wp cell sc.tbs mE.dmem q)
    (E : JobEnd rt T wp sc Sd l σ Wr End m d σ1 l1) (h : PoolFixed T wp cell q) : d.get? q = s.dmem.get? q := by
  obtain ⟨_, En⟩ := P.entry
  have hT := P.two
  have hlo := En.ready.2.2.1 hT
  have PP := En.ready.1.2.1 hT
  have PF := since_facts hT En P.since P.live
  have hanw : NoWrap wp (workerBytes * T) := (P.rt.2.1.2.2 _ PF.live.2.1).2.1
  have hpnw : NoWrap pool poolBytes := (P.rt.2.1.2.2 _ PF.live.1).2.1
  have fin : PoolBytes σ T pool wp cell sc.tbs mE.dmem q → ¬ InRange pool poolBytes q → ¬ LateFree σ wp T sc.tbs q → d.get? q = s.dmem.get? q :=
    fun hb np hl ↦ (end_keep P O A hW E (.inl hb) (fun hc ↦ np (hc.elim (fun h ↦ BarFix.sub h (by decide) (by decide))
      fun h ↦ h.elim (fun h ↦ BarFix.sub h (by decide) (by decide)) fun h ↦ BarFix.sub h (by decide) (by decide))) hl).trans (view_same P O A hb np)
  have st : DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q → d.get? q = s.dmem.get? q := fun h ↦ by
    have hro : ReadOnly cell site.vt q := h.imp_right fun h ↦ .inr (.inr h)
    refine fin (static_byte h) (fun hin ↦ P.ro_pool hro ⟨hT, .inl hin⟩) fun hl ↦ ?_
    rcases (late_pool P hl).2.2 with hl | hl
    · exact P.ro_pool hro ⟨hT, .inr (.inl hl)⟩
    · exact h.elim (hlo q hl).2.2.1 (hlo q hl).2.2.2
  rcases h with h | h | ⟨-, h⟩
  · exact st (.inl h)
  · exact st (.inr h)
  · have ha : InRange wp (workerBytes * T) q := by
      have := Nat.mul_le_mul_left workerBytes hT
      unfold InRange workerBytes at h ⊢
      unfold workerBytes at this
      omega
    refine fin (P.arr_in ha) (fun hin ↦ not_both_of_apart PP.workers hpnw hanw hin ha) ?_
    rintro (hl | ⟨i, h0, hi, hl⟩)
    · exact (hlo q hl).2.1 ha
    · have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      unfold NoWrap workerBytes at hanw
      unfold InRange workerBytes at h hl
      unfold workerBytes at h1
      bv_omega

/-- The workers' array and the workers' numbers are of the pool's bytes, off the `Pool`. -/
theorem arr_ids (P : Pt site rt S σ T pool wp cell sc mE F Sd l σ s) (h : InRange wp (workerBytes * T) q ∨ IdMem T sc.tbs q) :
    PoolBytes σ T pool wp cell sc.tbs mE.dmem q ∧ ¬ InRange pool poolBytes q := by
  rcases h with h | h
  · obtain ⟨_, En⟩ := P.entry
    have PF := since_facts P.two En P.since P.live
    exact ⟨P.arr_in h, fun hin ↦ not_both_of_apart (En.ready.1.2.1 P.two).workers (P.rt.2.1.2.2 _ PF.live.1).2.1 (P.rt.2.1.2.2 _ PF.live.2.1).2.1 hin h⟩
  · exact (late_pool P (q := q) (Or.inl (Or.inr h))).imp_right And.left

/-- **The workers that started** since the state before the publication. -/
theorem end_woken (P : Pt site rt S σ T pool wp cell sc mE F Sd l σ s) (O : ProverAsm.Runtime.X64.DispSite.AtOpen site k rt σ T pool wp cell sc mE [] F l σ s o)
    (A : AtCall site k rt S T pool wp cell sc mE F Sd l σ job J Wr s o m) (h : Woken T wp σ.thr m.dmem d) : Woken T wp σ.thr s.dmem d :=
  (Woken.of_kept fun _ hq ↦ view_same P O A (arr_ids P (.inl hq)).1 (arr_ids P (.inl hq)).2).trans h

/-- **The workers' numbers.** -/
theorem end_ids (P : Pt site rt S σ T pool wp cell sc mE F Sd l σ s) (O : ProverAsm.Runtime.X64.DispSite.AtOpen site k rt σ T pool wp cell sc mE [] F l σ s o)
    (A : AtCall site k rt S T pool wp cell sc mE F Sd l σ job J Wr s o m) (h : WorkerIdsSet T wp sc.tbs m.dmem → WorkerIdsSet T wp sc.tbs d)
    (h0 : WorkerIdsSet T wp sc.tbs s.dmem) : WorkerIdsSet T wp sc.tbs d :=
  h (h0.of_same (fun _ _ hq ↦ view_same P O A (arr_ids P (.inl hq)).1 (arr_ids P (.inl hq)).2)
    fun _ hq ↦ view_same P O A (arr_ids P (.inr hq)).1 (arr_ids P (.inr hq)).2)

/-- **Off the runtime at the job's end**: a byte that was mapped and off the runtime. -/
theorem end_off {Wr : BitVec 64 → Prop} (E : JobEnd rt T wp sc Sd l σ Wr End m d σ1 l1) (h1 : (m.dmem.get? q).isSome)
    (h2 : OffRt σ T sc.tbs sc.off l q) : OffRt σ1 T sc.tbs sc.off l1 q := by
  have hn := not_rtMem h1 h2
  obtain ⟨-, -, e3, -, e5, -, -⟩ := E.step
  refine ⟨fun h ↦ hn ?_, h2.2.1, fun i hi h ↦ h.elim (fun h ↦ h2.2.2 i hi (.inl h)) fun h ↦ hn (e3 i hi q h)⟩
  rcases e5 q h with h | h | ⟨i, hi, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨i, hi, h⟩)

/-- **The pool's blocks are live at the end.** -/
theorem end_live (P : Pt site rt S σ T pool wp cell sc mE F Sd l σ s) (hE : mE.dmem = s.dmem) (E : JobEnd rt T wp sc Sd l σ Wr End m d σ1 l1)
    {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (h : ∃ q, InRange b.1 b.2 q ∧ PoolMem pool wp T s.dmem q) : b ∈ σ1.live := by
  obtain ⟨q, h1, h2⟩ := h
  refine E.step.2.2.2.1 b hb fun i hi e ↦ ?_
  rw [e] at h1
  exact (P.pool_byte P.since (.inl (.inl (by rw [hE]; exact h2)))).2.1.2.2 i hi (.inr h1)

/-- **The threads' records are live at the end.** -/
theorem end_thr (P : Pt site rt S σ T pool wp cell sc mE F Sd l σ s) (E : JobEnd rt T wp sc Sd l σ Wr End m d σ1 l1) {i : Nat} (h0 : 0 < i)
    (hi : i < T) : (σ.thr i, threadBytes) ∈ σ1.live := by
  obtain ⟨_, En⟩ := P.entry
  exact E.step.2.2.2.1 _ ((En.ready.1.2.2.2.2.2.2.1 P.two).2.2.2 i h0 hi).1 fun j _ ↦ threadBlock_ne_line _ _

end

/-! ## The claims -/

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell F : BitVec 64} {sc : Scratches} {mE : MachineData}
  {l : Nat → BitVec 64 × Nat} {s m : MachineData} {o : MachineState} {e : PlanEnv} {ls : List (List RHint × Nat)} {hp : Nat → BitVec 64}
  {stop J₀ I : MachineState → Prop} {slot priv : BitVec 64 → Prop} {out : Int64}

/-- **`Plan::new`'s claims are safe on the machine**, for each cause `short` of a refused request and each legal place of their stacks, with the stops `stop`: at each
real end the job's end (`JobEnd`, every task's part in its slot), the workers that started, and their numbers. -/
theorem plan_safe (h : PlanAt S σ0 T pool wp cell sc mE F Sd l σ e ls hp s) (hcl : ∀ w, ClosFns rt Sd (sc.tbs w) stop)
    (DA : DispatchAt rt Sd T sc.tbs sc.off (planJob e) cell σ l wp o m slot priv out J₀ I stop)
    (hm : ∀ q, planJ s.dmem e ls hp q → m.dmem.get? q = s.dmem.get? q) (hmap : ∀ q, (m.dmem.get? q).isSome = (s.dmem.get? q).isSome)
    (hJ : ∀ stk mem, JobOk (dispOf rt Sd T sc.tbs sc.off (planJob e) cell σ l 0 m slot priv stop stk mem) (planJ s.dmem e ls hp) (fun _ ↦ JobRd s.dmem e ls hp)
      fun c ↦ e.Slots c.start c.stop) (short : Prop) (stk : Nat → BitVec 64) (mem : DataMem) (P : ProverAsm.Runtime.Placed Sd T stk σ m mem) :
    ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot),
      @Safe (Host.because short) (dispOf rt Sd T sc.tbs sc.off (planJob e) cell σ l 0 m slot priv (orCause allocN stop short) stk mem) (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem Sd T stk m j M d →
        ∀ σ' d', Late rt T wp sc.tbs γ.rt d σ' d' → (∃ l', JobEnd rt T wp sc Sd l σ (e.Slots 0 e.tasks) (fun _ d σ' l' ↦ PlanEnd s.dmem e ls hp T σ l d σ' l') m d' σ' l') ∧
          Woken T wp σ.thr m.dmem d' ∧ (WorkerIdsSet T wp sc.tbs m.dmem → WorkerIdsSet T wp sc.tbs d')) X Inv fp := by
  have hwp := there_wp DA.there
  subst hwp
  have hW : ∀ c q, ClaimOf T e.tasks c → e.Slots c.start c.stop q → e.Slots 0 e.tasks q := fun c q hc ↦ slots_sub h.mem.slotsNW (Nat.le_of_lt hc.1) hc.2.1
  have hhu : HoleUnmapped m.dmem := fun q hq ↦ by
    rw [← Option.not_isSome, hmap q, Option.not_isSome]
    exact h.hole q hq
  have hA := DA.restop (orCause_ok allocN_ok DA.stops short)
  have hrun0 := @plan_claims (Host.because short)
  have hrun : @ClaimRunSlots (Host.because short) rt Sd T sc.tbs False (planJob e) cell (planJ s.dmem e ls hp) .none (fun _ ↦ JobRd s.dmem e ls hp) (fun c ↦ e.Slots c.start c.stop)
      (PartsOf s.dmem e ls hp) _ (orCause allocN stop short) m.dmem := fun c hc m' ks h1 h2 h3 h4 hh h5 ↦
    hrun0 (T := T) (tbs := sc.tbs) (job := planJob e) (cell := cell) (J := planJ s.dmem e ls hp) (h.mem.because short) (fun w _ ↦ (hcl w).2 short) rfl rfl rfl (fun _ h ↦ h) c hc m' ks h1 h2 h3 h4 hh fun q hq ↦
      (h5 q hq).trans (hm q (hq.1.imp_right (hW c q hc)))
  have E := hA.entry stk mem
  have hB := hA.pool stk mem
  have hK : SlotUse T (planJob e).tasks (planJ s.dmem e ls hp) .none (fun _ ↦ JobRd s.dmem e ls hp) (fun c ↦ e.Slots c.start c.stop) (PartsOf s.dmem e ls hp) m.dmem := plan_use h.mem rfl _
  have hJ' := (hJ stk mem).restop (orCause allocN stop short)
  obtain ⟨X, Inv, fp, hs⟩ := ClaimRunSlots.safe (H := Host.because short)
    (D := dispOf rt Sd T sc.tbs sc.off (planJob e) cell σ l 0 m slot priv (orCause allocN stop short) stk mem)
    hrun E hB P hK hJ' hhu fun hx ↦ False.elim hx
  refine ⟨X, Inv, fp, @Safe.post_mono (Host.because short) _ _ _ _ _ _ hs fun γ M h1 j hj d hd σ' d' hl ↦ ?_⟩
  obtain ⟨cs, gs, h1, h2, h3⟩ := h1 j hj d hd σ' d' hl
  have hr : SlotReal (dispOf rt Sd T sc.tbs sc.off (planJob e) cell σ l 0 m slot priv stop (fun _ ↦ 0) m.dmem) False False .none (fun c ↦ e.Slots c.start c.stop)
      (PartsOf s.dmem e ls hp) { γ with rt := σ' } d' := ⟨cs, gs, h1, fun w hw ↦ ⟨(h2 w hw).1, (h2 w hw).2⟩, h3⟩
  obtain ⟨-, -, -, -, -, hr⟩ := hr.out
  exact plan_end h.mem rfl hr

end

end

#guard_axioms end_fixed
#guard_axioms plan_safe

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
