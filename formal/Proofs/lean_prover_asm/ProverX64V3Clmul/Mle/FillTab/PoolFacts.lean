module

public import ProverX64V3Clmul.Mle.FillTab.Layout

/-!
# The pool's bytes at `fill_eq_table`'s dispatch (x86-64)

The pool's contract asks of the bytes that its threads use during the claims that they are off `drain`'s stack, off the memory
the runtime could hand out, off the workers' numbers and scratches, and off the job's bytes. Here is each part, for the memory
`d` of `drain`'s call, which keeps the run's memory `dz`; the sets are named by the dispatch's parameters (`Disp.Bar`: where the
pool's threads write; `Disp.Fixed`: with it, what the dispatch reads).

- `Disp.Bar.fixed`: a byte where the pool's threads write is one of the dispatch's shared bytes.
- `AtDisp.fixed_free`: a shared byte is off the callees' stack and none the runtime could hand out.
- `DispAt.bar_ids`, `DispAt.bar_cells`, `DispAt.reads_cells`: `Bar` is off the workers' numbers and `SCRATCH` cells, and so is
  what the dispatch reads.
- `DispAt.bar_offRt`: `Bar` is off the runtime's state (`OffRt`).
- `AtDisp.job_off`: the job's bytes are off `Bar` and off the workers' numbers; `AtDisp.out_off`: the claims write none of the
  bytes a dispatch reads.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Mle.EqTabSer (eq_add_of_inRange)

public section

section
variable [Kraken.Labels] {X : Disp} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : DataMem} {q : BitVec 64}

/-- What the pool's threads write is the pool's memory or the threads' own. -/
theorem Disp.Bar.cases (h : X.Bar d q) : PoolMem X.p X.wp X.T d q ∨ X.Work d q := by
  rcases h with h | ⟨i, hi, hT, h0, ho, hin⟩ | ⟨hT, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨i, hi, .inl ⟨hT, h0, ho, hin⟩⟩)
  · exact .inr (.inr ⟨hT, .inl h⟩)

theorem Disp.Work.fixed (h : X.Work d q) : X.Fixed d q := .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))

theorem Disp.Bar.fixed (h : X.Bar d q) : X.Fixed d q := h.cases.elim (fun h ↦ .inl ⟨h.1, h⟩) Disp.Work.fixed

/-- A worker's `WORKER_ID` is one of the threads' own words. -/
theorem Disp.work_id {i : Nat} (hi : i < X.T) (h : InRange (X.tbs i + addrOf workerIdDtpoffLabel) 8 q) : X.Work d q :=
  .inl ⟨i, hi, .inr h⟩

/-- There is a thread. -/
theorem DispAt.T_pos (h : DispAt X σ lines d) : 0 < X.T := by
  obtain ⟨_, _, -, -, -, -, h1⟩ := h.pub.topo
  exact h1

/-- **Where the pool's threads write is no thread's number**, the dispatcher's `WORKER_ID` among them. -/
theorem DispAt.bar_ids (h : DispAt X σ lines d) (hq : X.Bar d q) :
    ¬ InRange X.cell 8 q ∧ ∀ i < X.T, ¬ InRange (X.tbs i + addrOf workerIdDtpoffLabel) 8 q :=
  ⟨fun hc ↦ h.ids q hq 0 h.T_pos (h.cellE ▸ hc), h.ids q hq⟩

/-- **Where the pool's threads write is no `SCRATCH` cell.** -/
theorem DispAt.bar_cells (h : DispAt X σ lines d) (hq : X.Bar d q) :
    ∀ i < X.T, ¬ InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q := fun i hi hc ↦
  hq.cases.elim (fun hp ↦ (h.apart q (.inl ⟨hp.1, hp⟩)).2.2.2.1 i hi hc) (h.cellsApart i hi q hc).2.2

/-- **Where the pool's threads write is off the runtime's state**: not the runtime's memory, no GOT slot, in no worker's
scratch. -/
theorem DispAt.bar_offRt (h : DispAt X σ lines d) (hq : X.Bar d q) : OffRt σ X.T X.tbs X.off lines q := by
  obtain ⟨ho, hg⟩ := h.own q (Disp.shared_iff.mpr (.inl hq.fixed))
  exact ⟨ho, hg (h.bar_cells hq), fun i hi hs ↦
    hs.elim (h.bar_cells hq i hi) fun hl ↦ h.linesApart i hi q hl hq.fixed⟩

/-- **What the dispatch reads is in no `SCRATCH` cell**: the statics, `WORKER_ID`, the vtable's `call` slot, the threads' own
words. -/
theorem DispAt.reads_cells (h : DispAt X σ lines d)
    (hq : Statics q ∨ InRange X.cell 8 q ∨ InRange vtSlot 8 q ∨ X.Work d q) :
    ∀ i < X.T, ¬ InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q := fun i hi hc ↦ by
  obtain ⟨h1, h2, h3⟩ := h.cellsApart i hi q hc
  rcases hq with hq | hq | hq | hq
  · exact h1 (.inl hq)
  · exact h1 (.inr (.inr hq))
  · exact h2 hq
  · exact h3 hq

/-- **A shared byte but the lines' is none that the runtime could hand out**, in a memory that keeps `d`. -/
theorem DispAt.fixed_firm (h : DispAt X σ lines d) {d' : DataMem} (hk : Kept d d') (hq : X.Fixed d q) :
    ¬ RtMem σ X.T lines d' q := by
  have hs : X.Shared lines d q := Disp.shared_iff.mpr (.inl hq)
  rintro (ho | hn | ⟨i, hi, hl⟩)
  · exact (h.own q hs).1 ho
  · exact KeccakGkr.not_isNone_of_isSome (hk q (h.mapped q hs)) hn
  · exact h.linesApart i hi q hl hq

end

section
variable [Host] {i k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp} {lines : Nat → BitVec 64 × Nat}
  {r : List E} {m0 : MachineData} {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {lo hi : BitVec 64} {R : Nat}
  {dz : DataMem} {st : MachineState} {q : BitVec 64}

/-- **A shared byte but the lines' is off the callees' stack and none that the runtime could hand out**, at `drain`'s call. -/
theorem AtDisp.fixed_free (h : AtDisp i k rt S σ X lines r m0 σc linesc lo hi R dz st)
    (hpre : FillTabPre rt S Sc σ X lines r m0) {m : MachineData} (hrsp : rspOf m = fb m0) {T : Nat}
    (hT : T + levelBytes ≤ S) (hk : Kept dz m.dmem) (hq : X.Fixed dz q) :
    ¬ scratchRet m T q ∧ ¬ RtMem σc X.T linesc m.dmem q :=
  ⟨fun hs ↦ (h.mid.stack hpre (hpre.callee_scratchRet hrsp hT hs)).2.2.1 (Disp.shared_iff.mpr (.inl hq)),
    h.mid.disp.fixed_firm hk hq⟩

/-- A byte of the output is none of the dispatch's shared bytes. -/
theorem AtDisp.out_off (h : AtDisp i k rt S σ X lines r m0 σc linesc lo hi R dz st)
    (hpre : FillTabPre rt S Sc σ X lines r m0) (hq : (layout m0 lo hi R r).Out q) : ¬ X.Shared linesc dz q := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
  obtain ⟨h1, h2, h3⟩ := hpre.out.off hj
  exact h.mid.not_shared h1 h2 h3

/-- **The job's bytes are off what the pool's threads write and off the workers' numbers.** -/
theorem AtDisp.job_off (h : AtDisp i k rt S σ X lines r m0 σc linesc lo hi R dz st)
    (hpre : FillTabPre rt S Sc σ X lines r m0) (hq : FillJ (layout m0 lo hi R r) q) :
    ¬ X.Bar dz q ∧ ¬ InRange X.cell 8 q ∧ ∀ i < X.T, ¬ InRange (X.tbs i + addrOf workerIdDtpoffLabel) 8 q := by
  have hdisp := h.mid.disp
  have key : ¬ PoolMem X.p X.wp X.T dz q ∧ ¬ X.Work dz q := by
    have hns : ¬ X.Shared linesc dz q → ¬ PoolMem X.p X.wp X.T dz q ∧ ¬ X.Work dz q := fun hn ↦
      ⟨fun hp ↦ hn (.inl (.inl ⟨hp.1, hp⟩)), fun hw ↦ hn (Disp.shared_iff.mpr (.inl hw.fixed))⟩
    rcases hq with hq | hq | ⟨w, hw, hq⟩ | hq
    · exact hns (h.out_off hpre hq)
    · have hlen : (r.take 10).length = 10 := by simp; have := h.n16; omega
      have hdl : (r.drop 10).length = r.length - 10 := by simp
      have htab : ∀ {a : BitVec 64} {rr : List E}, Table σ m0 X σc linesc dz a rr → InRange a (24 * 2 ^ rr.length) q →
          ¬ X.Shared linesc dz q := fun ht hin ↦ by
        obtain ⟨x, hx, rfl⟩ := eq_add_of_inRange hin
        exact h.mid.born_not_shared hpre (ht.born x hx) fun ⟨i', hi', hl⟩ ↦ ht.offLines i' hi' x hx hl
      rcases hq with hq | hq
      · exact hns (htab h.high (by rwa [hdl]))
      · exact hns (htab h.low (by rwa [hlen]))
    · exact hns (h.mid.stack hpre (layout_word_byte hpre hw hq).2).2.2.1
    · refine ⟨fun hp ↦ (hdisp.apart q (.inl ⟨hp.1, hp⟩)).2.2.2.2.2 hq, ?_⟩
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      exact hdisp.constWork j hj
  exact ⟨fun hb ↦ hb.cases.elim key.1 key.2, fun hc ↦ key.2 (Disp.work_id hdisp.T_pos (hdisp.cellE ▸ hc)),
    fun i hi hc ↦ key.2 (Disp.work_id hi hc)⟩

end

#guard_axioms AtDisp.fixed_free
#guard_axioms AtDisp.job_off

end

end ProverX64V3Clmul.Mle.FillTab
