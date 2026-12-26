module

public import ProverX64V3Clmul.Runtime.DispKit.InitKeep
public import ProverAsm.Contract.Runtime.PoolAfter

/-!
# A dispatch that ran in place with the pool not set up is a call that dispatches

A dispatch of fewer than two tasks leaves `POOL` not set up (`AtDoneU`). `AtDoneU.dispatchRt` makes it a call that
dispatches (`DispatchRtAfter`) from the head's data to the end's, one worker before and after, given the head's facts
before the setup (`HeadInvU`) and two threads or more.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (PubBytes Statics TopologyAt.of_agree RtAt.of_same)

public section

/-- **The head's walk writes `IN_TASK` and the frame.** -/
theorem headW_frame [Kraken.Labels] {K : DispSite} {c : DispCtx} (hf : FrameOk K c) (hsl : slotsOk K = true)
    {q : BitVec 64} (h : HeadW K c q) : q = c.X.it ∨ InRange c.base K.fsz q := by
  rcases h with h | h | ⟨s, hs, h⟩
  · exact .inl h
  · exact .inr (low_frame hf h)
  · have hs8 := of_decide_eq_true (List.all_eq_true.mp hsl s hs)
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
    rw [add_add_ofNat]
    exact .inr (inRange_of_lt _ (by omega))

variable [Host] {K : DispSite} {k : Nat} {c : DispCtx} {σ σ' : RtState} {line : BitVec 64 × Nat}
  {lines lines' : Nat → BitVec 64 × Nat} {Bf : BitVec 64 → Prop}
  {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop}
  {d0 : MachineData} {st : MachineState}

/-- **A dispatch of `n < 2` tasks that ran in place, the pool not set up, is a call that dispatches**, from the head's
data `d0` (the runtime at `σ`, the dispatcher's scratch holding `lines 0`) to the end's (`σ'`, `lines'`), one worker
before and after. -/
theorem AtDoneU.dispatchRt (hU : HeadInvU K c σ line d0) (hl : lines 0 = line) (hsl : slotsOk K = true)
    (h2 : 2 ≤ c.X.T) (hlt : c.X.T < 2 ^ 64) {n : Nat} (hn : n < 2) (hw0 : c.X.w0 = 0)
    (hcell : c.X.cell = c.X.tbs 0 + addrOf workerIdDtpoffLabel) (hcnw : NoWrap c.X.cell 8)
    (hcg : CellsGot 1 c.X.tbs c.X.off) (hBf : ∀ q, Bf q → ¬ SharedU c line q)
    (h : AtDoneU K k c σ line Bf Val d0 σ' lines' st) {pool wp : BitVec 64} :
    DispatchRtAfter c.rt σ σ' c.X.T 1 1 n pool wp pool wp c.X.cell ⟨c.X.tbs, c.X.off, lines⟩
      ⟨c.X.tbs, c.X.off, lines'⟩ [] d0 st.data := by
  obtain ⟨m, m', -, hk0, -, ⟨hrt', htls', hln, hlive, hown, hnew, hthr⟩, -, hsm⟩ := h.eff
  subst hl
  -- what the runtime could change at the call is what it could at the head
  have rtm : ∀ q, RtMem σ 1 (lineU (lines 0)) m.dmem q → RtMem σ 1 lines d0.dmem q := by
    rintro q (h1 | h1 | ⟨i, hi, h1⟩)
    · exact .inl h1
    · exact .inr (.inl (isNone_of_kept hk0 h1))
    · exact .inr (.inr ⟨0, Nat.one_pos, h1⟩)
  -- a byte the head's walk or the clear writes
  have hW : ∀ q, HeadW K c q → ¬ σ.own q ∧ GotApart q 1 ∧ (d0.dmem.get? q).isSome ∧
      ¬ InRange (lineBlock (lines 0)).1 (lineBlock (lines 0)).2 q := fun q hq ↦ by
    rcases headW_stk hU.fr hsl hq with rfl | hs
    · exact ⟨(hU.own _ sharedU_it).1, hU.pub.itGot, hU.mapped _ sharedU_it, fun hin ↦
        hU.lineApart _ hin (.inr (.inl (inRange_self _)))⟩
    · refine ⟨hU.stkOwn q hs, fun l hl i hi hin ↦ ?_, hU.stkMapped q hs, fun hin ↦ hU.stackX q hs (.inl hin)⟩
      obtain ⟨j, hj, he⟩ := eq_add_of_inRange hin
      obtain rfl : j = 0 := by omega
      rw [BitVec.add_zero] at he
      exact hU.stkGot l hl i hi (he ▸ hs)
  have hWown : ∀ q, HeadW K c q → ¬ σ'.own q := fun q hq ho ↦ by
    obtain ⟨h1, -, h3, h4⟩ := hW q hq
    rcases hown q ho with h | h | ⟨i, -, h⟩
    · exact h1 h
    · exact not_isNone_of_isSome h3 (isNone_of_kept hk0 h)
    · exact h4 h
  have hk' : Kept m'.dmem st.data.dmem := fun q hq ↦ by
    by_cases hw : HeadW K c q
    · refine h.kept q (fun hr ↦ ?_) (hW q hw).2.2.1
      rcases hr with hr | hr | ⟨_, _, hr⟩
      · exact (hW q hw).1 hr
      · exact not_isNone_of_isSome (hW q hw).2.2.1 hr
      · exact (hW q hw).2.2.2 hr
    · rw [hsm q hw]
      exact hq
  -- the statics and `WORKER_ID`: kept
  have keep : ∀ q, PubBytes c.X.it c.X.cell q → q ≠ c.X.it → st.data.dmem.get? q = d0.dmem.get? q :=
    fun q hq hi ↦ h.same q fun hx ↦ by
      have hsh : SharedU c (lines 0) q := .inr hq
      rcases hx with hx | hx | hx | hx | hx | ⟨_, _, hx⟩
      · exact (headW_stk hU.fr hsl hx).elim hi (hU.not_stk hsh)
      · exact hU.not_stk hsh (hU.fr.out_stack hx).1
      · exact hBf q hx hsh
      · exact (hU.own q hsh).1 hx
      · exact not_isNone_of_isSome (hU.mapped q hsh) hx
      · exact hU.lineApart q hx hq
  have statKeep : ∀ q, Statics q → st.data.dmem.get? q = d0.dmem.get? q := fun q hq ↦
    keep q (.inl hq) fun e ↦ hU.pub.itStatics (e ▸ hq)
  have hstate : PoolState σ' c.X.T 1 pool wp c.X.cell ⟨c.X.tbs, c.X.off, lines'⟩ st.data.dmem := by
    refine .inr ⟨rfl, h2, hlt, TopologyAt.of_agree hU.pub.topo fun i hi ↦ statKeep _ (.inl (inRange_of_lt _ hi)),
      h.uninit, WordAt.of_agree hU.noPanic fun i hi ↦ statKeep _ (.inr (.inr (inRange_of_lt _ hi))),
      fun i hi ↦ h.kept _ (fun hr ↦ ?_) (hU.poolMap i hi), hU.poolNw, hU.poolGot, hcell, hcnw, ?_, fun i hi ↦ ?_, hcg⟩
    · have hq := inRange_of_lt (addrOf poolLabel) hi
      rcases hr with hr | hr | ⟨_, _, hr⟩
      · exact hU.poolOwn _ hq hr
      · exact not_isNone_of_isSome (hU.poolMap i hi) hr
      · exact (hU.poolOff _ hq).2.2.2.2.1 hr
    · rw [← hw0]
      refine hU.pub.cellW.of_agree fun i hi ↦ ?_
      have hq := inRange_of_lt c.X.cell hi
      exact keep _ (.inr (.inr hq)) fun e ↦ hU.pub.itCell (e ▸ hq)
    · obtain rfl : i = 0 := by omega
      obtain ⟨t1, t2, -, t4⟩ := htls' 0 Nat.one_pos
      refine ⟨t1.of_sameOutside hk' hsm fun j hj _ hw ↦ ?_, t2, fun j hj hij ↦ absurd (show 0 = j by omega) hij,
        t4.1, t4.2.1, fun q hq ↦ ⟨hk' q (t4.2.2.1 q hq).1, (t4.2.2.1 q hq).2⟩, t4.2.2.2⟩
      have hs := hU.scr _ (inRange_of_lt _ hj)
      exact (headW_stk hU.fr hsl hw).elim hs.2 hs.1
  refine ⟨⟨hstate, rfl, rfl, fun e ↦ by omega, fun _ hn' ↦ by omega, fun _ _ ↦ rfl⟩,
    RtAt.of_same hrt' hk' hsm hWown fun l hl i hi hq ↦ (hW _ hq).2.1 l hl i hi (inRange_self _),
    fun b hb hnb _ ↦ hlive b hb fun i hi e ↦ hnb ?_, fun q hq ↦ absurd hq.1 (by decide),
    fun i hi hi' ↦ absurd hi (by omega), fun i hi p hp ↦ .inl (rtm p (hln i hi p hp)),
    fun b hb hn' p hp ↦ .inl (rtm p (hnew b hb hn' p hp)), fun p hp ↦ ?_, fun _ ↦ hthr⟩
  · exact List.mem_map.mpr ⟨0, List.mem_range.mpr Nat.one_pos, e.symm⟩
  · rcases hown p hp with h | h | ⟨_, _, h⟩
    · exact .inl h
    · exact .inr (.inl (isNone_of_kept hk0 h))
    · exact .inr (.inr ⟨_, List.mem_map.mpr ⟨0, List.mem_range.mpr Nat.one_pos, rfl⟩, h⟩)

end

#guard_axioms AtDoneU.dispatchRt

end ProverX64V3Clmul.DispKit
