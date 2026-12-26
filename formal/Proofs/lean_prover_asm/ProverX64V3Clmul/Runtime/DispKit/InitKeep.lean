module

public import ProverX64V3Clmul.Runtime.DispKit.InitInl
public import ProverX64V3Clmul.Runtime.DispKit.InitSite

/-!
# Inline pool dispatches: the state before the setups across a dispatch that ran inline (x86-64)

A dispatch with fewer than two tasks or threads leaves `POOL` not set up (`AtDoneU`). `AtDoneU.setupAt`: its end has
the state before the setups again (`SetupAt`), the runtime at `σ'` and the dispatcher's scratch holding `lines' 0`, so
the next dispatch's head has `HeadInvU` (`HeadInvU.of_setup`). Its hypothesis on the job, `hBf`: the job's own writes
`Bf` hold none of the bytes a setup reads or writes.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Trace (add_ofNat_zero)

public section

/-- A byte `0`: a one-byte word `0`. -/
private theorem word1_of_get {d : DataMem} {a : BitVec 64} (h : d.get? a = some 0) : WordAt d a 1 0 := by
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero, h]
    rfl
  · simp only [wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [add_ofNat_zero, h]
    rfl

/-- **The head's walk writes `IN_TASK` and the call's stack.** -/
theorem headW_stk [Kraken.Labels] {K : DispSite} {c : DispCtx} (hf : FrameOk K c) (hsl : slotsOk K = true)
    {q : BitVec 64} (h : HeadW K c q) : q = c.X.it ∨ K.Stk c q := by
  rcases h with h | h | ⟨s, hs, h⟩
  · exact .inl h
  · exact .inr (hf.frame_stk (low_frame hf h))
  · have hs8 := of_decide_eq_true (List.all_eq_true.mp hsl s hs)
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
    rw [add_add_ofNat]
    exact .inr (hf.frame_stack (by omega))

variable [Host] {K : DispSite} {k : Nat} {c : DispCtx} {σ σ' : RtState} {line : BitVec 64 × Nat}
  {lines' : Nat → BitVec 64 × Nat} {Bf : BitVec 64 → Prop}
  {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop}
  {d0 : MachineData} {st : MachineState}

/-- **The state before the setups at the end of a dispatch that ran inline**, from the head's (`hS`, `hA`), and
`TOPOLOGY`'s counts kept. -/
theorem AtDoneU.setupAt (hS : SetupSite K c σ d0)
    (hL : SetupLayout c.X.it c.X.cell (scratchCell (c.X.tbs 0) c.X.off)) (hsl : slotsOk K = true)
    (hA : SetupAt σ c.X.it c.X.cell c.X.tbs c.X.off line d0.dmem)
    (hBf : ∀ q, Bf q → ¬ SetupBytes c.X.it c.X.cell (scratchCell (c.X.tbs 0) c.X.off) q)
    (h : AtDoneU K k c σ line Bf Val d0 σ' lines' st) :
    SetupAt σ' c.X.it c.X.cell c.X.tbs c.X.off (lines' 0) st.data.dmem ∧
      ∀ T, TopologyAt T d0.dmem → TopologyAt T st.data.dmem := by
  obtain ⟨m, m', -, hk0, -, ⟨-, htls, -, -, hown, hnew, -⟩, -, hsm⟩ := h.eff
  -- The head's writes hold none of those bytes but `IN_TASK`.
  have hWs : ∀ q, SetupBytes c.X.it c.X.cell (scratchCell (c.X.tbs 0) c.X.off) q → q ≠ c.X.it → ¬ HeadW K c q :=
    fun q hq hi hw ↦ (headW_stk hS.fr hsl hw).elim hi fun hs ↦ (hS.stkOff q hs).1 hq
  -- Nor does the memory the runtime could change.
  have hno : ∀ q (d : DataMem), Kept d0.dmem d → SetupBytes c.X.it c.X.cell (scratchCell (c.X.tbs 0) c.X.off) q →
      ¬ RtMem σ 1 (lineU line) d q := fun q d hk hq hr ↦ by
    rcases hr with hr | hr | ⟨_, _, hr⟩
    · exact hA.own q hq hr
    · exact not_isNone_of_isSome (hk q (hA.mapped hq)) hr
    · exact hA.not_line (hA.offLive q hq) hr
  have hag : ∀ q, SetupBytes c.X.it c.X.cell (scratchCell (c.X.tbs 0) c.X.off) q → q ≠ c.X.it →
      st.data.dmem.get? q = d0.dmem.get? q := fun q hq hi ↦ h.same q fun hx ↦ by
    rcases hx with hx | hx | hx | hx
    · exact hWs q hq hi hx
    · exact (hS.stkOff q (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))).1 hq
    · exact hBf q hx hq
    · exact hno q d0.dmem (fun _ hq' ↦ hq') hq hx
  have hk' : Kept m'.dmem st.data.dmem := fun q hq ↦ by
    by_cases hw : HeadW K c q
    · rcases headW_stk hS.fr hsl hw with rfl | hs
      · have hit : SetupBytes c.X.it c.X.cell (scratchCell (c.X.tbs 0) c.X.off) c.X.it :=
          .inl (.inr (.inr (.inr (.inl rfl))))
        exact h.kept _ (hno _ d0.dmem (fun _ hq' ↦ hq') hit) (hA.mapped hit)
      · refine h.kept q (fun hr ↦ ?_) (hS.stkMapped q hs)
        rcases hr with hr | hr | ⟨_, _, hr⟩
        · exact hS.stkOwn q hs hr
        · exact not_isNone_of_isSome (hS.stkMapped q hs) hr
        · exact hA.not_line (hS.stkOff q hs).2 hr
    · rw [hsm q hw]
      exact hq
  obtain ⟨hsa, hll, -, hcl, ht0, hwd, hlv⟩ := htls 0 Nat.zero_lt_one
  refine ⟨{
    uninit := h.uninit
    cell0 := hA.cell0
    noPanic := WordAt.of_agree hA.noPanic fun i hi ↦ ?_
    poolMap := fun i hi ↦ h.kept _ (hno _ d0.dmem (fun _ hq ↦ hq) (.inl (.inr (.inl (inRange_of_lt _ hi)))))
      (hA.poolMap i hi)
    topoMap := fun i hi ↦ h.kept _ (hno _ d0.dmem (fun _ hq ↦ hq) (.inl (.inl (inRange_of_lt _ hi)))) (hA.topoMap i hi)
    inTask := word1_of_get h.it
    cellW := hA.cellW.of_agree fun i hi ↦ ?_
    tls := fun i hi ↦ ?_
    own := fun q hq ho ↦ hno q m.dmem hk0 hq (hown q ho)
    offLive := fun q hq b hb hin ↦ ?_ }, fun T ht ↦
      ProverX64V3Clmul.Runtime.TopologyAt.of_agree ht fun i hi ↦ ?_⟩
  · have hq := inRange_of_lt (addrOf globalPanicCountLabel) hi
    exact hag _ (.inl (.inr (.inr (.inl hq)))) fun e ↦ hL.itPanic (e ▸ hq)
  · have hq := inRange_of_lt c.X.cell hi
    exact hag _ (.inl (.inr (.inr (.inr (.inr hq))))) fun e ↦ hL.itCell (e ▸ hq)
  · obtain rfl : i = 0 := by omega
    refine ⟨hsa.of_sameOutside hk' hsm fun j hj _ hw ↦ ?_, hll, fun j hj hne ↦ absurd (by omega) hne, hcl, ht0,
      fun q hq ↦ ⟨hk' q (hwd q hq).1, (hwd q hq).2⟩, hlv⟩
    have hq := inRange_of_lt (scratchCell (c.X.tbs 0) c.X.off) hj
    exact hWs _ (.inr hq) (fun e ↦ hL.itSc (e ▸ hq)) hw
  · by_cases hold : b ∈ σ.live
    · exact hA.offLive q hq b hold hin
    · exact hno q m.dmem hk0 hq (hnew b hb hold q hin)
  · have hq : InRange (addrOf topologyLabel) topoSize (addrOf topologyLabel + BitVec.ofNat 64 i) :=
      inRange_of_lt _ (Nat.lt_of_lt_of_le hi (by decide))
    exact hag _ (.inl (.inl hq)) (hL.topoOff _ hq).1

end

#guard_axioms AtDoneU.setupAt

end ProverX64V3Clmul.DispKit
