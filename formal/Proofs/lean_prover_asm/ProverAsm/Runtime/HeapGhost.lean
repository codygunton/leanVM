module

public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.Drain

/-!
# A dispatch's heap gains only allowed blocks (`HeapOld`), from `drain`'s contract as it is

`DrainPost` and `DrainPostAnyOrder` state the job's heap live at the return (`JobHeap`), not which blocks it gained
(`HeapOld`). `drain`'s contract holds for every heap `H` a job names, so the caller picks one that carries the fact:
`guardHeap H Ok d` is `H d` where `Ok (H d)`, and `H d` with a block at address `0` where not. No live block is at
address `0` (`LiveMapped`), so where the guarded heap is live, `Ok (H d)` holds.

- `HeapOk G σ T lines`: each block of the heap is one of `G`, was not live in `σ` or was a scratch line there;
- `JobSpecInLive.guardHeap`: a claim's `HeapOld` keeps `HeapOk` from `drain`'s entry, for claims from runtime states
  that hand out only what the runtime could at the entry (the contract's `Fresh`, taken as `RtMem`);
- `StepsRealizedOk`, `StepsRealizedOk.guard`: the linearizable route's code realization, with the machine's heap
  `HeapOk` wherever the job's representation holds, gives the realization for the guarded heap;
- `heapOld_of_guard`: the guarded heap live at the return gives `HeapOld`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- Each block of `L` is one of `G`, was not live in `σ`, or was one of the scratch lines `lines`. -/
def HeapOk (G : List (BitVec 64 × Nat)) (σ : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (L : List (BitVec 64 × Nat)) : Prop :=
  ∀ b ∈ L, b ∈ G ∨ b ∉ σ.live ∨ ∃ i < T, b = lineBlock (lines i)

open Classical in
/-- **The heap `H` that is live only where `Ok` holds of it**: with a block at address `0` where not. -/
noncomputable def guardHeap (H : DataMem → List (BitVec 64 × Nat)) (Ok : List (BitVec 64 × Nat) → Prop)
    (d : DataMem) : List (BitVec 64 × Nat) :=
  if Ok (H d) then H d else (0, 0) :: H d

section
variable {H : DataMem → List (BitVec 64 × Nat)} {Ok : List (BitVec 64 × Nat) → Prop} {d : DataMem}

theorem guardHeap_eq (h : Ok (H d)) : guardHeap H Ok d = H d := by simp [guardHeap, h]

theorem mem_guardHeap {b : BitVec 64 × Nat} (h : b ∈ H d) : b ∈ guardHeap H Ok d := by
  unfold guardHeap
  split
  · exact h
  · exact List.mem_cons_of_mem _ h

/-- Where the guarded heap is live, `Ok` holds of the heap. -/
theorem ok_of_live {σ : RtState} {d' : DataMem} (hla : LiveApart σ d') (h : ∀ b ∈ guardHeap H Ok d, b ∈ σ.live) :
    Ok (H d) := by
  by_cases hok : Ok (H d)
  · exact hok
  · exact absurd rfl (hla.2.2 (0, 0) (h _ (by simp [guardHeap, hok]))).2.2.1

/-- The guarded heap reads what the heap reads. -/
theorem HeapReads.guard {J : BitVec 64 → Prop} (h : HeapReads J H) : HeapReads J (guardHeap H Ok) := by
  intro d d' hag
  have e := h d d' fun p hp ↦ hag p (hp.imp_right fun ⟨b, hb, hin⟩ ↦ ⟨b, mem_guardHeap hb, hin⟩)
  unfold guardHeap
  rw [e]

end

section
variable [Kraken.Labels] {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
  {lines : Nat → BitVec 64 × Nat} {d : DataMem}

omit [Kraken.Labels] in
/-- **A block whose first byte the runtime could hand out was not live, or was a scratch line.** -/
theorem not_live_or_line_of_first (hla : LiveApart σ d) (htls : TlsScratch σ T tbs off lines d)
    {b : BitVec 64 × Nat} (h : RtMem σ T lines d b.1) : b ∉ σ.live ∨ ∃ i < T, b = lineBlock (lines i) := by
  by_cases hb : b ∈ σ.live
  · refine .inr ?_
    have hpos := (hla.2.2 b hb).2.2.2.2.1
    have e0 : b.1 + BitVec.ofNat 64 0 = b.1 := BitVec.add_zero _
    rcases h with h | h | ⟨i, hi, hin⟩
    · exact absurd (e0.symm ▸ h) (hla.1 b hb 0 hpos)
    · have := (hla.2.2 b hb).1 0 hpos
      rw [e0] at this
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · refine ⟨i, hi, Classical.byContradiction fun hne ↦ ?_⟩
      have hl : 0 < lineBytes * (lines i).2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hin
      exact live_not_both hla hb ((htls i hi).2.1 (Nat.pos_of_mul_pos_left hl)) hne
        (by unfold InRange; simpa using hpos) hin
  · exact .inl hb

/-- **The guarded heap live at a return gives `HeapOld`** from the memory whose heap is `HeapOk`'s `G`, and the heap
itself live there. -/
theorem heapOld_of_guard {H : DataMem → List (BitVec 64 × Nat)} {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    {m m' : MachineData} (hla : LiveApart σ' m'.dmem)
    (h : JobHeap σ' T tbs off lines' (guardHeap H (HeapOk (H m.dmem) σ T lines)) m'.dmem) :
    guardHeap H (HeapOk (H m.dmem) σ T lines) m'.dmem = H m'.dmem ∧ JobHeap σ' T tbs off lines' H m'.dmem ∧
      HeapOld H σ T lines lines' m m' := by
  have hok := ok_of_live hla fun b hb ↦ (h b hb).1
  have e := guardHeap_eq hok
  have hH : JobHeap σ' T tbs off lines' H m'.dmem := fun b hb ↦ h b (e ▸ hb)
  refine ⟨e, hH, fun b hb ↦ (hok b hb).imp_right (·.imp_right fun ⟨i, hi, hl⟩ ↦ ⟨i, hi, hl, fun k hk hk' ↦ ?_⟩)⟩
  have hpos := (hla.2.2 b (hH b hb).1).2.2.2.2.1
  have hin : InRange b.1 b.2 b.1 := by unfold InRange; simpa using hpos
  exact ((hH b hb).2 b.1 hin).2.2 k hk (.inr (hk' ▸ hin))

/-- **What the guarded heap live at a memory says** (not vacuous, and nothing more): the heap is live there and the
guard holds of it. -/
theorem jobHeap_guard_iff {H : DataMem → List (BitVec 64 × Nat)} {Ok : List (BitVec 64 × Nat) → Prop}
    (hla : LiveApart σ d) : JobHeap σ T tbs off lines (guardHeap H Ok) d ↔ JobHeap σ T tbs off lines H d ∧ Ok (H d) := by
  refine ⟨fun h ↦ ⟨fun b hb ↦ h b (mem_guardHeap hb), ok_of_live hla fun b hb ↦ (h b hb).1⟩, fun ⟨h, hok⟩ b hb ↦ ?_⟩
  exact h b (guardHeap_eq hok ▸ hb)

omit [Kraken.Labels] in
/-- The guard holds of the heap at the entry, so the guarded heap is the heap there. -/
theorem guardHeap_entry {H : DataMem → List (BitVec 64 × Nat)} :
    guardHeap H (HeapOk (H d) σ T lines) d = H d := guardHeap_eq fun _ h ↦ .inl h

end

section
variable [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job} {cell : BitVec 64}
  {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop}
  {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop} {H : DataMem → List (BitVec 64 × Nat)}

/-- **A job's claims keep the guarded heap**, from runtime states that hand out only what the runtime at `σ0` could
in `d0` (`drain`'s entry): a block a claim adds was not live at its entry or was a line there, so its bytes are
memory the runtime could hand out at `drain`'s entry, so it was not live there or was a line. -/
theorem JobSpecInLive.guardHeap {Fresh : BitVec 64 → Prop} {σ0 : RtState} {lines0 : Nat → BitVec 64 × Nat}
    {d0 : DataMem} {G : List (BitVec 64 × Nat)}
    (h : JobSpecInLive rt S T tbs off job cell Inv J Ready eff Same H Fresh (LiveInHeap T H))
    (hla : LiveApart σ0 d0) (htls : TlsScratch σ0 T tbs off lines0 d0)
    (hFr : ∀ p, RtMem σ0 T lines0 d0 p → Fresh p) :
    JobSpecInLive rt S T tbs off job cell Inv J Ready eff Same (guardHeap H (HeapOk G σ0 T lines0))
      (RtMem σ0 T lines0 d0) (LiveInHeap T (Runtime.guardHeap H (HeapOk G σ0 T lines0))) := by
  rintro hcg cl hcl σ lines m ⟨⟨hcp, ⟨hjh, hos⟩, hrt, hts, hoff⟩, hfr⟩
  have hok := ok_of_live hrt.2.1 fun b hb ↦ (hjh b hb).1
  have e := guardHeap_eq hok
  refine (h hcg cl hcl σ lines m ⟨⟨hcp, ⟨fun b hb ↦ hjh b (mem_guardHeap hb), fun b hb ↦ hos b (mem_guardHeap hb)⟩, hrt,
    hts, hoff⟩, fun p hp ↦ hFr p (hfr p hp)⟩).mono fun st hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, σ', lines', hpost, hst, hjh', hold, hnl, hmono⟩
  have hok' : HeapOk G σ0 T lines0 (H st.data.dmem) := by
    intro b hb
    have hlive := (hjh' b hb).1
    have hpos := (hst.1.2.1.2.2 b hlive).2.2.2.2.1
    have hin : InRange b.1 b.2 b.1 := by unfold InRange; simpa using hpos
    rcases hold b hb with h1 | h1 | ⟨i, hi, h1, -⟩
    · exact hok b h1
    · exact .inr (not_live_or_line_of_first hla htls (hfr _ (hst.2.2.2.2.2 b hlive h1 _ hin)))
    · exact .inr (not_live_or_line_of_first hla htls (hfr _ (.inr (.inr ⟨i, hi, h1 ▸ hin⟩))))
  have e' := guardHeap_eq hok'
  refine ⟨hpc, hsp, σ', lines', hpost, hst, fun b hb ↦ hjh' b (e' ▸ hb), fun b hb ↦ ?_, ?_, fun b hb ↦ ?_⟩
  · rw [e]
    exact hold b (e' ▸ hb)
  · rw [e']
    exact hnl
  · rw [e']
    exact hmono b (e ▸ hb)

/-- `JobSpecInLive` without its bound on the live blocks. -/
theorem JobSpecInLive.jobSpecIn {Fresh : BitVec 64 → Prop} {Live : LiveBound}
    (h : JobSpecInLive rt S T tbs off job cell Inv J Ready eff Same H Fresh Live) :
    JobSpecIn rt S T tbs off job cell Inv J Ready eff Same H Fresh :=
  fun hcg cl hcl σ lines m hm ↦ (h hcg cl hcl σ lines m hm).mono fun _ hpo ↦
    hpo.imp_left fun ⟨h1, h2, σ', lines', h3, h4, h5, h6, _⟩ ↦ ⟨h1, h2, σ', lines', h3, h4, h5, h6⟩

/-- **A linearizable job's code realizes its steps, its heap gaining only allowed blocks**: `StepsRealized`, by a
representation that holds only of memories whose heap is `HeapOk` from `drain`'s entry `m`. -/
def StepsRealizedOk (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat)) {Loc : Type}
    (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
    (Same : DataMem → DataMem → Prop) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (Free : BitVec 64 → Prop) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  ∃ Rep Priv Rd Wr segs At, CodeSteps rt S T tbs off job cell L steps l0 Same Inv J Ready Free σ lines H m
    O Rep Priv Rd Wr segs At ∧ ∀ M s, Rep M s → HeapOk (H m.dmem) σ T lines (H M)

variable {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)} {Loc : Type}
  {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc} {Free : BitVec 64 → Prop}
  {σ : RtState} {lines : Nat → BitVec 64 × Nat} {m : MachineData}

theorem StepsRealizedOk.realized
    (h : StepsRealizedOk rt S T tbs off job cell L O steps l0 Same Inv J Ready Free σ lines H m) :
    StepsRealized rt S T tbs off job cell L O steps l0 Same Inv J Ready Free σ lines H m :=
  let ⟨Rep, Priv, Rd, Wr, segs, At, hc, _⟩ := h
  ⟨Rep, Priv, Rd, Wr, segs, At, hc⟩

/-- **The realization for the guarded heap**: at each boundary the representation holds, so the guarded heap is the
heap there. -/
theorem StepsRealizedOk.guard
    (h : StepsRealizedOk rt S T tbs off job cell L O steps l0 Same Inv J Ready Free σ lines H m) :
    StepsRealized rt S T tbs off job cell L O steps l0 Same Inv J Ready Free σ lines
      (guardHeap H (HeapOk (H m.dmem) σ T lines)) m := by
  obtain ⟨Rep, Priv, Rd, Wr, segs, At, hc, hok⟩ := h
  refine ⟨Rep, Priv, Rd, Wr, segs, At, { hc with final := ?_, start := ?_, stable := ?_ }⟩
  · intro M s hr
    obtain ⟨d, σ', lines', h1, h2, h3, h4⟩ := hc.final M s hr
    exact ⟨d, σ', lines', h1, h2, h3, fun b hb ↦ h4 b (guardHeap_eq (hok M s hr) ▸ hb)⟩
  · exact fun c m0 s h1 h2 h3 h4 ↦ hc.start c m0 s h1 h2 h3 fun b hb ↦ h4 b (mem_guardHeap hb)
  · intro c m0 i st s s' M' hat ho hr hk hp hσ
    have e := guardHeap_eq (hok _ _ (hc.rep c m0 i st s hat))
    refine hc.stable c m0 i st s s' M' hat ho hr hk hp fun σ1 h1 h2 ↦ ?_
    obtain ⟨σ2, h3, h4, h5⟩ := hσ σ1 h1 (by rw [e]; exact h2)
    rw [e] at h5
    exact ⟨σ2, h3, fun b hb ↦ h4 b (mem_guardHeap hb), h5⟩

end

end

end ProverAsm.Runtime
