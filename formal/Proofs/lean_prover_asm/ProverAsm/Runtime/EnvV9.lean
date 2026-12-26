module

public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Runtime.LocalJob

/-!
# The envelope of a dispatch whose claims call a sink

`EnvV2`: the ghost state, what the workers did since `drain`'s entry (`Since`), the memory off the job's bytes
against the model's. It survives any change of view (`EnvV2.view`) and gives the memory part of `CodeSteps.final`
(`EnvV2.final`), the number word holding its entry bytes again.
-/

namespace ProverAsm.Runtime.EnvV2

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

open Classical in
/-- The memory `A` on the bytes `P`, `B` off them. -/
noncomputable def merge (P : BitVec 64 → Prop) (A B : DataMem) : DataMem :=
  B.filter (fun q _ ↦ !decide (P q)) ∪ A.filter (fun q _ ↦ decide (P q))

theorem merge_get {P : BitVec 64 → Prop} {A B : DataMem} {q : BitVec 64} (h : P q) :
    (merge P A B).get? q = A.get? q := by
  unfold merge
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_filter', h,
    decide_true, Bool.not_true]
  cases A[q]? <;> cases B[q]? <;> rfl

theorem merge_get_not {P : BitVec 64 → Prop} {A B : DataMem} {q : BitVec 64} (h : ¬ P q) :
    (merge P A B).get? q = B.get? q := by
  unfold merge
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_filter', h,
    decide_false, Bool.not_false]
  cases A[q]? <;> cases B[q]? <;> rfl

section
variable [Host]

/-- The ghost state at `drain`'s entry. -/
def γ0 (D : Disp) : Ghost := ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩

/-- The workers' `SCRATCH` cells. -/
def Cells (D : Disp) (q : BitVec 64) : Prop := ∃ w < D.T, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q

/-- The bytes that the end does not state, `K` the new blocks: `Local`, the cells, the memory blocks come from but for
`K`. -/
def Loose (D : Disp) (K : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop :=
  D.Local q ∨ Cells D q ∨ (RtMem D.σ D.T D.lines D.mem q ∧ ¬ InWords K q)

/-- **The envelope**, `K` the new blocks in no worker's hands. -/
structure EnvAt (D : Disp) (H : DataMem → List (BitVec 64 × Nat)) (Js : BitVec 64 → Prop) {Loc : Type}
    (K : List (BitVec 64 × Nat)) (M : DataMem) (γ : Ghost) (s : DataMem × (Claim → Loc)) : Prop where
  ghost : GhostOk D.rt D.T γ M
  loc : ∀ q, D.Local q → (M.get? q).isSome
  since : Since D.T (γ0 D) γ K D.mem M
  gone : ∀ q, ¬ γ.gone q
  inHeap : ∀ b ∈ K, b ∈ H M
  heap : ∀ b ∈ H M, b ∈ γ.rt.live ∧ (∀ w < D.T, b ∉ γ.tok w) ∧
    (b ∈ H D.mem ∨ b ∉ D.σ.live ∨ ∃ w < D.T, b ∈ lineTok (D.lines w))
  job : ∀ q, JobByte Js H M q → ¬ D.Local q
  agree : ∀ q, ¬ JobByte Js H M q → ¬ Loose D K q → M.get? q = s.1.get? q
  model : ∀ q, HeapAt H s.1 q → JobByte Js H M q ∨ Loose D K q
  num : ∀ q, D.Id q → s.1.get? q = D.mem.get? q ∧ ¬ HeapAt H s.1 q

variable {D : Disp} {H : DataMem → List (BitVec 64 × Nat)} {Js : BitVec 64 → Prop} {Loc : Type}
  {K : List (BitVec 64 × Nat)} {M : DataMem} {γ : Ghost} {s : DataMem × (Claim → Loc)}

/-- **`init`.** `hJ`: the job's bytes off `Local`, so off the number word too. -/
theorem init (E : LocalJob.EntryOk D) (hheap : JobHeap D.σ D.T D.tbs D.off D.lines H D.mem)
    (hJ : ∀ q, JobByte Js H D.mem q → ¬ D.Local q) (l0 : Claim → Loc) :
    EnvAt D H Js [] D.mem (γ0 D) (D.mem, l0) where
  ghost := by
    refine ⟨E.rt, fun w hw b hb ↦ ?_, fun w hw w' hw' hne b hb hb' ↦ ?_, fun _ h ↦ h.elim⟩
    · obtain ⟨rfl, h⟩ := mem_lineTok.1 hb
      exact (E.tls w hw).2.1 h
    · obtain ⟨rfl, h⟩ := mem_lineTok.1 hb
      obtain ⟨e, -⟩ := mem_lineTok.1 hb'
      have h0 : InRange (lineBlock (D.lines w)).1 (lineBlock (D.lines w)).2 (lineBlock (D.lines w)).1 := by
        simp [InRange, lineBlock, lineBytes]; omega
      have h1 : InRange (lineBlock (D.lines w')).1 (lineBlock (D.lines w')).2 (lineBlock (D.lines w)).1 := by
        rw [← e]; exact h0
      exact (E.tls w hw).2.2.1 w' hw' hne (lineBlock (D.lines w)).1 (Or.inr h0) (Or.inr h1)
  loc := fun q hq ↦ (E.loc q hq).2
  since := Since.refl _ _ _
  gone := fun _ h ↦ h
  inHeap := fun _ h ↦ (nomatch h)
  heap := fun b hb ↦ by
    have hl := (hheap b hb).1
    refine ⟨hl, fun w hw hb' ↦ ?_, .inl hb⟩
    obtain ⟨e, h⟩ := mem_lineTok.1 hb'
    have h0 : InRange b.1 b.2 b.1 := by
      have := (E.rt.2.1.2.2 b hl).2.2.2.2.1
      simp [InRange]; omega
    have h1 : InRange (lineBlock (D.lines w)).1 (lineBlock (D.lines w)).2 b.1 := by rw [← e]; exact h0
    exact ((hheap b hb).2 b.1 h0).2.2 w hw (Or.inr h1)
  job := hJ
  agree := fun _ _ _ ↦ rfl
  model := fun _ h ↦ .inl (.inr h)
  num := fun q hq ↦ ⟨rfl, fun hh ↦ hJ q (.inr hh) (.inr (.inl hq))⟩

/-- **`pool`**: another view. -/
theorem EnvAt.view (E : LocalJob.EntryOk D) (hr : HeapReads Js H) (h : EnvAt D H Js K M γ s) {M' : DataMem}
    (hv : D.View M M') : EnvAt D H Js K M' γ s := by
  have hH : H M = H M' := hr M M' fun p hp ↦ ((hv p).1 (h.job p hp)).symm
  have hsome := view_isSome hv h.loc
  have hjb : ∀ q, JobByte Js H M' q ↔ JobByte Js H M q := fun q ↦ by unfold JobByte; rw [hH]
  refine ⟨?_, fun q hq ↦ (hv q).2 hq, h.since.view hsome, h.gone, hH ▸ h.inHeap, hH ▸ h.heap,
    fun q hq ↦ h.job q ((hjb q).1 hq), fun q hq hg ↦ ?_, fun q hq ↦ (h.model q hq).imp_left (hjb q).2, h.num⟩
  · exact LocalJob.ghostOk_congr h.ghost (fun q hq ↦ (hv q).1 fun hl ↦ E.loc_src hl (h.since.own q hq))
      (fun q hq ↦ (hsome q).trans hq)
      fun l hl i hi ↦ (hv _).1 fun hl' ↦ (E.loc _ hl').1.2.1 l hl i hi (by simp [InRange])
  · rw [(hv q).1 fun hl ↦ hg (.inl hl)]
    exact h.agree q (fun hj ↦ hq ((hjb q).2 hj)) hg

/-- **The memory at the end of the machine's run**, the claims' stacks unstated, from the sink's `final`, the number word holding
its entry bytes. -/
theorem EnvAt.final {j : SinkJob} (hc : j.Composes Js H) (hr : HeapReads Js H) (h : EnvAt D H Js K M γ s)
    (hsk : ∃ d, j.Same d s.1 ∧ ∀ q, JobByte Js H M q → M.get? q = d.get? q)
    (hnum : ∀ q, D.Id q → M.get? q = D.mem.get? q) :
    ∃ d, j.Same d s.1 ∧ SameOutside d M (fun q ↦ D.Stacks q ∨ D.Ctr q ∨ Cells D q ∨
      (RtMem D.σ D.T D.lines D.mem q ∧ ¬ InWords K q)) := by
  obtain ⟨d, hsame, hd⟩ := hsk
  let G := Loose D K
  let P := fun q ↦ JobByte Js H M q ∨ HeapAt H s.1 q
  have hH : H M = H d := hr M d fun p hp ↦ hd p hp
  refine ⟨merge P d (merge G s.1 M), ?_, fun q hq ↦ ?_⟩
  · refine hc.sameWrite (fun q ↦ ¬ P q) d s.1 _ s.1 hsame (fun q hq ↦ merge_get (Classical.not_not.mp hq))
      (fun _ _ ↦ rfl) (fun q hq ↦ ?_) fun q hq ↦ ?_
    · rw [merge_get_not hq]
      by_cases hg : G q
      · exact merge_get hg
      · rw [merge_get_not hg]
        exact h.agree q (fun hj ↦ hq (.inl hj)) hg
    · refine ⟨fun hj ↦ hq (.inl (.inl hj)), fun ⟨b, hb, hin⟩ ↦ hq (.inl (.inr ⟨b, ?_, hin⟩)), fun hj ↦ hq (.inr hj)⟩
      rw [hH]
      exact hb
  · by_cases hn : D.Id q
    · -- the number word: the model's bytes are the entry's
      have hg : G q := .inl (.inr (.inl hn))
      by_cases hp : P q
      · rw [merge_get hp]
        rcases hp with hj | hm
        · exact absurd (.inr (.inl hn)) (h.job q hj)
        · exact absurd hm (h.num q hn).2
      · rw [merge_get_not hp, merge_get hg, (h.num q hn).1]
        exact hnum q hn
    · have hG : ¬ G q := by
        rintro ((h1 | h1 | h1) | h1 | h1)
        · exact hq (.inl h1)
        · exact hn h1
        · exact hq (.inr (.inl h1))
        · exact hq (.inr (.inr (.inl h1)))
        · exact hq (.inr (.inr (.inr h1)))
      by_cases hp : P q
      · rw [merge_get hp]
        rcases hp with hj | hm
        · exact hd q hj
        · exact hd q ((h.model q hm).resolve_right hG)
      · rw [merge_get_not hp, merge_get_not hG]

end

end

end ProverAsm.Runtime.EnvV2
