module

public import ProverX64V3Clmul.Runtime.StepsKit.Points
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Runtime.HeapGhost

/-!
# The envelope of a trampoline that calls the sink once a block

The envelope `Own.E` of a trampoline's own code (`StepsKit.Own`) for a job whose claims call the sink of job `j`
(its bytes `Js`, its heap `H`), in the dispatch that `drain` entered from `m` with the runtime at `σ` and the
workers' scratches holding `lines`: `Env`. It holds of the memory `M` and the model's state `s` when, for some
runtime state `σ'` and scratches `lines'` (`EnvAt`):

- the runtime went from `σ` and `lines` to `σ'` and `lines'` (`RtStep`), with the job's heap in place (`JobHeap`),
  each of its blocks one of `drain`'s entry's, not live there, or an old scratch line (`HeapOk`), and the memory the
  runtime could hand out among the sink's `Fresh` (`RtFresh`);
- `M` agrees with the model's memory `s.1` off the job's bytes (`JobByte`) and off `drain`'s frame `DrainG` (its
  scratch stack, which holds the claims' stacks, the pool's counter, `Free`, and the memory the runtime may change
  but for the blocks handed out and still live); each byte of a block of the model's heap is a job's byte of `M`
  or in `DrainG`;
- the job's bytes are off `drain`'s scratch stack and the counter;
- `drain`'s entry's mapped memory is mapped;
- each block live and not live at `drain`'s entry, or an old scratch line there, is in the job's heap or a scratch
  line (`NewLiveIn`);
- the model's heap holds the bytes of the heap at `drain`'s entry.

`Env.final`: `CodeSteps.final` from `Env` and the sink's `final` (the model's memory up to `Same` on the job's
bytes), by `SinkJob.Composes.sameWrite` on a memory merged from the two (`memMerge`). `Env.frame`: `Env` survives
a write of `drain`'s scratch stack and the counter (the pool's writes, a claim's frame on its stack), both off the
runtime's state at `drain`'s entry and data memory there. `Env.init`: `Env` at `drain`'s entry from `drain`'s
precondition.
-/

namespace ProverX64V3Clmul.Runtime.StepsKit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64

@[expose] public section

/-! ## Two memories merged -/

open Classical in
/-- The memory `A` on the bytes `P`, `B` off them. -/
noncomputable def memMerge (P : BitVec 64 → Prop) (A B : DataMem) : DataMem :=
  B.filter (fun q _ ↦ !decide (P q)) ∪ A.filter (fun q _ ↦ decide (P q))

theorem memMerge_get {P : BitVec 64 → Prop} {A B : DataMem} {q : BitVec 64} (h : P q) :
    (memMerge P A B).get? q = A.get? q := by
  unfold memMerge
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_filter', h,
    decide_true, Bool.not_true]
  cases A[q]? <;> cases B[q]? <;> rfl

theorem memMerge_get_not {P : BitVec 64 → Prop} {A B : DataMem} {q : BitVec 64} (h : ¬ P q) :
    (memMerge P A B).get? q = B.get? q := by
  unfold memMerge
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_filter', h,
    decide_false, Bool.not_false]
  cases A[q]? <;> cases B[q]? <;> rfl

/-! ## The envelope -/

section
variable [Kraken.Labels] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (σ : RtState)
  (lines : Nat → BitVec 64 × Nat) (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData)
  (Js Free : BitVec 64 → Prop) (j : SinkJob)

/-- The pool's counter, `drain` entered from `m`. -/
def Ctr (q : BitVec 64) : Prop := InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q

/-- **`drain`'s frame** (`CodeSteps.final`'s), the runtime at `σ'` with the scratches holding `lines'` at the
end: the scratch stack, the counter, `Free`, and the memory the runtime may change but for the blocks handed out
and still live. -/
def DrainG (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (q : BitVec 64) : Prop :=
  scratch m (S + drainFrame) q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Free q ∨
    (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q)

/-- **The envelope at `σ'` and `lines'`** (see the module doc). -/
structure EnvAt {Loc : Type} (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (M : DataMem)
    (s : DataMem × (Claim → Loc)) : Prop where
  rtStep : RtStep rt T tbs off σ lines σ' lines' m { m with dmem := M }
  heap : JobHeap σ' T tbs off lines' H M
  fresh : RtFresh j σ' M
  agree : ∀ q, ¬ JobByte Js H M q → ¬ DrainG S T σ lines m Free σ' lines' q → M.get? q = s.1.get? q
  model : ∀ q, HeapAt H s.1 q → JobByte Js H M q ∨ DrainG S T σ lines m Free σ' lines' q
  pool : ∀ q, JobByte Js H M q → ¬ (scratch m (S + drainFrame) q ∨ Ctr m q)
  kept : Kept m.dmem M
  ok : HeapOk (H m.dmem) σ T lines (H M)
  newIn : NewLiveIn σ σ' T lines lines' (H M)
  grow : ∀ q, HeapAt H m.dmem q → HeapAt H s.1 q

/-- **The envelope** (`Own.E`): `EnvAt` at some runtime state and scratches. -/
def Env {Loc : Type} (M : DataMem) (s : DataMem × (Claim → Loc)) : Prop :=
  ∃ σ' lines', EnvAt rt S T tbs off σ lines H m Js Free j σ' lines' M s

end

section
variable [Kraken.Labels] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {H : DataMem → List (BitVec 64 × Nat)} {m : MachineData}
  {Js Free : BitVec 64 → Prop} {j : SinkJob} {Loc : Type}

/-- **A byte off the runtime's state at `drain`'s entry, data memory there, is not the runtime's** at `σ'`
(`RtStep`: the runtime takes only what it owned, unmapped memory and old scratch lines). -/
theorem EnvAt.not_own {σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {M : DataMem} {s : DataMem × (Claim → Loc)}
    (he : EnvAt rt S T tbs off σ lines H m Js Free j σ' lines' M s) {q : BitVec 64}
    (hq : OffRt σ T tbs off lines q) (hm : (m.dmem.get? q).isSome) : ¬ σ'.own q := fun ho ↦ by
  rcases he.rtStep.2.2.2.2.1 q ho with h | h | ⟨i, hi, hin⟩
  · exact hq.1 h
  · rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm
  · exact hq.2.2 i hi (.inr hin)

/-- **`CodeSteps.final` from the envelope** and the sink's `final` on `M` (the model's memory up to `Same` on the
job's bytes): the memory that is the sink's `d` on the job's bytes and the model's heap, the model's in `drain`'s
frame, and `M` elsewhere, is the model's memory up to `Same` (`SinkJob.Composes.sameWrite`) and `M` off the
frame. -/
theorem Env.final (hc : j.Composes Js H) (hr : HeapReads Js H) {M : DataMem} {s : DataMem × (Claim → Loc)}
    (hsk : ∃ d, j.Same d s.1 ∧ ∀ q, JobByte Js H M q → M.get? q = d.get? q)
    (he : Env rt S T tbs off σ lines H m Js Free j M s) :
    ∃ d σ' lines', j.Same d s.1 ∧
      SameOutside d M (fun q ↦ scratch m (S + drainFrame) q ∨
        InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Free q ∨
        (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q)) ∧
      RtStep rt T tbs off σ lines σ' lines' m { m with dmem := M } ∧ JobHeap σ' T tbs off lines' H M := by
  obtain ⟨d, hsame, hd⟩ := hsk
  obtain ⟨σ', lines', he⟩ := he
  let G := DrainG S T σ lines m Free σ' lines'
  let P := fun q ↦ JobByte Js H M q ∨ HeapAt H s.1 q
  have hH : H M = H d := hr M d fun p hp ↦ hd p hp
  refine ⟨memMerge P d (memMerge G s.1 M), σ', lines', ?_, fun q hq ↦ ?_, he.rtStep, he.heap⟩
  · refine hc.sameWrite (fun q ↦ ¬ P q) d s.1 _ s.1 hsame (fun q hq ↦ memMerge_get (Classical.not_not.mp hq))
      (fun _ _ ↦ rfl) (fun q hq ↦ ?_) fun q hq ↦ ?_
    · rw [memMerge_get_not hq]
      by_cases hg : G q
      · exact memMerge_get hg
      · rw [memMerge_get_not hg]
        exact he.agree q (fun h ↦ hq (.inl h)) hg
    · refine ⟨fun h ↦ hq (.inl (.inl h)), fun ⟨b, hb, hin⟩ ↦ hq (.inl (.inr ⟨b, ?_, hin⟩)), fun h ↦ hq (.inr h)⟩
      rw [hH]
      exact hb
  · by_cases hp : P q
    · rw [memMerge_get hp]
      rcases hp with hj | hm
      · exact hd q hj
      · exact hd q ((he.model q hm).resolve_right hq)
    · rw [memMerge_get_not hp, memMerge_get_not hq]

/-- **The envelope survives a write of `drain`'s scratch stack and the counter** that keeps mapped memory mapped,
both off the runtime's state at `drain`'s entry and data memory there (`hoff`). -/
theorem Env.frame (hr : HeapReads Js H)
    (hoff : ∀ q, scratch m (S + drainFrame) q ∨ Ctr m q → OffRt σ T tbs off lines q ∧ (m.dmem.get? q).isSome)
    {M M' : DataMem} {s : DataMem × (Claim → Loc)} (he : Env rt S T tbs off σ lines H m Js Free j M s)
    (hk : Kept M M') (hs : SameOutside M M' (fun q ↦ scratch m (S + drainFrame) q ∨ Ctr m q)) :
    Env rt S T tbs off σ lines H m Js Free j M' s := by
  obtain ⟨σ', lines', he⟩ := he
  have hH : H M = H M' := hr M M' fun p hp ↦ (hs p (he.pool p hp)).symm
  have hjb : ∀ q, JobByte Js H M' q ↔ JobByte Js H M q := fun q ↦ by unfold JobByte; rw [hH]
  have hmod : ∀ q, HeapAt H M' q ↔ HeapAt H M q := fun q ↦ by unfold HeapAt; rw [hH]
  have hown : ∀ q, scratch m (S + drainFrame) q ∨ Ctr m q → ¬ σ'.own q := fun q hq ↦
    he.not_own (hoff q hq).1 (hoff q hq).2
  have hin1 : ∀ x : BitVec 64, InRange x 1 x := fun x ↦ by simp [InRange]
  obtain ⟨hrt, htls, h3, h4, h5, h6⟩ := he.rtStep
  refine ⟨σ', lines', ⟨⟨⟨rt.inv_frame σ' _ _ hrt.1 fun p hp ↦ hs p fun h ↦ hown p h hp,
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2 hs
        fun l hl i hi h ↦ (hoff _ h).1.2.1 l hl i hi (hin1 _)⟩,
      fun i hi ↦ ⟨ScratchAt.of_sameOutside (htls i hi).1 hk hs fun k hk' _ h ↦ (hoff _ h).1.2.2 i hi
        (.inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hk')), (htls i hi).2.1, (htls i hi).2.2.1,
        (htls i hi).2.2.2.1, (htls i hi).2.2.2.2.1,
        fun p hp ↦ ⟨hk p ((htls i hi).2.2.2.2.2.1 p hp).1,
          ((htls i hi).2.2.2.2.2.1 p hp).2⟩, (htls i hi).2.2.2.2.2.2⟩, h3, h4, h5, h6⟩,
    ?_, fun q hq ↦ ?_, fun q hq hg ↦ ?_, fun q hq ↦ ?_,
    fun q hq ↦ he.pool q ((hjb q).mp hq), fun q hq ↦ hk q (he.kept q hq),
    hH ▸ he.ok, hH ▸ he.newIn, he.grow⟩⟩
  · intro b hb
    rw [← hH] at hb
    exact he.heap b hb
  · rcases hq with h | h | ⟨i, hi, -⟩
    · exact he.fresh q (.inl h)
    · refine he.fresh q (.inr (.inl ?_))
      cases e : M.get? q with
      | none => rfl
      | some v => exact absurd (hk q (by rw [e]; rfl)) (by rw [Option.isNone_iff_eq_none.mp h]; decide)
    · exact absurd hi (Nat.not_lt_zero i)
  · rw [hs q fun h ↦ hg (h.elim .inl fun h ↦ .inr (.inl h))]
    exact he.agree q (fun h ↦ hq ((hjb q).mpr h)) hg
  · exact (he.model q hq).imp_left (hjb q).mpr

/-- **The envelope at `drain`'s entry** from `drain`'s precondition: the runtime and the scratches in place, the
job's heap, the memory the runtime could hand out among `Fresh`, and the job's bytes off the scratch stack and the
counter. -/
theorem Env.init (hrt : RtAt rt σ m.dmem) (htls : TlsScratch σ T tbs off lines m.dmem)
    (hheap : JobHeap σ T tbs off lines H m.dmem) (hfr : ∀ q, RtMem σ T lines m.dmem q → j.Fresh q)
    (hpool : ∀ q, JobByte Js H m.dmem q → ¬ (scratch m (S + drainFrame) q ∨ Ctr m q)) (l0 : Claim → Loc) :
    Env rt S T tbs off σ lines H m Js Free j m.dmem (m.dmem, l0) :=
  ⟨σ, lines, ⟨⟨hrt, htls, fun i hi _ hp ↦ .inr (.inr ⟨i, hi, hp⟩), fun _ hb _ ↦ hb, fun _ hp ↦ .inl hp,
    fun _ hb hn ↦ absurd hb hn, rfl, rfl⟩, hheap,
    fun q hq ↦ hfr q (hq.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun ⟨i, hi, _⟩ ↦ absurd hi
      (Nat.not_lt_zero i)),
    fun _ _ _ ↦ rfl, fun _ hq ↦ .inl (.inr hq), hpool, fun _ h ↦ h, fun _ hb ↦ .inl hb,
    fun _ hb h ↦ h.elim (absurd hb) .inr, fun _ h ↦ h⟩⟩

/-- The job's heap's blocks from the envelope (`HeapOk`). -/
theorem Env.heapOk {M : DataMem} {s : DataMem × (Claim → Loc)} (he : Env rt S T tbs off σ lines H m Js Free j M s) :
    HeapOk (H m.dmem) σ T lines (H M) := by
  obtain ⟨_, _, h⟩ := he
  exact h.ok

/-- `poolJ` from the envelope. -/
theorem Env.pool {M : DataMem} {s : DataMem × (Claim → Loc)} (he : Env rt S T tbs off σ lines H m Js Free j M s)
    {q : BitVec 64} (hq : JobByte Js H M q) : ¬ (scratch m (S + drainFrame) q ∨ Ctr m q) :=
  by obtain ⟨_, _, h⟩ := he; exact h.pool q hq

end

end

end ProverX64V3Clmul.Runtime.StepsKit
