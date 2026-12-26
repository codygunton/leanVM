module

public import ProverAsm.Contract.Commit.SinkMachine
public import ProverAsm.Runtime.EnvV9

/-!
# The envelope of a dispatch whose claims call a sink that hands out one block

`HEnv` is what the trampoline's proof keeps of the runtime and of memory (`OwnM.E` of the kit) between the segments of its
claims, with the block that a worker has in hand (`Hand`). The block in hand counts as one of the job's heap (`handHeap`),
as in `SinkCodeStepsAt`.

- `HEnv.init`, `HEnv.view`: at `drain`'s entry; in another view of the memory;
- `HEnv.link`: **one segment of the sink's code** (`RtLinkAt`, and what the model's steps of the segment write);
- `HEnv.toEnvAt`: with no block in hand it is `EnvV2.EnvAt`, which gives the memory part of the dispatch's post.
-/

namespace ProverX64V3Clmul.Runtime.HandEnv

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.SinkRealized ProverAsm.Runtime.EnvV2

@[expose] public section

section
variable {H : DataMem → List (BitVec 64 × Nat)} {θ : Hand} {M : DataMem} {b : BitVec 64 × Nat}

theorem mem_handHeap : b ∈ handHeap H θ M ↔ b ∈ H M ∨ ∃ v, θ.hold = some (v, b) := by
  unfold handHeap
  rcases θ.hold with _ | ⟨v, b'⟩
  · simp
  · simp [eq_comm]

theorem handHeap_none (h : θ.hold = none) : handHeap H θ M = H M := by unfold handHeap; rw [h]; simp

/-- The blocks of the job's heap, the one in hand too, that were not live at `drain`'s entry. -/
def newK (D : Disp) (H : DataMem → List (BitVec 64 × Nat)) (θ : Hand) (M : DataMem) : List (BitVec 64 × Nat) :=
  (handHeap H θ M).filter fun b ↦ decide (b ∉ D.σ.live)

theorem mem_newK {D : Disp} : b ∈ newK D H θ M ↔ b ∈ handHeap H θ M ∧ b ∉ D.σ.live := by simp [newK]

end

section
variable [Host]

/-- **The facts at `drain`'s entry**: `R` are the bytes that the trampoline reads, `Place` where the model's new blocks lie. -/
structure HEntry (D : Disp) (Js : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (R Place : BitVec 64 → Prop) :
    Prop where
  ent : LocalJob.EntryOk D
  heap : JobHeap D.σ D.T D.tbs D.off D.lines H D.mem
  reads : HeapReads Js H
  job : ∀ q, JobByte Js H D.mem q → ¬ D.Local q
  jrt : ∀ q, Js q → OffRt D.σ D.T D.tbs D.off D.lines q ∧ (D.mem.get? q).isSome
  rrt : ∀ q, R q → OffRt D.σ D.T D.tbs D.off D.lines q ∧ (D.mem.get? q).isSome
  rjob : ∀ q, R q → ¬ JobByte Js H D.mem q
  rloc : ∀ q, R q → ¬ D.Local q
  place : ∀ q, Place q → RtMem D.σ D.T D.lines D.mem q ∨ ∃ q', HeapAt H D.mem q'

/-- **The envelope** at the memory `M`, the hands `θ` and the model's state `s`. -/
structure HEnv (D : Disp) (Js : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (R : BitVec 64 → Prop)
    {Loc : Type} (θ : Hand) (M : DataMem) (s : DataMem × (Claim → Loc)) : Prop where
  rt : RtAt D.rt θ.rt M
  loc : ∀ q, D.Local q → (M.get? q).isSome
  since : Since D.T (γ0 D) (θ.ghost D.lines) (newK D H θ M) D.mem M
  hold : ∀ v b, θ.hold = some (v, b) → v < D.T ∧ b ∈ θ.rt.live ∧ b ∉ D.σ.live
  heap : ∀ b ∈ handHeap H θ M, b ∈ θ.rt.live ∧ (b ∈ H D.mem ∨ b ∉ D.σ.live)
  lines : ∀ v < D.T, ∀ b ∈ lineTok (D.lines v), b ∈ θ.rt.live
  cells : ∀ v < D.T, ∀ q, InRange (scratchCell (D.tbs v) D.off) scratchCellBytes q → M.get? q = D.mem.get? q
  regs : ∀ q, R q → M.get? q = D.mem.get? q
  agree : ∀ q, ¬ JobByte Js (handHeap H θ) M q → ¬ Loose D (newK D H θ M) q → M.get? q = s.1.get? q
  model : ∀ q, HeapAt H s.1 q → JobByte Js (handHeap H θ) M q ∨ Loose D (newK D H θ M) q
  num : ∀ q, D.Id q → s.1.get? q = D.mem.get? q ∧ ¬ HeapAt H s.1 q
  grow : ∀ q, HeapAt H D.mem q → HeapAt H s.1 q

variable {D : Disp} {Js R Place : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {Loc : Type}
  {θ : Hand} {M : DataMem} {s : DataMem × (Claim → Loc)} (En : HEntry D Js H R Place)

/-! ## The entry -/

include En

theorem HEntry.lines_live {v : Nat} (hv : v < D.T) {b : BitVec 64 × Nat} (hb : b ∈ lineTok (D.lines v)) : b ∈ D.σ.live := by
  obtain ⟨rfl, h⟩ := mem_lineTok.1 hb
  exact (En.ent.tls v hv).2.1 h

theorem HEntry.lines_ne {v v' : Nat} (hv : v < D.T) (hv' : v' < D.T) (hne : v ≠ v') {b : BitVec 64 × Nat}
    (hb : b ∈ lineTok (D.lines v)) : b ∉ lineTok (D.lines v') := by
  intro hb'
  obtain ⟨rfl, h⟩ := mem_lineTok.1 hb
  obtain ⟨e, -⟩ := mem_lineTok.1 hb'
  have h0 : InRange (lineBlock (D.lines v)).1 (lineBlock (D.lines v)).2 (lineBlock (D.lines v)).1 := by
    simp [InRange, lineBlock, lineBytes]; omega
  have h1 : InRange (lineBlock (D.lines v')).1 (lineBlock (D.lines v')).2 (lineBlock (D.lines v)).1 := by
    rw [← e]; exact h0
  exact (En.ent.tls v hv).2.2.1 v' hv' hne (lineBlock (D.lines v)).1 (Or.inr h0) (Or.inr h1)

omit En in
/-- A byte off the runtime and mapped at the entry is none that a block can come from. -/
theorem off_src {q : BitVec 64} (h : OffRt D.σ D.T D.tbs D.off D.lines q) (hm : (D.mem.get? q).isSome) :
    ¬ LocalJob.S0 D q := by
  obtain ⟨h1, -, h3⟩ := h
  rw [LocalJob.S0, src_iff]
  rintro (h4 | h4 | ⟨w, hw, h4⟩)
  · exact h1 h4
  · rw [← Option.not_isSome, hm] at h4; cases h4
  · exact h3 w hw (.inr h4)

omit [Host] En in
theorem mapped_of_src {q : BitVec 64} (h : ¬ LocalJob.S0 D q) : (D.mem.get? q).isSome := by
  cases e : (D.mem.get? q).isSome with
  | true => rfl
  | false => exact absurd (.inr (.inl (by rw [← Option.not_isSome, e]; rfl))) h

/-- **`init`.** -/
theorem HEnv.init (l0 : Claim → Loc) : HEnv D Js H R ⟨D.σ, none⟩ D.mem (D.mem, l0) where
  rt := En.ent.rt
  loc := fun q hq ↦ (En.ent.loc q hq).2
  since := by
    have e : newK D H ⟨D.σ, none⟩ D.mem = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 fun b hb ↦ ?_
      obtain ⟨h1, h2⟩ := mem_newK.1 hb
      rw [handHeap_none rfl] at h1
      exact h2 (En.heap b h1).1
    rw [e]
    have e2 : Hand.ghost D.lines ⟨D.σ, none⟩ = γ0 D := by simp only [Hand.ghost, Hand.ext, List.append_nil]; rfl
    rw [e2]
    exact Since.refl _ _ _
  hold := fun _ _ h ↦ by cases h
  heap := fun b hb ↦ by
    rw [handHeap_none rfl] at hb
    exact ⟨(En.heap b hb).1, .inl hb⟩
  lines := fun _ hv _ hb ↦ En.lines_live hv hb
  cells := fun _ _ _ _ ↦ rfl
  regs := fun _ _ ↦ rfl
  agree := fun _ _ _ ↦ rfl
  model := fun q h ↦ .inl (.inr (by rw [handHeap_none rfl]; exact h))
  num := fun q hq ↦ ⟨rfl, fun hh ↦ En.job q (.inr hh) (.inr (.inl hq))⟩
  grow := fun _ h ↦ h

/-! ## The bytes -/

namespace HEnv
variable (h : HEnv D Js H R θ M s)
include h

omit En in
theorem own_src {q : BitVec 64} (hq : θ.rt.own q) : LocalJob.S0 D q := h.since.own q hq

omit En in
/-- A byte that no block can come from is mapped and not the runtime's. -/
theorem plain {q : BitVec 64} (hq : ¬ LocalJob.S0 D q) : (M.get? q).isSome ∧ ¬ θ.rt.own q :=
  ⟨h.since.kept q hq (mapped_of_src hq), fun ho ↦ hq (h.own_src ho)⟩

omit En in
theorem back {q : BitVec 64} (hq : θ.rt.own q ∨ (M.get? q).isNone) : LocalJob.S0 D q :=
  hq.elim h.own_src fun hn ↦ Classical.byContradiction fun hc ↦ by
    have := (h.plain hc).1
    rw [← Option.not_isSome, this] at hn
    cases hn

omit En in
theorem live_entry {b : BitVec 64 × Nat} (hb : b ∈ D.σ.live) : b ∈ θ.rt.live :=
  (h.since.live b hb).elim id fun ⟨v, hv, h1⟩ ↦ h.lines v hv b h1

omit En in
theorem heap_src {b : BitVec 64 × Nat} (hb : b ∈ handHeap H θ M) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    HeapAt H D.mem q ∨ LocalJob.S0 D q :=
  (h.heap b hb).2.imp (fun h1 ↦ ⟨b, h1, hq⟩) fun h1 ↦ h.since.born b (h.heap b hb).1 h1 q hq

/-- No byte of the job is in `Local`. -/
theorem job_local {q : BitVec 64} (hq : JobByte Js (handHeap H θ) M q) : ¬ D.Local q := by
  rcases hq with hq | ⟨b, hb, hq⟩
  · exact En.job q (.inl hq)
  · exact (h.heap_src hb hq).elim (fun h1 ↦ En.job q (.inr h1)) fun h1 hl ↦ En.ent.loc_src hl h1

/-- A byte the trampoline reads is none of the job's. -/
theorem regs_job {q : BitVec 64} (hr : R q) : ¬ JobByte Js (handHeap H θ) M q := by
  rintro (hq | ⟨b, hb, hq⟩)
  · exact En.rjob q hr (.inl hq)
  · exact (h.heap_src hb hq).elim (fun h1 ↦ En.rjob q hr (.inr h1)) (off_src (En.rrt q hr).1 (En.rrt q hr).2)

theorem ghostOk : GhostOk D.rt D.T (θ.ghost D.lines) M := by
  refine ⟨h.rt, fun v hv b hb ↦ ?_, fun v hv v' hv' hne b hb hb' ↦ ?_, fun _ hq ↦ hq.elim⟩
  · exact (List.mem_append.mp hb).elim (h.lines v hv b) fun hb ↦ (h.hold _ _ (Hand.mem_ext.mp hb)).2.1
  · rcases List.mem_append.mp hb with hb | hb <;> rcases List.mem_append.mp hb' with hb' | hb'
    · exact En.lines_ne hv hv' hne hb hb'
    · exact (h.hold _ _ (Hand.mem_ext.mp hb')).2.2 (En.lines_live hv hb)
    · exact (h.hold _ _ (Hand.mem_ext.mp hb)).2.2 (En.lines_live hv' hb')
    · have := (Hand.mem_ext.mp hb).symm.trans (Hand.mem_ext.mp hb')
      exact hne (congrArg Prod.fst (Option.some.inj this))

/-- **What the kit asks of the representation** (`TrampM.ok`). -/
theorem ok : RtAt D.rt θ.rt M ∧ (∀ v < D.T, ∀ b ∈ lineTok (D.lines v), b ∈ θ.rt.live) ∧
    (∀ v < D.T, ∀ v' < D.T, v ≠ v' → ∀ b ∈ lineTok (D.lines v), b ∉ lineTok (D.lines v')) ∧
    (∀ q, D.Local q → (M.get? q).isSome ∧ ¬ θ.rt.own q) ∧
    (∀ v < D.T, ScratchAt M (scratchCell (D.tbs v) D.off) (D.lines v)) ∧
    ∀ v b, θ.hold = some (v, b) → b ∈ θ.rt.live ∧ ∀ v' < D.T, b ∉ lineTok (D.lines v') := by
  refine ⟨h.rt, h.lines, fun v hv v' hv' hne b hb ↦ En.lines_ne hv hv' hne hb,
    fun q hq ↦ h.plain (En.ent.loc_src hq), fun v hv ↦ ?_,
    fun v b hh ↦ ⟨(h.hold v b hh).2.1, fun v' hv' hb ↦ (h.hold v b hh).2.2 (En.lines_live hv' hb)⟩⟩
  exact LocalJob.scratchAt_congr (En.ent.tls v hv).1 (h.cells v hv)
    (LocalJob.mapped_line (γ := γ0 D) (w := v) rfl fun b hb ↦ (h.rt.2.1.2.2 b (h.lines v hv b hb)).1)

/-- **Another view.** -/
theorem view {M' : DataMem} (hv : D.View M M') : HEnv D Js H R θ M' s := by
  have hH : H M = H M' := En.reads M M' fun p hp ↦ ((hv p).1 (h.job_local En (hp.imp_right
    fun ⟨b, hb, hq⟩ ↦ ⟨b, mem_handHeap.2 (.inl hb), hq⟩))).symm
  have hhe : handHeap H θ M' = handHeap H θ M := by unfold handHeap; rw [hH]
  have hK : newK D H θ M' = newK D H θ M := by unfold newK; rw [hhe]
  have hsome := view_isSome hv h.loc
  have hjb : ∀ q, JobByte Js (handHeap H θ) M' q ↔ JobByte Js (handHeap H θ) M q := fun q ↦ by unfold JobByte; rw [hhe]
  refine ⟨?_, fun q hq ↦ (hv q).2 hq, hK ▸ h.since.view hsome, h.hold, hhe ▸ h.heap, h.lines,
    fun v hvT q hq ↦ ((hv q).1 (En.ent.cell_loc hvT hq)).trans (h.cells v hvT q hq),
    fun q hq ↦ ((hv q).1 (En.rloc q hq)).trans (h.regs q hq), fun q hq hg ↦ ?_, fun q hq ↦ ?_, h.num, h.grow⟩
  · exact (LocalJob.ghostOk_congr (h.ghostOk En) (fun q hq ↦ (hv q).1 fun hl ↦ En.ent.loc_src hl (h.own_src hq))
      (fun q hq ↦ (hsome q).trans hq)
      fun l hl i hi ↦ (hv _).1 fun hl' ↦ (En.ent.loc _ hl').1.2.1 l hl i hi (by simp [InRange])).1
  · rw [hK] at hg
    rw [(hv q).1 fun hl ↦ hg (.inl hl)]
    exact h.agree q (fun hj ↦ hq ((hjb q).2 hj)) hg
  · rw [hK]; exact (h.model q hq).imp_left (hjb q).2

/-- **One segment of the sink's code** by worker `w`, in a call from `m1`, whose stack is in `Local`: `hm1` to `hm3` are what the
model's steps of the segment do (`placed_run`). -/
theorem link {θ' : Hand} {M' : DataMem} {s' : DataMem × (Claim → Loc)} {w Ss : Nat} {m1 : MachineData} (hw : w < D.T)
    (hl : RtLinkAt D.rt Ss Js H m1 w θ θ' M M') (hsc : ∀ q, scratchRet m1 Ss q → D.Local q)
    (hm1 : SameOutside s.1 s'.1 (fun q ↦ Js q ∨ HeapAt H s'.1 q)) (hm2 : ∀ q, HeapAt H s.1 q → HeapAt H s'.1 q)
    (hm3 : ∀ q, HeapAt H s'.1 q → HeapAt H s.1 q ∨ (Place q ∧ ∀ q', ¬ HeapAt H s.1 q')) : HEnv D Js H R θ' M' s' := by
  have hg := h.ghostOk En
  have hold' : ∀ v b, θ'.hold = some (v, b) → v < D.T ∧ b ∈ θ'.rt.live ∧ b ∉ D.σ.live := by
    intro v b hh
    have hlv : b ∈ θ'.rt.live := hl.live b (mem_handHeap.2 (.inr ⟨v, hh⟩))
    by_cases e : v = w
    · subst e
      rcases hl.taken b (Hand.mem_ext.2 hh) with h1 | h1
      · exact ⟨hw, hlv, (h.hold _ _ (Hand.mem_ext.1 h1)).2.2⟩
      · exact ⟨hw, hlv, fun hs ↦ h1 (h.live_entry hs)⟩
    · have h1 := Hand.mem_ext.1 (hl.others v e ▸ Hand.mem_ext.2 hh)
      exact ⟨(h.hold _ _ h1).1, hlv, (h.hold _ _ h1).2.2⟩
  have hkk : ∀ b ∈ newK D H θ M, b ∈ newK D H θ' M' := fun b hb ↦
    mem_newK.2 ⟨hl.mono b (mem_newK.1 hb).1, (mem_newK.1 hb).2⟩
  have since' : Since D.T (γ0 D) (θ'.ghost D.lines) (newK D H θ' M') D.mem M' := by
    refine h.since.step hw hg.2.1 (hl.ghostStep D.lines) hkk (fun b hb hor ↦ ?_) fun p hp hn ↦
      hl.hole p (fun hj ↦ by
        have := (h.plain (off_src (En.jrt p hj).1 (En.jrt p hj).2)).1
        rw [← Option.not_isSome, this] at hn
        cases hn) hp hn
    by_cases hs : b ∈ D.σ.live
    · have h1 := hor.resolve_left fun hn ↦ hn (h.live_entry hs)
      rcases List.mem_append.mp h1 with h1 | h1
      · exact .inr (List.mem_append_left _ h1)
      · exact absurd hs (h.hold _ _ (Hand.mem_ext.1 h1)).2.2
    · refine .inl (mem_newK.2 ⟨?_, hs⟩)
      rcases hor with h1 | h1
      · exact (hl.born b hb h1).1
      · rcases List.mem_append.mp h1 with h1 | h1
        · exact absurd (En.lines_live hw h1) hs
        · exact hl.mono b (mem_handHeap.2 (.inr ⟨_, Hand.mem_ext.1 h1⟩))
  have heap' : ∀ b ∈ handHeap H θ' M', b ∈ θ'.rt.live ∧ (b ∈ H D.mem ∨ b ∉ D.σ.live) := fun b hb ↦
    ⟨hl.live b hb, (hl.old b hb).elim (fun h0 ↦ (h.heap b h0).2) fun hn ↦ .inr fun hs ↦ hn (h.live_entry hs)⟩
  have hsrc' : ∀ b ∈ handHeap H θ' M', ∀ q, InRange b.1 b.2 q → HeapAt H D.mem q ∨ LocalJob.S0 D q := fun b hb q hq ↦
    (heap' b hb).2.imp (fun h1 ↦ ⟨b, h1, hq⟩) fun h1 ↦ since'.born b (heap' b hb).1 h1 q hq
  have jmono : ∀ q, JobByte Js (handHeap H θ) M q → JobByte Js (handHeap H θ') M' q := fun q hq ↦
    hq.imp_right fun ⟨b, hb, hq⟩ ↦ ⟨b, hl.mono b hb, hq⟩
  -- a byte that no block can come from, off `Local` and the job's bytes, is as it was
  have same : ∀ q, ¬ JobByte Js (handHeap H θ') M' q → ¬ D.Local q → ¬ LocalJob.S0 D q → M'.get? q = M.get? q := by
    intro q h1 h2 h3
    refine hl.same q ?_
    rintro (h4 | h4 | h4 | h4)
    · exact h1 (.inl h4)
    · exact h2 (hsc q h4)
    · exact h1 (.inr h4)
    · exact h3 (h.back h4)
  have model' : ∀ q, HeapAt H s'.1 q → JobByte Js (handHeap H θ') M' q ∨ Loose D (newK D H θ' M') q := by
    have mem : ∀ q, RtMem D.σ D.T D.lines D.mem q →
        JobByte Js (handHeap H θ') M' q ∨ Loose D (newK D H θ' M') q := fun q hq ↦ by
      by_cases hk : InWords (newK D H θ' M') q
      · obtain ⟨b, hb, hq'⟩ := hk
        exact .inl (.inr ⟨b, (mem_newK.1 hb).1, hq'⟩)
      · exact .inr (.inr (.inr ⟨hq, hk⟩))
    intro q hq
    rcases hm3 q hq with h1 | ⟨h1, h2⟩
    · rcases h.model q h1 with h1 | h1 | h1 | h1
      · exact .inl (jmono q h1)
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inl h1))
      · exact mem q h1.1
    · exact mem q ((En.place q h1).resolve_right fun ⟨q', h'⟩ ↦ h2 q' (h.grow q' h'))
  refine ⟨hl.rtAt, fun q hq ↦ ?_, since', hold', heap', fun v hv b hb ↦ hl.keeps b (h.lines v hv b hb),
    fun v hv q hq ↦ ?_, fun q hq ↦ ?_, fun q hq hg ↦ ?_, model', fun q hq ↦ ?_, fun q hq ↦ hm2 q (h.grow q hq)⟩
  · have hp := h.plain (En.ent.loc_src hq)
    exact hl.kept q hp.2 hp.1
  · refine (same q ?_ (En.ent.cell_loc hv hq) (En.ent.cell_src hv hq)).trans (h.cells v hv q hq)
    rintro (h1 | ⟨b, hb, h1⟩)
    · exact (En.jrt q h1).1.2.2 v hv (.inl hq)
    · rcases hsrc' b hb q h1 with ⟨b', hb', h2⟩ | h2
      · exact ((En.heap b' hb').2 q h2).2.2 v hv (.inl hq)
      · exact En.ent.cell_src hv hq h2
  · refine (same q ?_ (En.rloc q hq) (off_src (En.rrt q hq).1 (En.rrt q hq).2)).trans (h.regs q hq)
    rintro (h1 | ⟨b, hb, h1⟩)
    · exact En.rjob q hq (.inl h1)
    · exact (hsrc' b hb q h1).elim (fun h2 ↦ En.rjob q hq (.inr h2)) (off_src (En.rrt q hq).1 (En.rrt q hq).2)
  · have hrm : ¬ RtMem D.σ D.T D.lines D.mem q := fun hr ↦ by
      by_cases hk : InWords (newK D H θ' M') q
      · obtain ⟨b, hb, hq'⟩ := hk
        exact hq (.inr ⟨b, (mem_newK.1 hb).1, hq'⟩)
      · exact hg (.inr (.inr ⟨hr, hk⟩))
    have hs : ¬ LocalJob.S0 D q := fun h1 ↦ hrm (src_iff.1 h1)
    rw [same q hq (fun h1 ↦ hg (.inl h1)) hs, h.agree q (fun h1 ↦ hq (jmono q h1)) ?_]
    · refine (hm1 q ?_).symm
      rintro (h1 | h1)
      · exact hq (.inl h1)
      · exact (model' q h1).elim hq hg
    · rintro (h1 | h1 | h1)
      · exact hg (.inl h1)
      · exact hg (.inr (.inl h1))
      · exact hrm h1.1
  · have hloc : D.Local q := .inr (.inl hq)
    have hn : ¬ HeapAt H s'.1 q := fun h1 ↦ by
      rcases hm3 q h1 with h1 | ⟨h1, h2⟩
      · exact (h.num q hq).2 h1
      · rcases En.place q h1 with h3 | ⟨q', h3⟩
        · exact En.ent.loc_src hloc (src_iff.2 h3)
        · exact h2 q' (h.grow q' h3)
    refine ⟨(hm1 q ?_).trans (h.num q hq).1, hn⟩
    rintro (h1 | h1)
    · exact En.job q (.inl h1) hloc
    · exact hn h1

/-- **With no block in hand** it is `EnvV2.EnvAt`. -/
theorem toEnvAt (hn : θ.hold = none) : EnvAt D H Js (newK D H θ M) M (θ.ghost D.lines) s := by
  have hjb : ∀ q, JobByte Js H M q ↔ JobByte Js (handHeap H θ) M q := fun q ↦ by unfold JobByte; rw [handHeap_none hn]
  refine ⟨h.ghostOk En, h.loc, h.since, fun _ hq ↦ hq, fun b hb ↦ handHeap_none (H := H) (M := M) hn ▸ (mem_newK.1 hb).1,
    fun b hb ↦ ?_, fun q hq ↦ h.job_local En ((hjb q).1 hq), fun q hq ↦ h.agree q fun h1 ↦ hq ((hjb q).2 h1),
    fun q hq ↦ (h.model q hq).imp_left (hjb q).2, h.num⟩
  obtain ⟨h1, h2⟩ := h.heap b (mem_handHeap.2 (.inl hb))
  refine ⟨h1, fun v hv h3 ↦ ?_, h2.imp_right .inl⟩
  simp only [Hand.ghost, Hand.ext_none hn, List.append_nil] at h3
  rcases h2 with h2 | h2
  · obtain ⟨e, hp⟩ := mem_lineTok.1 h3
    have h0 : InRange b.1 b.2 b.1 := by
      have := (En.ent.rt.2.1.2.2 b (En.heap b h2).1).2.2.2.2.1
      simp [InRange]; omega
    exact ((En.heap b h2).2 b.1 h0).2.2 v hv (Or.inr (by rw [← e]; exact h0))
  · exact h2 (En.lines_live hv h3)

end HEnv

end

end

end ProverX64V3Clmul.Runtime.HandEnv
