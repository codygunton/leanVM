module

public import ProverX64V3Clmul.Execute.SegWalk.Kit.Shared
public import ProverX64V3Clmul.Execute.WalkMem.Contract

/-!
# The worker's shared data from `walk::<Mem>`'s kit (x86-64)

The segment worker's kit (`workerKit reads E`) asks its shared data stably on its shared reads
`reads` (`SharedAt`): the plan's layout (`PlanOk`) and the g-power table's (`GOk`).
`segments::run` holds the plan as `walk::<Mem>`'s kit says (`MemWalkKit.Shared`, its laws). The
plan's half follows from it for any `reads` among which are the kit's (`planOk_of_mem`,
`planOk_stable`): `hintFields` gives `hintAt40` (`hintAt40_of_fields`, through `PlanAt` and
`ListAt`: `planAt_mono`, `listAt_mono`), the ranges the loop reads are the kit's laws' (`shared_hdr`,
`shared_prog`, `shared_at`, `shared_ops`, `shared_lists`, `shared_hints`, `shared_sids`), what the
hints point to theirs (`shared_refs`) and an `AllocArm`'s fields `hintFields`'. The g-power table's
half is stable as soon as it holds (`gOk_stable`): its regions are among `reads`.

`sharedAt_of_mem`: `SharedAt` from the two. `entriesAt_of_mem`: a stream's entries as the kit has
them (`MemWalkKit.Entries`) are `EntriesAt` of the predicate `memEntries` (`entries_frame`,
`entries_vec`, `entryVecAt_mono`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Kit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Plan RHint HintList)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem (PlanHdr PlanAt ListAt MemWalkKit hintFields)
open ProverX64V3Clmul.Execute.SegWalk.Loop

public section

/-- **A hint's fields give its fields in its 40 bytes** (`AllocArm`'s sizes' slice dropped). -/
theorem hintAt40_of_fields {d : DataMem} {a : BitVec 64} {h : RHint} (H : hintFields d a h) :
    hintAt40 d a h := by
  cases h with
  | allocArm ptr sel sizes =>
    obtain ⟨h1, h2, _p, -, h4, -⟩ := H
    exact ⟨h1, h2, h4⟩
  | _ => exact H

/-- **A hint list with weaker hints' fields.** -/
theorem listAt_mono {H1 H2 : DataMem → BitVec 64 → RHint → Prop}
    (hm : ∀ d a h, H1 d a h → H2 d a h) {d : DataMem} {a sp hp : BitVec 64} {ns first : Nat}
    {l : HintList} (L : ListAt H1 d a sp ns hp first l) : ListAt H2 d a sp ns hp first l :=
  ⟨L.ptr, L.len, L.firstW, L.fits,
    fun i hi ↦ ⟨(L.hint i hi).1, hm _ _ _ (L.hint i hi).2.1, (L.hint i hi).2.2⟩, L.mark, L.markLt⟩

/-- **A plan with weaker hints' fields.** -/
theorem planAt_mono {H1 H2 : DataMem → BitVec 64 → RHint → Prop}
    {OpAt : DataMem → BitVec 64 → ProverAsm.Model.Execute.Op → Prop}
    (hm : ∀ d a h, H1 d a h → H2 d a h) {d : DataMem} {a : BitVec 64} {ph : PlanHdr} {plan : Plan}
    (P : PlanAt H1 OpAt d a ph plan) : PlanAt H2 OpAt d a ph plan where
  atPtr := P.atPtr
  atLen := P.atLen
  listsPtr := P.listsPtr
  listsLen := P.listsLen
  streamsPtr := P.streamsPtr
  streamsLen := P.streamsLen
  program := P.program
  opsPtr := P.opsPtr
  opsLen := P.opsLen
  atEntry pc hpc := by
    obtain ⟨hw, he⟩ := P.atEntry pc hpc
    refine ⟨hw, ?_⟩
    revert he
    cases plan.lists pc with
    | none => exact id
    | some l => exact fun ⟨h1, h2, L⟩ ↦ ⟨h1, h2, listAt_mono hm L⟩
  ops := P.ops
  nonempty := P.nonempty
  fits := P.fits

variable {reads : BitVec 64 → Prop}

/-- **The plan's half of the worker's shared data**, from `walk::<Mem>`'s kit's `Shared` and its
laws, for shared reads `reads` among which are the kit's. -/
theorem planOk_of_mem (K : MemWalkKit) (hr : ∀ p, K.reads p → reads p) {d : DataMem}
    {pl : BitVec 64} {plan : Plan} {prog} {ph : PlanHdr} (h : K.Shared d pl plan prog ph) :
    PlanOk reads d pl ph plan := by
  have hP := K.shared_plan _ _ _ _ _ h
  refine ⟨planAt_mono (fun _ _ _ H ↦ hintAt40_of_fields H) hP, ?_, fun pc hpc l hl i hi ↦
    ⟨fun p hp ↦ hr p (K.shared_refs _ _ _ _ _ h pc l hl i hi p hp), fun ptr sel sizes he ↦ ?_⟩⟩
  · rintro c rfl rfl rfl hlp q
      (rfl | rfl | ⟨pc, hpc, rfl | rfl⟩ | ⟨i, hi, rfl⟩ | ⟨pc, hpc, l, hl, i, hi, rfl | rfl⟩)
    · exact ⟨(K.shared_hdr _ _ _ _ _ h).1, fun j hj ↦ hr _ ((K.shared_hdr _ _ _ _ _ h).2 j hj)⟩
    · exact ⟨(K.shared_prog _ _ _ _ _ h).1, fun j hj ↦ hr _ ((K.shared_prog _ _ _ _ _ h).2 j hj)⟩
    · exact ⟨(K.shared_at _ _ _ _ _ h pc hpc).1,
        fun j hj ↦ hr _ ((K.shared_at _ _ _ _ _ h pc hpc).2 j hj)⟩
    · exact ⟨(K.shared_ops _ _ _ _ _ h pc hpc).1,
        fun j hj ↦ hr _ ((K.shared_ops _ _ _ _ _ h pc hpc).2 j hj)⟩
    · exact ⟨(K.shared_lists _ _ _ _ _ h i hi).1,
        fun j hj ↦ hr _ ((K.shared_lists _ _ _ _ _ h i hi).2 j hj)⟩
    · rw [hlp]
      exact ⟨(K.shared_hints _ _ _ _ _ h pc l hl i hi).1,
        fun j hj ↦ hr _ ((K.shared_hints _ _ _ _ _ h pc l hl i hi).2 j hj)⟩
    · rw [hlp]
      have e : (lpOf c.ph pc).2 + BitVec.ofNat 64 (4 * i) =
          c.ph.streams + BitVec.ofNat 64 (4 * (c.ph.lfirst (c.ph.atv pc - 1) + i)) := by
        show c.ph.streams + BitVec.ofNat 64 (4 * c.ph.lfirst (c.ph.atv pc - 1)) +
          BitVec.ofNat 64 (4 * i) = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
      rw [e]
      exact ⟨(K.shared_sids _ _ _ _ _ h pc l hl i hi).1,
        fun j hj ↦ hr _ ((K.shared_sids _ _ _ _ _ h pc l hl i hi).2 j hj)⟩
  · have hat := (hP.atEntry pc hpc).2
    rw [hl] at hat
    obtain ⟨-, -, L⟩ := hat
    have hf := (L.hint i hi).2.1
    rw [he] at hf
    exact hf

/-- **The plan's half, stably** (`MemWalkKit.shared_frame`: memory agreeing on `reads` agrees on
the kit's). -/
theorem planOk_stable (K : MemWalkKit) (hr : ∀ p, K.reads p → reads p) {d : DataMem}
    {pl : BitVec 64} {plan : Plan} {prog} {ph : PlanHdr} (h : K.Shared d pl plan prog ph) :
    Stable reads (fun d ↦ PlanOk reads d pl ph plan) d := fun _ hag ↦
  planOk_of_mem K hr (K.shared_frame _ _ _ _ _ _ h fun p hp ↦ hag p (hr p hp))

/-- **The g-power table's half is stable**: its regions are among `reads`. -/
theorem gOk_stable {d : DataMem} {ga : BitVec 64} {g : GPow} {gh : GPowHdr}
    (h : GOk reads d ga g gh) : Stable reads (fun d ↦ GOk reads d ga g gh) d := fun _ hag ↦
  ⟨h.1.of_agree fun p hp ↦ hag p (hp.elim (fun hp ↦ h.2.2.2.2 _ List.mem_cons_self p hp)
      fun ⟨r, hr, hp⟩ ↦ h.2.2.2.2 r (List.mem_cons_of_mem _ hr) p hp),
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **The worker's shared data** (`SharedAt`) from `walk::<Mem>`'s kit's `Shared` (the plan, for
`reads` among which are the kit's) and the g-power table's `GOk`, the word of the program's length apart
from the table. -/
theorem sharedAt_of_mem (K : MemWalkKit) (hr : ∀ p, K.reads p → reads p) {d : DataMem}
    {pl ga : BitVec 64} {plan : Plan} {prog} {ph : PlanHdr} {g : GPow} {gh : GPowHdr}
    (h : K.Shared d pl plan prog ph) (hg : GOk reads d ga g gh)
    (hap : Apart (ph.program + 16#64) 8 ga gpowBytes) :
    SharedAt reads d pl ga plan g :=
  ⟨⟨ph, planOk_stable K hr h, by have := K.shared_size _ _ _ _ _ h; omega, hap⟩, ⟨gh, gOk_stable hg⟩⟩

/-- **An entry's `Vec<F192>`** for more shared reads. -/
theorem entryVecAt_mono {r1 r2 : BitVec 64 → Prop} (hr : ∀ p, r1 p → r2 p) {d : DataMem}
    {a : BitVec 64} {vs : List LeanVM.Parameters.E} (h : EntryVecAt r1 d a vs) :
    EntryVecAt r2 d a vs := by
  obtain ⟨hh, h1, h2, h3, h4, h5⟩ := h
  exact ⟨hh, h1, h2, fun q hq ↦ hr _ (h3 q hq), h4,
    fun v hv ↦ ⟨(h5 v hv).1, fun q hq ↦ hr _ ((h5 v hv).2 q hq)⟩⟩

/-- **`walk::<Mem>`'s kit's streams' entries**: a stream with these entries has them
(`MemWalkKit.Entries`). -/
@[expose] def memEntries (K : MemWalkKit) (d : DataMem) (e : BitVec 64 × Nat)
    (en : Option (Array (List LeanVM.Parameters.E))) : Prop :=
  ∃ st : ProverAsm.Model.Execute.Stream, st.entries = en ∧ K.Entries d e st

/-- **A stream's entries as the worker's kit has them** (`EntriesAt` of `memEntries`), from
`walk::<Mem>`'s kit's, for shared reads `reads` among which are the kit's. -/
theorem entriesAt_of_mem (K : MemWalkKit) (hr : ∀ p, K.reads p → reads p) {d : DataMem}
    {e : BitVec 64 × Nat} {st : ProverAsm.Model.Execute.Stream} (h : K.Entries d e st) :
    EntriesAt reads (memEntries K) d e st := fun _ hag ↦
  have h' := K.entries_frame _ _ _ _ h fun p hp ↦ hag p (hr p hp)
  ⟨⟨st, rfl, h'⟩, fun es hes j hj ↦ entryVecAt_mono hr (K.entries_vec _ _ _ es h' hes j hj)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Kit
