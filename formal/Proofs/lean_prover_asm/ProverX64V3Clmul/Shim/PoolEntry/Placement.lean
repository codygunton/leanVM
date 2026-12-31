module

public import ProverX64V3Clmul.Shim.PoolEntry.PlacementStatement
public import ProverAsm.Contract.Prove.ReadyState
import ProverAsm.Heavy

/-!
# Where a pool is, after its setup and after a dispatch

`p05_freshPlacement` and `p05_preservePlacement` prove `P05FreshPlacement` and `P05PreservePlacement`, with no further
premise.
-/

namespace ProverX64V3Clmul.Shim.PoolEntry

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64 Wave0.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks)

set_option Elab.async false

public section

theorem setup_sub_execute : setupImage.Sub executeImage where
  tables _ h := List.mem_append_left _ (List.mem_append_right _ h)
  parts _ h := List.mem_append_left _ (List.mem_append_right _ h)
  reads _ h := List.mem_append_left _ (List.mem_append_right _ h)
  aligns _ h := List.mem_append_left _ (List.mem_append_right _ h)
  slots _ h := List.mem_append_left _ (List.mem_append_right _ h)
  jumps _ h := List.mem_append_left _ (List.mem_append_right _ h)
  got _ h := List.mem_append_left _ (List.mem_append_right _ h)
  weak _ h := List.mem_append_left _ (List.mem_append_right _ h)
  tls _ h := List.mem_append_left _ (List.mem_append_right _ h)
  statics _ h := List.mem_append_left _ (List.mem_append_right _ h)
  onces _ h := List.mem_append_left _ (List.mem_append_right _ h)
  locals _ h := List.mem_append_left _ (List.mem_append_right _ h)
  groups _ h := List.mem_append_left _ (List.mem_append_right _ h)

theorem entry_sub : ∀ e : Entry, setupImage.Sub e.image
  | .prove => setup_sub_prove
  | .execute => setup_sub_execute

theorem entry_has : ∀ e : Entry, HasStatics e.image
  | .prove => proveImage_statics
  | .execute => executeImage_statics

section
variable [Kraken.Labels] {σ : RtState} {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {d : DataMem} {q : BitVec 64}

/-- A byte of a scratch's region is its cell's, or its line's, a live block. -/
theorem region_cases (h : PoolReady σ T p wp cell sc d) (hq : InRegions (sc.regions T) q) :
    ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q ∨
      lineBlock (sc.lines i) ∈ σ.live ∧ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q := by
  obtain ⟨r, hr, hin⟩ := hq
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  have hi := List.mem_range.mp hi
  refine ⟨i, hi, ?_⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact .inl hin
  · obtain rfl := List.mem_singleton.mp hr
    exact .inr ⟨(h.1.2.2.2.1 i hi).2.1 (Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hin), hin⟩

/-- A worker's word is in no scratch. -/
theorem word_off (h : PoolReady σ T p wp cell sc d) {i : Nat} (hi : i < T) (hw : ThreadWord sc.tbs i q) :
    ¬ InRegions (sc.regions T) q := fun hr ↦ by
  obtain ⟨j, hj, hx | ⟨hl, hx⟩⟩ := region_cases h hr
  · exact ((h.1.2.2.2.1 i hi).2.2.2.2.2.1 q hw).2.2 j hj hx
  · exact (h.1.2.2.2.1 i hi).2.2.2.2.2.2 q (.inr hw) _ hl hx

/-- A live block that no line meets is in no scratch. -/
theorem block_off (h : PoolReady σ T p wp cell sc d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (hq : InRange b.1 b.2 q)
    (hl : ∀ i < T, ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) :
    ¬ InRegions (sc.regions T) q := fun hr ↦ by
  obtain ⟨j, hj, hx | ⟨-, hx⟩⟩ := region_cases h hr
  · exact (h.1.2.2.2.1 j hj).2.2.2.2.2.2 q (.inl hx) b hb hq
  · exact hl j hj hx

/-- **What a dispatch reads and the threads use is in no scratch**, from the places and the statics (`hst`). -/
theorem use_off (h : PoolReady σ T p wp cell sc d) (hp : PoolPlaces σ T p wp cell sc d)
    (hst : ∀ l ∈ [(topologyLabel, 24), (poolLabel, 16), (globalPanicCountLabel, 8)] ++ startStatics,
      InRange (addrOf l.1) l.2 q → ¬ InRegions (sc.regions T) q)
    (hq : DispatchReads p wp T cell d q ∨ WorkerMem σ wp T sc.tbs d q) : ¬ InRegions (sc.regions T) q := by
  have hT : 0 < T := by obtain ⟨_, _, -, -, -, -, h1⟩ := h.1.1; exact h1
  have thr : 2 ≤ T → ∀ i, 0 < i → i < T → InRange (σ.thr i) threadBytes q →
      ¬ InRegions (sc.regions T) q := fun h2 i h0 hi hx ↦
    block_off h ((h.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).1 hx fun j hj hl ↦ (hp.lines j hj q hl).2 i h0 hi hx
  rcases hq with (hq | hq | hq | hq | hq) | ⟨i, hi, ⟨h2, h0, ho, hq⟩ | hq⟩ | ⟨h2, hq⟩
  · have hl : ∀ i < T, ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q :=
      fun i hi hx ↦ (hp.lines i hi q hx).1 hq
    obtain ⟨h2, hq | hq | ⟨i, hi, ho, hq⟩⟩ := hq
    · exact block_off h (h.1.2.2.2.2.2.2.1 h2).1 hq hl
    · exact block_off h (h.1.2.2.2.2.2.2.1 h2).2.1 hq hl
    · exact block_off h ((h.1.2.2.2.2.2.2.1 h2).2.2.1 i hi ho).1 (BarFix.sub hq
        (show threadParker + 4 ≤ threadBytes by decide) (show threadBytes ≤ 2 ^ 32 by decide)) hl
  · exact hst (topologyLabel, 24) (by simp) (Nat.lt_of_lt_of_le hq (by decide))
  · exact hst (poolLabel, 16) (by simp) (Nat.lt_of_lt_of_le hq (by decide))
  · rw [h.1.2.2.2.2.1] at hq
    exact word_off h hT (.inl hq)
  · exact hst (globalPanicCountLabel, 8) (by simp) hq
  · rw [((h.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).2.2.1 ho] at hq
    exact thr h2 i h0 hi hq
  · exact word_off h hi (.inl hq)
  · rcases hq with ⟨i, h0, hi, hq | ⟨l, hl, hq⟩⟩ | ⟨l, hl, hq⟩
    · exact thr h2 i h0 hi hq
    · exact word_off h hi (.inr ⟨h0, l, hl, hq⟩)
    · exact hst l (List.mem_append_right _ hl) hq

end

/-- **The placement after `POOL`'s setup.** -/
theorem p05_freshPlacement [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) :
    P05FreshPlacement rt S tb off := by
  intro e σ σ' line T p wp m m' hl h su hg hline
  have hI := entry_sub e
  have hs := entry_has e
  have R := su.ready
  have hT : 0 < T := by obtain ⟨_, _, -, -, -, -, h1⟩ := R.1.1; exact h1
  -- a static of the image: in no live block, and in no scratch
  have img : ∀ {l : Label × Nat}, l ∈ e.image.statics → ∀ {q}, InRange (addrOf l.1) l.2 q →
      ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q := fun {l} hl' q hq ↦
    ((su.image _ (Obj.region (tb := tb) (o := .static l) hl')).2 q hq).2
  have cell0 : Obj.cell (scratchDtpoffLabel, scratchCellBytes) ∈ setupObjs := by decide +kernel
  have work0 : Obj.cell (workerIdDtpoffLabel, 8) ∈ setupObjs := by decide +kernel
  have stat : ∀ {l : Label × Nat}, l ∈ e.image.statics → ∀ {q}, InRange (addrOf l.1) l.2 q →
      ¬ InRegions ((setUpScratches σ' off line).regions T) q := fun {l} hl' q hq hr ↦ by
    have hin : (Obj.static l).In e.image := hl'
    have hi := h.image _ (Obj.region (tb := tb) hin)
    rcases su.src q (.inr (.inl hr)) with (hx | hx) | hx | ⟨hx, -⟩
    · rw [scratchCell_obj h.loader.scratch] at hx
      exact obj_disjoint hl hin (setupObj_in hI cell0) nofun hq hx
    · exact obj_disjoint hl hin (setupObj_in hI work0) nofun hq hx
    · have h0 : 0 < line.2 := Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hx
      exact (hi.2 q hq).2 _ ((h.scratch 0 Nat.one_pos).2.1 h0) hx
    · exact not_taken (BarFix.mapped hi.1 hq) (hi.2 q hq).1 hx
  have rs : ∀ l ∈ [(topologyLabel, 24), (poolLabel, 16), (globalPanicCountLabel, 8)] ++ startStatics,
      l ∈ e.image.statics := fun l hl' ↦
    (List.mem_append.1 hl').elim (fun hl' ↦ hs.statics l ((by decide +kernel :
      ∀ l ∈ [(topologyLabel, 24), (poolLabel, 16), (globalPanicCountLabel, 8)], l ∈ readyStatics) l hl')) (hs.starts l)
  refine ⟨fun q hq ↦ use_off R su.places (fun l hl' hx ↦ stat (rs l hl') hx) hq, fun _ ↦ su.places.start,
    fun i hi q hq hx ↦ ?_, fun q hq ↦ ⟨fun hu ↦ ?_, fun hr ↦ ?_⟩⟩
  · have hT' : (gPowTablesLabel, 56) ∈ readyStatics := by decide +kernel
    rcases hq with hq | hq
    · exact stat (hs.statics _ hT') hx ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hq⟩
    · exact su.still_off h hl hI hs hg hline (.inr (.inr (.inl ⟨i, hi, hq⟩))) (.inr (.inl ⟨_, hT', hx⟩))
  · have hS : Still tb m'.dmem q := .inl hq
    have still := fun hx ↦ su.still_off h hl hI hs hg hline (q := q) hx hS
    obtain ⟨b, hb, hin⟩ := hq
    have hlv := su.kept.live b (hg b hb)
    have st : ∀ l ∈ [(topologyLabel, 24), (poolLabel, 16), (globalPanicCountLabel, 8)] ++ startStatics,
        InRange (addrOf l.1) l.2 q → False := fun l hl' hx ↦
      img (rs l hl') hx b hlv hin
    rcases hu with (hx | hx | hx | hx | hx) | ⟨i, hi, ⟨h2, h0, ho, hx⟩ | hx⟩ | ⟨h2, hx⟩
    · exact still (.inl hx)
    · exact st (topologyLabel, 24) (by simp) (Nat.lt_of_lt_of_le hx (by decide))
    · exact st (poolLabel, 16) (by simp) (Nat.lt_of_lt_of_le hx (by decide))
    · refine still (.inr (.inr (.inl ⟨0, hT, .inl ?_⟩)))
      rw [su.main]
      exact hx
    · exact st (globalPanicCountLabel, 8) (by simp) hx
    · rw [((R.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).2.2.1 ho] at hx
      exact still (.inr (.inr (.inr ⟨h2, .inl ⟨i, h0, hi, .inl hx⟩⟩)))
    · exact still (.inr (.inr (.inl ⟨i, hi, .inl hx⟩)))
    · rcases hx with ⟨i, h0, hi, hx | ⟨l, hl', hx⟩⟩ | ⟨l, hl', hx⟩
      · exact still (.inr (.inr (.inr ⟨h2, .inl ⟨i, h0, hi, .inl hx⟩⟩)))
      · exact still (.inr (.inr (.inl ⟨i, hi, .inr ⟨h0, l, hl', hx⟩⟩)))
      · exact st l (List.mem_append_right _ hl') hx
  · exact su.still_off h hl hI hs hg hline (.inr (.inl hr)) (.inl hq)

/-- **A dispatch keeps the placement.** -/
theorem p05_preservePlacement [Host] (rt : Runtime) (cell : BitVec 64) : P05PreservePlacement rt cell := by
  intro σ σ' T p wp sc freed lines m m' h hD hu hb
  obtain ⟨-, -, hR, hpm, hln, -, -, hth⟩ := hD
  have use : ∀ {q}, DispatchReads p wp T cell m'.dmem q ∨ WorkerMem σ' wp T sc.tbs m'.dmem q →
      DispatchReads p wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q := fun {q} hq ↦ by
    rcases hq with (hq | hq) | ⟨i, hi, ⟨h2, h0, ho, hq⟩ | hq⟩ | ⟨h2, hq⟩
    · rcases hpm q hq with hx | ⟨i, h0, hi, hx⟩
      · exact .inl (.inl hx)
      · exact .inr (.inr ⟨hq.1, .inl ⟨i, h0, hi, .inl hx⟩⟩)
    · exact .inl (.inr hq)
    · rw [((hR.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).2.2.1 ho, hth.2] at hq
      exact .inr (.inr ⟨h2, .inl ⟨i, h0, hi, .inl hq⟩⟩)
    · exact .inr (.inl ⟨i, hi, .inr hq⟩)
    · refine .inr (.inr ⟨h2, ?_⟩)
      unfold StartMem at hq ⊢
      rwa [hth.2] at hq
  have reg : ∀ {q}, (DispatchReads p wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q ∨
        InRegions (gPowBlocks m.dmem) q) →
      ¬ InRegions (sc.regions T) q → ¬ InRegions (({ sc with lines := lines } : Scratches).regions T) q :=
        fun {q} hq hn ⟨r, hr, hx⟩ ↦ by
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hn ⟨_, List.mem_flatMap.2 ⟨i, hi, List.mem_cons_self⟩, hx⟩
    · obtain rfl := List.mem_singleton.1 hr
      obtain ⟨h1, h2, h3⟩ := hu q hq
      rcases hln i (List.mem_range.1 hi) q hx with (hy | hy | ⟨j, hj, hy⟩) | hy
      · exact h2 hy
      · exact ProverAsm.Runtime.not_none_of_some h1 hy
      · exact hn ⟨_, List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_cons_of_mem _ List.mem_cons_self⟩, hy⟩
      · exact h3 hy
  refine ⟨fun q hq ↦ ?_, fun h2 ↦ ?_, h.tables, fun q hq ↦ ?_⟩
  · have hq := use hq
    exact reg (hq.imp_right .inl) (h.scratch q hq)
  · have := h.starts h2
    unfold StartApart StartMem at this ⊢
    rwa [hth.2]
  · rw [hb] at hq
    obtain ⟨h1, h2⟩ := h.buffers q hq
    exact ⟨fun hx ↦ h1 (use hx), reg (.inr (.inr hq)) h2⟩

end

#guard_axioms p05_freshPlacement
#guard_axioms p05_preservePlacement

end ProverX64V3Clmul.Shim.PoolEntry
