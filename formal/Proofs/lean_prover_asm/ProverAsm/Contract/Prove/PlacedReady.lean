module

public import ProverAsm.Contract.Prove.WarmStart
public import ProverAsm.Contract.Prove.ColdStart
public import ProverAsm.Contract.Prove.LeftHeld
import ProverAsm.Heavy

/-! # The pool's placement from what a legal call has

`placed_of_ready`: `PoolPlaced` for a pool that is ready between two dispatches. `ReadyState` has its parts: the pool's
places (`PoolPlaces`), all that the pool and its threads write or keep off what no dispatch writes (`Still`), and the
statics of the threads (`PoolStatics`). The rest are the image's addresses, and that no live block has a byte of the
image. So no earlier run has to say it. -/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)

public section

section
variable [Kraken.Labels] {σ : RtState} {T : Nat} {p wp tb cell q : BitVec 64} {sc : Scratches} {d : DataMem}

/-- A byte of the scratches is in a worker's cell or in its line, which is live then. -/
theorem regions_cases (h : PoolReady σ T p wp cell sc d) (hq : InRegions (sc.regions T) q) : ∃ i < T,
    InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q ∨
      (InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q ∧ lineBlock (sc.lines i) ∈ σ.live) := by
  obtain ⟨r, hr, hq⟩ := hq
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  have hi := List.mem_range.mp hi
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨i, hi, .inl hq⟩
  · obtain rfl := List.mem_singleton.mp hr
    refine ⟨i, hi, .inr ⟨hq, (h.1.2.2.2.1 i hi).2.1 (Nat.pos_of_ne_zero fun h0 ↦ ?_)⟩⟩
    have h1 : 0 < (lineBlock (sc.lines i)).2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
    simp [lineBlock, h0] at h1

/-- **A static that a dispatch or a thread's start uses is off the scratches.** `hb`: no live block has the byte. -/
theorem static_off (h : PoolReady σ T p wp cell sc d) (hpl : 2 ≤ T → PoolPlaces σ T p wp cell sc d)
    (hl : ImageLink proveImageAll tb) (htb : sc.tbs 0 = tb) (hscr : ScratchDtpoff sc.off)
    (hs : DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q ∨
      ∃ l ∈ startStatics, InRange (addrOf l.1) l.2 q) (hb : ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) :
    ¬ InRegions (sc.regions T) q := fun hq ↦ by
  obtain ⟨i, hi, hq | ⟨hq, hlive⟩⟩ := regions_cases h hq
  swap
  · exact hb _ hlive hq
  by_cases h0 : 0 < i
  · refine (hpl (by omega)).cells i h0 hi q hq ?_
    rcases hs with hs | hs | hs
    · exact .inl hs
    · exact .inr (.inl hs)
    · exact .inr (.inr (.inr (.inr hs)))
  obtain rfl : i = 0 := by omega
  rw [htb, scratchCell_obj hscr] at hq
  have hc : cell = tb + addrOf workerIdDtpoffLabel := by rw [← htb]; exact h.1.2.2.2.2.1
  have off : ∀ {o : Obj}, o ∈ setupObjs → o ≠ .cell (scratchDtpoffLabel, scratchCellBytes) →
      ¬ InRange (o.at tb).1 (o.at tb).2 q := fun ho hne hx ↦
    obj_disjoint hl (setupObj_in setup_sub_proveAll ho) (setupObj_in setup_sub_proveAll scratch_obj) hne hx hq
  rcases hs with (hs | hs | hs) | hs | ⟨l, hl', hs⟩
  · exact off topology_obj (by decide) (Nat.lt_of_lt_of_le hs (show topoBytes ≤ 24 by decide))
  · exact off pool_obj (by decide) (Nat.lt_of_lt_of_le hs (show poolStaticBytes ≤ 16 by decide))
  · exact off worker_obj (by decide) (by rw [hc] at hs; exact hs)
  · exact off (o := .static (globalPanicCountLabel, 8)) (by decide +kernel) (by decide) hs
  · exact off (start_obj l hl') nofun hs

/-- **A ready pool is placed**, at a legal call. `hpm`: what the pool and its threads write or keep is off `Still`. -/
theorem placed_of_ready (h : PoolReady σ T p wp cell sc d) (hpl : 2 ≤ T → PoolPlaces σ T p wp cell sc d)
    (hS : PoolStatics σ d) (hG : GPowTablesAt σ d)
    (hpm : ∀ q, PoolMem p wp T d q ∨ InRegions (sc.regions T) q ∨ (∃ i < T, ThreadWord sc.tbs i q) ∨
      2 ≤ T ∧ LateOwn σ T sc.tbs q → ¬ Still tb d q)
    (hl : ImageLink proveImageAll tb) (htb : sc.tbs 0 = tb) (hscr : ScratchDtpoff sc.off)
    (himg : ∀ r ∈ imageList tb, ∀ q, InRange r.1 r.2 q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) :
    PoolPlaced σ T p wp cell sc d := by
  have hc : cell = tb + addrOf workerIdDtpoffLabel := by rw [← htb]; exact h.1.2.2.2.2.1
  have obj : ∀ {o : Obj}, o ∈ setupObjs → ∀ {q}, InRange (o.at tb).1 (o.at tb).2 q → ∀ b ∈ σ.live,
      ¬ InRange b.1 b.2 q := fun {_} ho {q} hx ↦
    himg _ (Obj.region (setupObj_in setup_sub_proveAll ho)) q hx
  -- the statics are in no live block
  have stat : ∀ {q}, DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q ∨
      (∃ l ∈ startStatics, InRange (addrOf l.1) l.2 q) → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun {q} hs ↦ by
    rcases hs with (hs | hs | hs) | hs | hs
    · exact obj topology_obj (Nat.lt_of_lt_of_le hs (show topoBytes ≤ 24 by decide))
    · exact obj pool_obj (Nat.lt_of_lt_of_le hs (show poolStaticBytes ≤ 16 by decide))
    · exact obj worker_obj (by rw [hc] at hs; exact hs)
    · exact obj (o := .static (globalPanicCountLabel, 8)) (by decide +kernel) hs
    · exact (hS.off q hs).2
  -- each byte that a dispatch shares is a static, the pool's, a thread's record or a thread's word
  have cases : ∀ {q}, Shared σ T p wp cell sc d q →
      (DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q ∨
        ∃ l ∈ startStatics, InRange (addrOf l.1) l.2 q) ∨ PoolMem p wp T d q ∨
      (2 ≤ T ∧ ∃ i, 0 < i ∧ i < T ∧ InRange (σ.thr i) threadBytes q) ∨ ∃ i < T, ThreadWord sc.tbs i q := by
    rintro q ((hq | hq | hq | hq | hq) | ⟨i, hi, ⟨h2, h0, ho, hq⟩ | hq⟩ | ⟨h2, ⟨i, h0, hi, hq | hq⟩ | hq⟩)
    · exact .inr (.inl hq)
    · exact .inl (.inl (.inl hq))
    · exact .inl (.inl (.inr (.inl hq)))
    · exact .inl (.inl (.inr (.inr hq)))
    · exact .inl (.inr (.inl hq))
    · exact .inr (.inr (.inl ⟨h2, i, h0, hi, ((h.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).2.2.1 ho ▸ hq⟩))
    · exact .inr (.inr (.inr ⟨i, hi, .inl hq⟩))
    · exact .inr (.inr (.inl ⟨h2, i, h0, hi, hq⟩))
    · exact .inr (.inr (.inr ⟨i, hi, .inr ⟨h0, hq⟩⟩))
    · exact .inl (.inr (.inr hq))
  refine ⟨fun q hq hr ↦ ?_, fun h2 ↦ (hpl h2).start, fun i hi q hq hx ↦ ?_, fun q hq ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · rcases cases hq with hs | hq | ⟨h2, i, h0, hi, hq⟩ | ⟨i, hi, hq⟩
    · exact static_off h hpl hl htb hscr hs (stat hs) hr
    · obtain ⟨j, hj, hx | ⟨hx, -⟩⟩ := regions_cases h hr
      · have off := (h.1.2.2.2.1 j hj).2.2.2.2.2.2 q (.inl hx)
        obtain ⟨l1, l2, l3, -⟩ := h.1.2.2.2.2.2.2.1 hq.1
        rcases hq.2 with hq | hq | ⟨i, hi, ho, hq⟩
        · exact off _ l1 hq
        · exact off _ l2 hq
        · exact off _ (l3 i hi ho).1 (inRange_parker hq)
      · exact ((hpl hq.1).lines j hj q hx).1 hq
    · obtain ⟨j, hj, hx | ⟨hx, -⟩⟩ := regions_cases h hr
      · exact (h.1.2.2.2.1 j hj).2.2.2.2.2.2 q (.inl hx) _ ((h.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).1 hq
      · exact ((hpl h2).lines j hj q hx).2 i h0 hi hq
    · obtain ⟨j, hj, hx | ⟨hx, hlive⟩⟩ := regions_cases h hr
      · exact ((h.1.2.2.2.1 i hi).2.2.2.2.2.1 q hq).2.2 j hj hx
      · exact (h.1.2.2.2.1 i hi).2.2.2.2.2.2 q (.inr hq) _ hlive hx
  · have ht : Still tb d q := .inr (.inl ⟨(gPowTablesLabel, 56), by decide +kernel, hx⟩)
    rcases hq with hq | hq
    · exact hpm q (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩)) ht
    · exact hpm q (.inr (.inr (.inl ⟨i, hi, hq⟩))) ht
  · obtain ⟨b, hb, hbq⟩ := id hq
    rcases cases hx with hs | hx | ⟨h2, i, h0, hi, hx⟩ | hx
    · exact stat hs b (gPow_live hG hb) hbq
    · exact hpm q (.inl hx) (.inl hq)
    · exact hpm q (.inr (.inr (.inr ⟨h2, .inl ⟨i, h0, hi, .inl hx⟩⟩))) (.inl hq)
    · exact hpm q (.inr (.inr (.inl hx))) (.inl hq)
  · exact hpm q (.inr (.inl hx)) (.inl hq)

end

end

#guard_axioms placed_of_ready

end ProverAsm.Contract.Prove.EntryImage
