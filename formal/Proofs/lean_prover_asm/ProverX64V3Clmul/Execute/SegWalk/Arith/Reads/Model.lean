module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Mid
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Model

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: the model

`reads` runs `read a`, `read b` (`readsOut`). What `put`'s precondition needs of the machine after:

- `slot_count_read`: a read raises one cell's count by one and leaves every other slot's;
- `readsOut_fit`: so two reads keep `CountsFit 1` from `CountsFit 3`;
- `readsOut_nbump`: two reads bump twice;
- `readsOut_rows`: two reads keep the rows.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open ProverAsm.Model.Segments (Segment SegMem Over setAt)
open ProverAsm.Model.Execute (Cell CellState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.ReadK

@[expose] public section

variable {T : Type}

/-- **`over`'s cell**: the overlay entry's, else `fresh`'s. -/
theorem over_fst (s : SegMem T) (c : Nat) :
    (s.over c).1 = ((s.seg.overlay c).map (·.cell)).getD (s.fresh c) := by
  by_cases h : s.foreign c = true <;>
    simp only [SegMem.over, h, ↓reduceIte, Bool.false_eq_true] <;> split <;> rename_i heq <;>
    (try simp only [SegMem.abandon] at heq) <;> simp only [heq, Option.map_some, Option.getD_some,
      Option.map_none, Option.getD_none]
  rfl

/-- `over c` keeps every other cell's overlay entry. -/
theorem over_overlay_ne (s : SegMem T) {c k : Nat} (hk : k ≠ c) :
    (s.over c).2.seg.overlay k = s.seg.overlay k := by
  unfold SegMem.over
  by_cases h : s.foreign c = true <;> cases ho : s.seg.overlay c <;>
    simp [h, ho, SegMem.abandon, setAt, hk]

theorem over_seeds (s : SegMem T) (c : Nat) : (s.over c).2.seg.seeds = s.seg.seeds := by
  unfold SegMem.over
  by_cases h : s.foreign c = true <;> cases ho : s.seg.overlay c <;> simp [h, ho, SegMem.abandon]

/-- **A slot's cell**: an own cell's word in memory, another's overlay entry or `fresh`'s. -/
theorem slot_fst (s : SegMem T) (k : Nat) :
    (s.slot k).1 = if s.own k then s.mem.cells k
      else ((s.seg.overlay k).map (·.cell)).getD (s.fresh k) := by
  unfold SegMem.slot
  split
  · rfl
  · exact over_fst s k

/-- **A slot's cell depends only on** the ranges, the seeds, the cell's overlay entry, the
pages' count and the cell's word in memory. -/
theorem slot_fst_congr {s s' : SegMem T} {k : Nat} (hown : s.seg.own = s'.seg.own)
    (hnext : s.seg.next = s'.seg.next) (hpar : s.seg.parLo = s'.seg.parLo)
    (hseeds : s.seg.seeds = s'.seg.seeds) (hov : s.seg.overlay k = s'.seg.overlay k)
    (hpages : s.mem.pages = s'.mem.pages) (hcell : s.mem.cells k = s'.mem.cells k) :
    (s.slot k).1 = (s'.slot k).1 := by
  have ho : s.own k = s'.own k := by simp only [SegMem.own, hown]
  have hf : s.foreign k = s'.foreign k := by simp only [SegMem.foreign, hnext, hpar]
  have hfr : s.fresh k = s'.fresh k := by simp only [SegMem.fresh, hseeds, hnext, hf, hpages, hcell]
  rw [slot_fst, slot_fst, ho, hcell, hov, hfr]

/-- `ensure` keeps every slot's cell. -/
theorem slot_ensure (s : SegMem T) (c k : Nat) : ((s.ensure c).slot k).1 = (s.slot k).1 :=
  slot_fst_congr rfl rfl rfl rfl rfl rfl rfl

/-- `afterOver`'s fields: `over`'s, abandoned or not. -/
theorem afterOver_fields (s : SegMem T) (c : Nat) :
    (afterOver s c).seg.overlay = ((s.ensure c).over c).2.seg.overlay ∧
      (afterOver s c).mem = s.mem ∧ (afterOver s c).seg.own = s.seg.own ∧
      (afterOver s c).seg.next = s.seg.next ∧ (afterOver s c).seg.parLo = s.seg.parLo ∧
      (afterOver s c).seg.seeds = s.seg.seeds := by
  obtain ⟨hm, hown, hnext, hpar, -⟩ := over_fields (s.ensure c) c
  have hs := over_seeds (s.ensure c) c
  unfold afterOver
  dsimp only
  split <;> exact ⟨rfl, hm, hown, hnext, hpar, hs⟩

/-- **A read raises its cell's count by one**, and keeps its word and state and every other slot's cell. -/
theorem slot_read (s : SegMem T) (c k : Nat) :
    ((s.read c).2.2.slot k).1 = if k = c then { (s.slot k).1 with count := (s.slot k).1.count + 1 } else (s.slot k).1 := by
  cases hc : s.own c
  · rw [read_not_own hc]
    obtain ⟨hAo, hAm, hAown, hAn, hAp, hAs⟩ := afterOver_fields s c
    have hownA : (afterOver s c).own c = false := by
      simp only [SegMem.own, hAown]; exact hc
    -- `readOver`'s overlay: `afterOver`'s, its entry at `c` with the count raised.
    have hR : (readOver s c).seg.overlay = setAt (afterOver s c).seg.overlay c
          (((afterOver s c).seg.overlay c).map ({ · with cell :=
            { ((s.ensure c).over c).1 with count := ((s.ensure c).over c).1.count + 1 } })) ∧
        (readOver s c).mem = s.mem ∧ (readOver s c).seg.own = s.seg.own ∧
        (readOver s c).seg.next = s.seg.next ∧ (readOver s c).seg.parLo = s.seg.parLo ∧
        (readOver s c).seg.seeds = s.seg.seeds := by
      simp only [readOver, SegMem.setSlot, hownA, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, hAm, hAown, hAn, hAp, hAs⟩
    obtain ⟨hRo, hRm, hRown, hRn, hRp, hRs⟩ := hR
    obtain ⟨o, ho, hoc⟩ := over_overlay (s.ensure c) c
    have hownR : (readOver s c).own c = false := by simp only [SegMem.own, hRown]; exact hc
    by_cases hk : k = c
    · subst hk
      simp only [↓reduceIte]
      rw [slot_fst, hownR, slot_fst, hc]
      simp only [Bool.false_eq_true, ↓reduceIte, hRo, setAt, hAo, ho, Option.map_some,
        Option.getD_some]
      rw [over_fst]
      rfl
    · simp only [hk, ↓reduceIte]
      refine slot_fst_congr hRown hRn hRp hRs ?_ (by rw [hRm]) (by rw [hRm])
      simp only [hRo, setAt, hk, ↓reduceIte, hAo, over_overlay_ne _ hk]
      rfl
  · rw [read_own hc]
    by_cases hk : k = c
    · subst hk
      simp only [↓reduceIte]
      have h1 : (readOwn s k).own k = true := hc
      simp only [slot_fst, h1, hc, ↓reduceIte]
      simp [readOwn, ProverAsm.Model.Execute.Mem.setCell]
    · simp only [hk, ↓reduceIte]
      exact slot_fst_congr rfl rfl rfl rfl rfl rfl
        (by simp [readOwn, ProverAsm.Model.Execute.Mem.setCell, hk])

/-- **A read raises its cell's count by one** and keeps every other slot's. -/
theorem slot_count_read (s : SegMem T) (c k : Nat) :
    ((s.read c).2.2.slot k).1.count = (s.slot k).1.count + if k = c then 1 else 0 := by
  rw [slot_read]
  split <;> rfl

/-- **A read keeps every slot's word.** -/
theorem slot_word_read (s : SegMem T) (c k : Nat) : ((s.read c).2.2.slot k).1.word = (s.slot k).1.word := by
  rw [slot_read]
  split <;> rfl

/-- A read keeps the counts below the bound with one fewer to go. -/
theorem fit_read {j : Nat} {s : SegMem GPow} (h : CountsFit (j + 1) s) (c : Nat) :
    CountsFit j (s.read c).2.2 := by
  intro k
  rw [slot_count_read]
  have := h k
  split <;> omega

/-- **Two reads keep `CountsFit 1`** from `CountsFit 3`. -/
theorem readsOut_fit {s : SegMem GPow} (h : CountsFit 3 s) (aa ab : Nat) :
    CountsFit 1 (readsOut s aa ab).2.2 := by
  unfold readsOut
  dsimp only
  exact fit_read (fit_read (j := 2) h aa) ab

/-- A read bumps once. -/
theorem nbump_read (s : SegMem T) (c : Nat) : (s.read c).2.2.seg.nbump = s.seg.nbump + 1 := by
  cases hc : s.own c
  · rw [read_not_own hc]
    obtain ⟨-, -, -, -, -, -, hn, -⟩ := over_fields (s.ensure c) c
    have hA : (afterOver s c).seg.nbump = s.seg.nbump := by
      unfold afterOver; dsimp only; split <;> exact hn
    have hS : ∀ (t : SegMem T) x, (t.setSlot c x).seg.nbump = t.seg.nbump := fun t x ↦ by
      unfold SegMem.setSlot; split <;> rfl
    simp only [readOver, hS, hA]
  · rw [read_own hc]
    rfl

/-- **Two reads bump twice.** -/
theorem readsOut_nbump {s : SegMem GPow} (h : s.seg.nbump = 0) (aa ab : Nat) :
    (readsOut s aa ab).2.2.seg.nbump = 2 := by
  simp only [readsOut, nbump_read, h]

/-- `over` keeps the rows. -/
theorem over_rows (s : SegMem T) (c : Nat) : (s.over c).2.seg.rows = s.seg.rows := by
  by_cases hf : s.foreign c = true <;> cases ho : s.seg.overlay c <;>
    simp [SegMem.over, hf, ho, SegMem.abandon]

/-- A read keeps the rows. -/
theorem rows_read (s : SegMem T) (c : Nat) : (s.read c).2.2.seg.rows = s.seg.rows := by
  cases hc : s.own c
  · rw [read_not_own hc]
    have hA : (afterOver s c).seg.rows = s.seg.rows := by
      unfold afterOver
      dsimp only
      split
      · exact over_rows (s.ensure c) c
      · exact over_rows (s.ensure c) c
    have hS : ∀ (t : SegMem T) x, (t.setSlot c x).seg.rows = t.seg.rows := fun t x ↦ by
      unfold SegMem.setSlot; split <;> rfl
    simp only [readOver, hS, hA]
  · rw [read_own hc]
    rfl

/-- `readsOut`'s words. -/
theorem readsOut_fst (s : SegMem GPow) (aa ab : Nat) : (readsOut s aa ab).1 = (s.read aa).1 := by
  simp only [readsOut]

theorem readsOut_snd_fst (s : SegMem GPow) (aa ab : Nat) :
    (readsOut s aa ab).2.1 = ((s.read aa).2.2.read ab).1 := by
  simp only [readsOut]

/-- **`over` after `afterOver`** finds the cell and changes nothing. -/
theorem afterOver_over (s : SegMem T) (c : Nat) :
    (afterOver s c).over c = (((s.ensure c).over c).1, afterOver s c) :=
  over_again (s.ensure c) c _

/-- A read keeps the own ranges. -/
theorem own_read (s : SegMem T) (c : Nat) : (s.read c).2.2.seg.own = s.seg.own := by
  cases hc : s.own c
  · rw [read_not_own hc]
    have hA : (afterOver s c).seg.own = s.seg.own := (afterOver_fields s c).2.2.1
    have hS : ∀ (t : SegMem T) x, (t.setSlot c x).seg.own = t.seg.own := fun t x ↦ by
      unfold SegMem.setSlot; split <;> rfl
    simp only [readOver, hS, hA]
  · rw [read_own hc]
    rfl

/-- **Two reads keep the rows.** -/
theorem readsOut_rows (s : SegMem GPow) (aa ab : Nat) :
    (readsOut s aa ab).2.2.seg.rows = s.seg.rows := by
  simp only [readsOut, rows_read]

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
