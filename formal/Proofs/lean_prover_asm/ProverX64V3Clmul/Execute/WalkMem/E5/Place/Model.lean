module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Out.Model

/-!
# The model's `KECCAK` step: the placed write

`keccakWrite`'s `some c` branch (`execute.rs:1406`) in the order the handler takes it: the output's
cells `cell_at(base, j)?`, `j < written` (`next`'s loop): one past `MAX_CELLS` fails the op with
`OutOfMemory` (`keccakWrite_place_error`); else the cells `base + j`, their prior words
(`priorWords`, `Mem.word`'s low limbs), `place_value`'s cells, and those put and counted in turn
(`placedWrite`, one more at a time: `placedWrite_succ`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute
open ProverX64V3Clmul.Execute.WalkMem.E3.Set (cellAt_of_lt cellAt_of_ge)

@[expose] public section

variable {T : Type}

/-- **The prior words** of the `n` cells from `base`: each cell's word's low limbs. -/
def priorWords (m : Mem T) (base n : Nat) : List (K × K) :=
  (List.range n).map fun j ↦ ((m.word (base + j)).c0, (m.word (base + j)).c1)

/-- The placed write's `j`th cell: `put_counted` of the word of the limbs `w` at `base + j`. -/
def placedStep (base : Nat) (ws : List (K × K)) (m : Mem T) (j : Nat) : Except Fault (Mem T) :=
  (m.putCounted (base + j) (E.ofLimbs (ws.getD j (0, 0)).1 (ws.getD j (0, 0)).2 0)).map (·.2)

/-- **The placed write's first `n` cells** from `base`, the limbs `ws`, from `m`. -/
def placedWrite (base : Nat) (ws : List (K × K)) (m : Mem T) (n : Nat) : Except Fault (Mem T) :=
  (List.range n).foldlM (placedStep base ws) m

/-- **One more cell.** -/
theorem placedWrite_succ (base : Nat) (ws : List (K × K)) (m : Mem T) (n : Nat) :
    placedWrite base ws m (n + 1) = (placedWrite base ws m n).bind (placedStep base ws · n) := by
  unfold placedWrite
  rw [List.range_succ, List.foldlM_append]
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
  rfl

/-- The model's fold over the cells zipped with their words, from the `k`th, is `placedStep`'s. -/
theorem zip_foldlM (base : Nat) (ws : List (K × K)) :
    ∀ (k : Nat) (vs : List (K × K)) (m : Mem T), vs = ws.drop k →
      (((List.range' k vs.length).map (base + ·)).zip vs).foldlM
        (fun m (a, (w0, w1)) ↦ do let (_, m) ← m.putCounted a (E.ofLimbs w0 w1 0); pure m) m =
      (List.range' k vs.length).foldlM (placedStep base ws) m
  | _, [], _, _ => rfl
  | k, v :: vs, m, h => by
    have hv : ws.getD k (0, 0) = v := by
      have := congrArg List.head? h
      simp only [List.head?_cons, List.head?_drop] at this
      rw [List.getD_eq_getElem?_getD, ← this]
      rfl
    have ih := zip_foldlM base ws (k + 1) vs
    simp only [List.length_cons, List.range'_succ, List.map_cons, List.zip_cons_cons,
      List.foldlM_cons]
    unfold placedStep
    rw [hv]
    obtain ⟨w0, w1⟩ := v
    cases hp : m.putCounted (base + k) (E.ofLimbs w0 w1 0) with
    | error e => rfl
    | ok r =>
      show (List.zip _ vs).foldlM _ r.2 = (List.range' (k + 1) vs.length).foldlM _ r.2
      exact ih r.2 (by rw [List.drop_add_one_eq_tail_drop, ← h]; rfl)

/-- **The placed write in range**: the `written` cells from `base` below `MAX_CELLS`, the write
is `placedWrite` of `place_value`'s cells of the prior words. -/
theorem keccakWrite_place {m : Mem T} {base : Nat} {flags : KeccakFlags} {out : KeccakState}
    {c : Fin 8} (hc : flags.place = some c) (hb : base + flags.written ≤ maxCells) :
    keccakWrite m base flags out =
      placedWrite base (placeValue (priorWords m base flags.written) out c) m flags.written := by
  have hcells : (List.range flags.written).mapM (cellAt base) =
      .ok ((List.range flags.written).map (base + ·)) :=
    mapM_range_ok _ _ _ fun j hj ↦ cellAt_of_lt (by omega)
  have hlen : (placeValue (priorWords m base flags.written) out c).length = flags.written := by
    simp [placeValue, priorWords]
  unfold keccakWrite
  rw [hc]
  simp only [bind, Except.bind, hcells, List.map_map]
  have e : (List.map ((fun a ↦ ((m.word a).c0, (m.word a).c1)) ∘ (base + ·))
      (List.range flags.written)) = priorWords m base flags.written := rfl
  rw [e]
  have hz := zip_foldlM base (placeValue (priorWords m base flags.written) out c) 0 _ m rfl
  rw [List.drop_zero, hlen, ← List.range_eq_range'] at hz
  exact hz

/-- **A cell past `MAX_CELLS`**: the placed write fails with `OutOfMemory`. -/
theorem keccakWrite_place_error {m : Mem T} {base : Nat} {flags : KeccakFlags}
    {out : KeccakState} {c : Fin 8} (hc : flags.place = some c) (hlt : base < maxCells)
    (hb : maxCells < base + flags.written) :
    keccakWrite m base flags out = .error .outOfMemory := by
  have hcells : (List.range flags.written).mapM (cellAt base) = .error .outOfMemory :=
    mapM_range_error (cellAt base) (base + ·) (maxCells - base) .outOfMemory
      (fun j hj ↦ cellAt_of_lt (by omega)) (cellAt_of_ge (by omega)) _ (by omega)
  unfold keccakWrite
  rw [hc]
  simp only [bind, Except.bind, hcells]

/-! ## The reads keep the words -/

/-- **A read keeps the cells' words** and covers more. -/
theorem read_words (m : Mem T) (c : Nat) :
    (∀ a, ((m.read c).2.2.cells a).word = (m.cells a).word) ∧ m.used ≤ (m.read c).2.2.used := by
  refine ⟨fun a ↦ ?_, ?_⟩
  · by_cases h : a = c <;> simp [read_cells, h]
  · rw [read_used, Mem.used_ensure]; omega

/-- **`KECCAK`'s reads keep the cells' words** and cover more. -/
theorem keccakReads_words : ∀ {m m' : Mem T} {l : List Nat} {ws : List (K × K)},
    keccakReads m l = .ok (ws, m') →
    (∀ a, (m'.cells a).word = (m.cells a).word) ∧ m.used ≤ m'.used
  | m, m', [], ws, h => by
    simp only [keccakReads, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨fun _ ↦ rfl, le_refl _⟩
  | m, m', c :: l, ws, h => by
    rw [keccakReads_cons] at h
    split at h
    · cases h
    · cases hr : keccakReads (m.read c).2.2 l with
      | error e => rw [hr] at h; cases h
      | ok p =>
        obtain ⟨ws', m''⟩ := p
        rw [hr] at h
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        obtain ⟨hw1, hu1⟩ := read_words m c
        obtain ⟨hw2, hu2⟩ := keccakReads_words hr
        exact ⟨fun a ↦ (hw2 a).trans (hw1 a), le_trans hu1 hu2⟩

/-- `Mem.word` is the cell's word, every cell at or past `used` of word `0`. -/
theorem word_eq_cells {m : Mem T} (hW : ∀ a, m.used ≤ a → (m.cells a).word = 0) (a : Nat) :
    m.word a = (m.cells a).word := by
  unfold Mem.word Mem.covered
  by_cases hu : a < m.used
  · simp only [hu, ↓reduceIte]
  · simp only [hu, ↓reduceIte]
    exact (hW a (Nat.le_of_not_lt hu)).symm

/-- **`KECCAK`'s reads keep the words** (`Mem.word`), every cell at or past `used` of word `0`. -/
theorem keccakReads_word {m m' : Mem T} {l : List Nat} {ws : List (K × K)}
    (h : keccakReads m l = .ok (ws, m')) (hW : ∀ a, m.used ≤ a → (m.cells a).word = 0)
    (a : Nat) : m'.word a = m.word a := by
  obtain ⟨hw, hu⟩ := keccakReads_words h
  have hW' : ∀ a, m'.used ≤ a → (m'.cells a).word = 0 := fun a ha ↦ by
    rw [hw]; exact hW a (by omega)
  rw [word_eq_cells hW', word_eq_cells hW, hw]

/-- The prior words, past `KECCAK`'s reads, are the entry's. -/
theorem priorWords_reads {m m' : Mem T} {l : List Nat} {ws : List (K × K)}
    (h : keccakReads m l = .ok (ws, m')) (hW : ∀ a, m.used ≤ a → (m.cells a).word = 0)
    (base n : Nat) : priorWords m' base n = priorWords m base n := by
  simp only [priorWords, keccakReads_word h hW]

end

end ProverX64V3Clmul.Execute.WalkMem.E5
