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

end

end ProverX64V3Clmul.Execute.WalkMem.E5
