module

public import ProverAsm.Model.Execute.Model
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Model

/-!
# The model's `KECCAK` step, before the permutation

`runOp`'s `Op::Keccak { m, tail, b8, cap, out, x, flags }` (`ProverAsm.Model.Execute.Model`) in
the order the handler (`.LBB484_586`) takes it:

- the 17 cells (`keccakCellAt`: `at(at(fp, offset)?, step)?`, `execute.rs:1420`), one at a time
  (`mapM_range_ok`, `mapM_range_error`): a cell past `MAX_CELLS` fails the op with `OutOfMemory`
  (`runOp_keccak_cell_error`);
- the reads (`keccakReads`), one at a time (`keccakReads_append`, `keccakReads_cons`);
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute
open ProverX64V3Clmul.Execute.WalkMem.E3.Set (cellAt_of_lt cellAt_of_ge)

@[expose] public section

/-! ## `mapM` over `0..n` -/

/-- **`mapM` over `0..n` succeeds** when each element does. -/
theorem mapM_range_ok {ε α : Type} (f : Nat → Except ε α) (g : Nat → α) :
    ∀ n, (∀ c < n, f c = .ok (g c)) →
      (List.range n).mapM f = .ok ((List.range n).map g)
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.mapM_append, mapM_range_ok f g n fun c hc ↦ h c (by omega),
      List.mapM_cons, List.mapM_nil, h n (by omega)]
    simp [List.map_append]

/-- **`mapM` over `0..n` fails at the first failing element** `c0`. -/
theorem mapM_range_error {ε α : Type} (f : Nat → Except ε α) (g : Nat → α) (c0 : Nat) (e : ε)
    (hok : ∀ c < c0, f c = .ok (g c)) (he : f c0 = .error e) :
    ∀ n, c0 < n → (List.range n).mapM f = .error e
  | 0, h => absurd h (by omega)
  | n + 1, h => by
    rw [List.range_succ, List.mapM_append]
    by_cases hn : c0 < n
    · rw [mapM_range_error f g c0 e hok he n hn]; rfl
    · have : c0 = n := by omega
      subst this
      rw [mapM_range_ok f g c0 hok, List.mapM_cons, he]
      rfl

/-! ## The cells -/

/-- Read `c`'s cell at frame `fp`: `at(at(fp, offset)?, step)?` of `cell_parts`' `(offset, step)`. -/
def keccakCellAt (offsets : List Nat) (fp : Nat) (c : Nat) : Except Fault Nat := do
  cellAt (← cellAt fp (cellParts offsets c).1) (cellParts offsets c).2

/-- **A cell in range**: `fp + offset + step` below `MAX_CELLS`. -/
theorem keccakCellAt_ok {offsets : List Nat} {fp c o st : Nat} (hp : cellParts offsets c = (o, st))
    (h : fp + o + st < maxCells) : keccakCellAt offsets fp c = .ok (fp + o + st) := by
  rw [keccakCellAt, hp]
  rw [cellAt_of_lt (by omega)]
  exact cellAt_of_lt h

/-- **The frame's cell `fp + offset` past `MAX_CELLS`**: `OutOfMemory`. -/
theorem keccakCellAt_oom1 {offsets : List Nat} {fp c o st : Nat} (hp : cellParts offsets c = (o, st))
    (h : maxCells ≤ fp + o) : keccakCellAt offsets fp c = .error .outOfMemory := by
  rw [keccakCellAt, hp]
  rw [cellAt_of_ge h]
  rfl

/-- **The cell `fp + offset + step` past `MAX_CELLS`**, `fp + offset` in: `OutOfMemory`. -/
theorem keccakCellAt_oom2 {offsets : List Nat} {fp c o st : Nat} (hp : cellParts offsets c = (o, st))
    (h1 : fp + o < maxCells) (h : maxCells ≤ fp + o + st) :
    keccakCellAt offsets fp c = .error .outOfMemory := by
  rw [keccakCellAt, hp]
  rw [cellAt_of_lt h1]
  exact cellAt_of_ge h

/-! ## The reads -/

variable {T : Type}

/-- The reads of `c :: cs`: `c`'s word, its top limb zero, then the rest. -/
theorem keccakReads_cons (m : Mem T) (c : Nat) (cs : List Nat) :
    keccakReads m (c :: cs) =
      if (m.read c).1.c2 ≠ 0 then .error Fault.keccakInput
      else (do
        let (ws, m') ← keccakReads (m.read c).2.2 cs
        pure (((m.read c).1.c0, (m.read c).1.c1) :: ws, m')) := by
  rw [keccakReads]
  rcases m.read c with ⟨w, n, m'⟩
  dsimp only
  split_ifs <;> rfl

/-- **The reads of `l₁ ++ l₂`**: those of `l₁`, then those of `l₂` from the `Mem` after. -/
theorem keccakReads_append (m : Mem T) :
    ∀ (l₁ l₂ : List Nat), keccakReads m (l₁ ++ l₂) = (do
      let (w₁, m₁) ← keccakReads m l₁
      let (w₂, m₂) ← keccakReads m₁ l₂
      pure (w₁ ++ w₂, m₂))
  | [], l₂ => by
    show keccakReads m l₂ = (do let (w₂, m₂) ← keccakReads m l₂; pure ([] ++ w₂, m₂))
    rcases keccakReads m l₂ with e | ⟨w, m'⟩ <;> rfl
  | c :: l₁, l₂ => by
    rw [List.cons_append, keccakReads_cons, keccakReads_cons]
    split_ifs with h
    · rfl
    · rw [keccakReads_append (m.read c).2.2 l₁ l₂]
      cases keccakReads (m.read c).2.2 l₁ with
      | error e => rfl
      | ok p =>
        cases h2 : keccakReads p.2 l₂ <;>
          simp [bind, Except.bind, pure, Except.pure, h2]

/-! ## The op -/

/-- **A cell past `MAX_CELLS`**: read `c0`'s cell fails, those before do not: `OutOfMemory`. -/
theorem runOp_keccak_cell_error [GPowTable T] (plan : Plan) (ks : Array KeccakState) (x : Mem T) (r : Run)
    (mo : Vector Nat 4) (tail b8 cap out : Nat) (xs : Vector Nat 2) (flags : KeccakFlags)
    {c0 : Nat} (hc0 : c0 < 17) (g : Nat → Nat)
    (hok : ∀ c < c0, keccakCellAt (keccakOffsets mo tail b8 cap out xs) r.fp c = .ok (g c))
    (he : keccakCellAt (keccakOffsets mo tail b8 cap out xs) r.fp c0 = .error Fault.outOfMemory) :
    runOp plan ks x r (.keccak mo tail b8 cap out xs flags) = .error Fault.outOfMemory := by
  have h := mapM_range_error (fun c ↦ keccakCellAt (keccakOffsets mo tail b8 cap out xs) r.fp c) g
    c0 _ hok he 17 hc0
  simp only [keccakCellAt] at h
  simp only [runOp, h]
  rfl

end

end ProverX64V3Clmul.Execute.WalkMem.E5
