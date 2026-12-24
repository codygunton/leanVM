module

public import ProverAsm.Model.Execute.Model
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Model
public import ProverAsm.Model.Execute.MemFacts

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

/-- **The cells `cs` read in turn**, without `keccakReads`' test: each read's word and count before
it, and the `Mem` after the last. -/
def readsAll (m : Mem T) : List Nat → List (E × Nat) × Mem T
  | [] => ([], m)
  | c :: cs =>
    (((m.read c).1, (m.read c).2.1) :: (readsAll (m.read c).2.2 cs).1, (readsAll (m.read c).2.2 cs).2)

theorem readsAll_length (m : Mem T) : ∀ l, (readsAll m l).1.length = l.length
  | [] => rfl
  | c :: l => by
    show ((readsAll (m.read c).2.2 l).1).length + 1 = l.length + 1
    rw [readsAll_length]

/-- **`readsAll` of `l₁ ++ l₂`**: those of `l₁`, then those of `l₂` from the `Mem` after. -/
theorem readsAll_append (m : Mem T) : ∀ (l₁ l₂ : List Nat), readsAll m (l₁ ++ l₂) =
    ((readsAll m l₁).1 ++ (readsAll (readsAll m l₁).2 l₂).1, (readsAll (readsAll m l₁).2 l₂).2)
  | [], _ => rfl
  | c :: l₁, l₂ => by
    show (_ :: (readsAll (m.read c).2.2 (l₁ ++ l₂)).1, (readsAll (m.read c).2.2 (l₁ ++ l₂)).2) = _
    rw [readsAll_append (m.read c).2.2 l₁ l₂]
    rfl

/-- **One more read**: the first `j + 1` cells of `l` read are the first `j`, then `l[j]`. -/
theorem readsAll_take_succ (m : Mem T) (l : List Nat) {j : Nat} (hj : j < l.length) :
    readsAll m (l.take (j + 1)) =
      ((readsAll m (l.take j)).1 ++ [(((readsAll m (l.take j)).2.read l[j]).1,
        ((readsAll m (l.take j)).2.read l[j]).2.1)], ((readsAll m (l.take j)).2.read l[j]).2.2) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, readsAll_append]
  rfl

/-- **The reads pass** where no word read has a top limb: the words' low limbs and `readsAll`'s
`Mem`. -/
theorem keccakReads_all (m : Mem T) : ∀ l, (∀ p ∈ (readsAll m l).1, p.1.c2 = 0) →
    keccakReads m l = .ok ((readsAll m l).1.map (fun p ↦ (p.1.c0, p.1.c1)), (readsAll m l).2)
  | [], _ => rfl
  | c :: l, h => by
    have h' : ∀ p ∈ ((m.read c).1, (m.read c).2.1) :: (readsAll (m.read c).2.2 l).1, p.1.c2 = 0 := h
    rw [keccakReads_cons]
    split
    · exact absurd (h' _ List.mem_cons_self) (by assumption)
    · rw [keccakReads_all (m.read c).2.2 l fun p hp ↦ h' p (List.mem_cons_of_mem _ hp)]
      rfl

/-- **The reads fail** at a read `j` whose word has a top limb, those before passing. -/
theorem keccakReads_err (m : Mem T) (l : List Nat) {j : Nat} (hj : j < l.length)
    (h : ∀ p ∈ (readsAll m (l.take j)).1, p.1.c2 = 0)
    (hc : ((readsAll m (l.take j)).2.read l[j]).1.c2 ≠ 0) :
    keccakReads m l = .error .keccakInput := by
  have hl : l = l.take j ++ l[j] :: l.drop (j + 1) := by simp
  conv_lhs => rw [hl]
  rw [keccakReads_append, keccakReads_all m _ h]
  show (do
      let (w₂, m₂) ← keccakReads (readsAll m (l.take j)).2 (l[j] :: l.drop (j + 1))
      pure (_ ++ w₂, m₂)) = _
  rw [keccakReads_cons]
  split
  · rfl
  · contradiction

/-- **A read's word is the cell's**: reads change the cells' states and counts, not their words. -/
theorem readsAll_word (x : Mem T) : ∀ (l : List Nat) (i : Nat) (hi : i < l.length),
    ((readsAll x l).1[i]'(by rw [readsAll_length]; exact hi)).1 = (x.cells l[i]).word
  | [], i, hi => absurd hi (by simp)
  | c :: l, 0, _ => read_fst
  | c :: l, i + 1, hi => by
    show ((readsAll (x.read c).2.2 l).1[i]'(by rw [readsAll_length]; simpa using hi)).1 = _
    rw [readsAll_word (x.read c).2.2 l i (by simpa using hi), read_cells]
    simp only [List.getElem_cons_succ]
    split <;> simp_all

/-- **The reads' limbs are the words' (`Mem.word`)**, where every cell at or past `used` is
unwritten (word `0`): `Mem.word` is `0` there, a read (which covers the cell first) the cell's. -/
theorem readsAll_limbs (x : Mem T) (l : List Nat) (hW : ∀ a, x.used ≤ a → (x.cells a).word = 0) :
    (readsAll x l).1.map (fun p ↦ (p.1.c0, p.1.c1)) =
      l.map fun c ↦ ((x.word c).c0, (x.word c).c1) := by
  apply List.ext_getElem (by simp [readsAll_length])
  intro i h1 h2
  simp only [List.getElem_map]
  have hi : i < l.length := by simpa using h2
  rw [readsAll_word x l i hi]
  have e : x.word l[i] = (x.cells l[i]).word := by
    unfold Mem.word Mem.covered
    by_cases hu : l[i] < x.used
    · simp only [hu, ↓reduceIte]
    · simp only [hu, ↓reduceIte]
      exact (hW _ (Nat.le_of_not_lt hu)).symm
  rw [e]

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

/-- **The reads failing**: every cell in range (`g`), the reads of them fail with `e`. -/
theorem runOp_keccak_reads_error [GPowTable T] (plan : Plan) (ks : Array KeccakState) (x : Mem T)
    (r : Run) (mo : Vector Nat 4) (tail b8 cap out : Nat) (xs : Vector Nat 2) (flags : KeccakFlags)
    (g : Nat → Nat)
    (hok : ∀ c < 17, keccakCellAt (keccakOffsets mo tail b8 cap out xs) r.fp c = .ok (g c))
    {e : Fault} (he : keccakReads x ((List.range 17).map g) = .error e) :
    runOp plan ks x r (.keccak mo tail b8 cap out xs flags) = .error e := by
  have h := mapM_range_ok (fun c ↦ keccakCellAt (keccakOffsets mo tail b8 cap out xs) r.fp c) g
    17 hok
  simp only [keccakCellAt, bind, Except.bind] at h
  simp only [runOp, bind, Except.bind, h, he]

/-- **`keccak_input` failing**: every cell in range, the reads passing, their limbs no lanes
(`keccakInputOf` none): `KeccakInput`. -/
theorem runOp_keccak_input_error [GPowTable T] (plan : Plan) (ks : Array KeccakState) (x : Mem T)
    (r : Run) (mo : Vector Nat 4) (tail b8 cap out : Nat) (xs : Vector Nat 2) (flags : KeccakFlags)
    (g : Nat → Nat)
    (hok : ∀ c < 17, keccakCellAt (keccakOffsets mo tail b8 cap out xs) r.fp c = .ok (g c))
    {reads : List (K × K)} {m1 : Mem T} (hr : keccakReads x ((List.range 17).map g) = .ok (reads, m1))
    (hn : keccakInputOf flags reads = none) :
    runOp plan ks x r (.keccak mo tail b8 cap out xs flags) = .error .keccakInput := by
  have h := mapM_range_ok (fun c ↦ keccakCellAt (keccakOffsets mo tail b8 cap out xs) r.fp c) g
    17 hok
  simp only [keccakCellAt, bind, Except.bind] at h
  simp only [runOp, bind, Except.bind, h, hr, hn]
  rfl

end

end ProverX64V3Clmul.Execute.WalkMem.E5
