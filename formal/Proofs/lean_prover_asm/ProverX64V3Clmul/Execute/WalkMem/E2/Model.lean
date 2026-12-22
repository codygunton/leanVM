module

public import ProverAsm.Model.Execute.Model

/-!
# The model's steps of B-E2's hints

`runHint` (`ProverAsm.Model.Execute.Model`) of `FieldLimbs`, `BitDecompose`, `BitDecomposeExp`,
`DigitDecomposeExp`, `WindowsExp` and `Log2Ceil`, in the order the code takes its checks, and the
loops `putEach` one cell at a time (`putEach_succ`), as the handlers' cuts meet them.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute

@[expose] public section

variable {T : Type} [GPowTable T]

omit [GPowTable T] in
/-- **`putEach` one more cell**: the first `n` cells, then cell `b + n`. -/
theorem putEach_succ (m : Mem T) (b n : Nat) (f : Nat → E) :
    putEach m b (n + 1) f = (do let m ← putEach m b n f; m.put (b + n) (f n)) := by
  unfold putEach
  rw [List.range_succ, List.foldlM_append]
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]

omit [GPowTable T] in
theorem putEach_zero (m : Mem T) (b : Nat) (f : Nat → E) : putEach m b 0 f = .ok m := rfl

/-- `cell_at`'s check. -/
theorem cellAt_eq (base offset : Nat) :
    cellAt base offset = if base + offset < maxCells then .ok (base + offset) else .error .outOfMemory := by
  unfold cellAt runAt
  by_cases h : base + offset < maxCells
  · simp only [show base + offset + 1 ≤ maxCells by omega, h, ↓reduceIte]; rfl
  · simp only [show ¬ base + offset + 1 ≤ maxCells by omega, h, ↓reduceIte]; rfl

/-- `run_at`'s check. -/
theorem runAt_eq (base offset len : Nat) :
    runAt base offset len =
      if base + offset + len ≤ maxCells then .ok (base + offset) else .error .outOfMemory := rfl

/-- A limb of a word, as `FieldLimbs` writes it. -/
def limbOf (v : E) (j : Nat) : E := ofK ([v.c0, v.c1, v.c2].getD j 0)

/-- **`FieldLimbs`**: the value's cell and the run's checks, then the limbs put one by one. -/
theorem runHint_fieldLimbs (m : Mem T) (r : Run) (value base len sid : Nat) :
    runHint m r (.fieldLimbs value base len) sid =
      if r.fp + value < maxCells then
        if r.fp + base + len ≤ maxCells then
          (putEach m (r.fp + base) len (limbOf (m.word (r.fp + value)))).map (·, r)
        else .error .outOfMemory
      else .error .outOfMemory := by
  simp only [runHint, cellAt_eq, runAt_eq]
  by_cases h1 : r.fp + value < maxCells
  · by_cases h2 : r.fp + base + len ≤ maxCells
    · simp only [h1, h2, ↓reduceIte]
      change (putEach m (r.fp + base) len (limbOf (m.word (r.fp + value))) >>= fun x ↦
        pure (x, r)) = _
      cases putEach m (r.fp + base) len (limbOf (m.word (r.fp + value))) <;> rfl
    · simp only [h1, h2, ↓reduceIte]; rfl
  · simp only [h1, ↓reduceIte]; rfl

/-! ### `Mem.put` of one cell, in the order the inlined code takes it -/

omit [GPowTable T] in
/-- **`Mem.put` past `used`**: `Mem::grow` first, then the put of the grown `Mem`. -/
theorem put_grow (x : Mem T) {a : Nat} (v : E) (h : x.used ≤ a) : x.put a v = (x.grow a).put a v := by
  have e : x.ensure a = (x.grow a).ensure a := by
    simp [Mem.ensure, Mem.grow, Mem.reserve, h]
  unfold Mem.put Mem.store
  rw [e]

omit [GPowTable T] in
/-- **`Mem.put` of a cell written with another word**: a conflict. -/
theorem put_conflict (x : Mem T) {a : Nat} {v : E} (h : a < x.used)
    (hc : (x.cells a).state = .written ∧ (x.cells a).word ≠ v) : ∃ f, x.put a v = .error f := by
  have e : x.ensure a = x := by simp [Mem.ensure, Nat.not_le.mpr h]
  refine ⟨.conflict a (x.word a) v, ?_⟩
  simp only [Mem.put, Mem.store, e, hc, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
  rfl

omit [GPowTable T] in
/-- **`Mem.put` of a cell not written with another word**: the cell stored, written, then
`Mem::spread` if it was linked. -/
theorem put_store (x : Mem T) {a : Nat} {v : E} (h : a < x.used)
    (hc : ¬ ((x.cells a).state = .written ∧ (x.cells a).word ≠ v)) :
    x.put a v = if (x.cells a).state = .linked then
        (x.setCell a { x.cells a with word := v, state := .written }).spread a v
      else .ok (x.setCell a { x.cells a with word := v, state := .written }) := by
  have e : x.ensure a = x := by simp [Mem.ensure, Nat.not_le.mpr h]
  simp only [Mem.put, Mem.store, e, hc, ↓reduceIte]
  by_cases hl : (x.cells a).state = .linked
  · simp only [hl, beq_self_eq_true, ↓reduceIte]; rfl
  · have : ((x.cells a).state == .linked) = false := by simpa using hl
    simp only [this, hl, ↓reduceIte, Bool.false_eq_true]; rfl

/-! ### `Except`'s steps, for unfolding `runHint`'s `do` blocks -/

section
variable {ε α β : Type}

theorem okB (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl
theorem errB (e : ε) (f : α → Except ε β) : (Except.error e >>= f : Except ε β) = .error e := rfl
theorem pureB (a : α) (f : α → Except ε β) : (pure a >>= f : Except ε β) = f a := rfl
theorem throwB (e : ε) (f : α → Except ε β) : (throw e >>= f : Except ε β) = .error e := rfl
theorem throwE (e : ε) : (throw e : Except ε α) = .error e := rfl
theorem pureE (a : α) : (pure a : Except ε α) = .ok a := rfl

/-- A `do` block's last step, `pure` of the result, is `Except.map`. -/
theorem bindPure (x : Except ε α) (f : α → β) : (x >>= fun y ↦ pure (f y)) = x.map f := by
  cases x <;> rfl

end

/-- The bit `j` `BitDecompose` writes. -/
def bitOf (v : E) (j : Nat) : E := wordOf (wordBit v j)

/-- **`BitDecompose`**: the value's cell, the bits' base (`bits_base`), then the bits put one by
one. -/
theorem runHint_bitDecompose (m : Mem T) (r : Run) (value : Nat) (bits : Exec.BitsDest)
    (nbits sid : Nat) :
    runHint m r (.bitDecompose value bits nbits) sid =
      if r.fp + value < maxCells then
        match bitsBase m r.fp bits nbits with
        | .error e => .error e
        | .ok (bb, m') => (putEach m' bb nbits (bitOf (m.word (r.fp + value)))).map (·, r)
      else .error .outOfMemory := by
  simp only [runHint, cellAt_eq]
  by_cases h1 : r.fp + value < maxCells
  · simp only [h1, ↓reduceIte]
    change (bitsBase m r.fp bits nbits >>= fun p ↦
      putEach p.2 p.1 nbits (bitOf (m.word (r.fp + value))) >>= fun x ↦ pure (x, r)) = _
    cases bitsBase m r.fp bits nbits with
    | error => rfl
    | ok p => obtain ⟨bb, m'⟩ := p; cases putEach m' bb nbits (bitOf (m.word (r.fp + value))) <;> rfl
  · simp only [h1, ↓reduceIte]; rfl

/-- The bit `j` of the logarithm `n` that `BitDecomposeExp` writes. -/
def expBitOf (n j : Nat) : E := wordOf (n >>> j &&& 1)

/-- **`BitDecomposeExp`**: the value's cell, its `K` part, its logarithm below `2^nbits`
(`bounded_dlog`), the bits' base, then the bits put one by one. -/
theorem runHint_bitDecomposeExp (m : Mem T) (r : Run) (value : Nat) (bits : Exec.BitsDest)
    (nbits sid : Nat) :
    runHint m r (.bitDecomposeExp value bits nbits) sid =
      if r.fp + value < maxCells then
        match inK (m.word (r.fp + value)) with
        | .error e => .error e
        | .ok x =>
          match Exec.boundedDlog x nbits with
          | none => .error (.notAGPower x)
          | some n =>
            match bitsBase m r.fp bits nbits with
            | .error e => .error e
            | .ok (bb, m') => (putEach m' bb nbits (expBitOf n)).map (·, r)
      else .error .outOfMemory := by
  simp only [runHint, cellAt_eq]
  by_cases h1 : r.fp + value < maxCells
  · simp only [h1, ↓reduceIte, okB]
    rcases hk : inK (m.word (r.fp + value)) with e | x
    · simp only [errB]
    · simp only [okB]
      rcases hd : Exec.boundedDlog x nbits with _ | n
      · simp only [throwE]
      · simp only
        rcases hb : bitsBase m r.fp bits nbits with e | ⟨bb, m'⟩
        · simp only [errB]
        · simp only [okB]
          exact bindPure _ _
  · simp only [h1, ↓reduceIte]; rfl

/-- The window `i` of the value `v` that `WindowsExp` writes, as a power of `g`. -/
def windowOf (v : E) (start width i : Nat) : E := ofK (g ^ window v start width i)

/-- **`WindowsExp`**: the value's cell, the windows' base (`bits_base` of `pos + count` cells,
saturated at `2^32 - 1`), then the windows put one by one from `pos`. -/
theorem runHint_windowsExp (m : Mem T) (r : Run) (value : Nat) (dest : Exec.BitsDest)
    (pos start width count sid : Nat) :
    runHint m r (.windowsExp value dest pos start width count) sid =
      if r.fp + value < maxCells then
        match bitsBase m r.fp dest (min (pos + count) (2 ^ 32 - 1)) with
        | .error e => .error e
        | .ok (bb, m') =>
          (putEach m' (bb + pos) count (windowOf (m.word (r.fp + value)) start width)).map (·, r)
      else .error .outOfMemory := by
  simp only [runHint, cellAt_eq]
  by_cases h1 : r.fp + value < maxCells
  · simp only [h1, ↓reduceIte]
    change (bitsBase m r.fp dest (min (pos + count) (2 ^ 32 - 1)) >>= fun p ↦
      putEach p.2 (p.1 + pos) count (windowOf (m.word (r.fp + value)) start width) >>= fun y ↦
        pure (y, r)) = _
    cases bitsBase m r.fp dest (min (pos + count) (2 ^ 32 - 1)) with
    | error => rfl
    | ok p =>
      obtain ⟨bb, m'⟩ := p
      cases putEach m' (bb + pos) count (windowOf (m.word (r.fp + value)) start width) <;> rfl
  · simp only [h1, ↓reduceIte]; rfl

/-- The `u128::BITS - (word - 1).leading_zeros()` of `Log2Ceil`: the word of the `nbits` cells'
bits from `b`, its ceiling logarithm. -/
def ceilLog (m : Mem T) (b nbits : Nat) : Nat :=
  let word := (List.range nbits).foldl (fun w j ↦ if m.word (b + j) = 0 then w else w ||| 1 <<< j) 0
  if word ≤ 1 then 0 else Nat.log2 (word - 1) + 1

/-- **`Log2Ceil`**: the bits' base, the ceiling logarithm of their word, the destination's cell,
then `g^max cl floor` put there. -/
theorem runHint_log2Ceil (m : Mem T) (r : Run) (bits : Exec.BitsDest) (dst nbits floor sid : Nat) :
    runHint m r (.log2Ceil bits dst nbits floor) sid =
      match bitsBase m r.fp bits nbits with
      | .error e => .error e
      | .ok (b, m') =>
        if r.fp + dst < maxCells then
          (m'.put (r.fp + dst) (ofK (g ^ max (ceilLog m' b nbits) floor))).map (·, r)
        else .error .outOfMemory := by
  simp only [runHint, cellAt_eq]
  cases bitsBase m r.fp bits nbits with
  | error => rfl
  | ok p =>
    obtain ⟨b, m'⟩ := p
    by_cases h1 : r.fp + dst < maxCells
    · simp only [h1, ↓reduceIte]
      change (m'.put (r.fp + dst) (ofK (g ^ max (ceilLog m' b nbits) floor)) >>= fun y ↦
        pure (y, r)) = _
      cases m'.put (r.fp + dst) (ofK (g ^ max (ceilLog m' b nbits) floor)) <;> rfl
    · simp only [h1, ↓reduceIte]; rfl

/-- The digit `j` that `DigitDecomposeExp` writes, as a power of `g`: `digitBits` bits of the
logarithm `n` from `s + digitBits j`, none past bit `128`. -/
def digitOf (n s digitBits j : Nat) : E :=
  ofK (g ^ if 128 ≤ s + digitBits * j then 0 else n >>> (s + digitBits * j) &&& (2 ^ digitBits - 1))

/-- `DigitDecomposeExp`'s start: `start`, or the logarithm below `2^7` of the cell `c`'s `K` part
(`runHint`'s own steps; `digitStart_some` unfolds them). -/
def digitStart (m : Mem T) (fp start : Nat) : Option Nat → Except Fault Nat
  | none => pure start
  | some c => do
    let y ← inK (m.word (← cellAt fp c))
    let some s := Exec.boundedDlog y 7 | throw (.notAGPower y)
    pure s

omit [GPowTable T] in
/-- **The start from a cell**: its check, its `K` part, its logarithm below `2^7`. -/
theorem digitStart_some (m : Mem T) (fp start c : Nat) :
    digitStart m fp start (some c) =
      if fp + c < maxCells then
        match inK (m.word (fp + c)) with
        | .error e => .error e
        | .ok y =>
          match Exec.boundedDlog y 7 with
          | none => .error (.notAGPower y)
          | some s => .ok s
      else .error .outOfMemory := by
  simp only [digitStart, cellAt_eq]
  by_cases hc : fp + c < maxCells
  · simp only [hc, ↓reduceIte, okB]
    rcases hk : inK (m.word (fp + c)) with e | y
    · simp only [errB]
    · simp only [okB]
      rcases hd : Exec.boundedDlog y 7 with _ | s
      · simp only [throwE]
      · simp only [pureE]
  · simp only [hc, ↓reduceIte]; rfl

/-- **`DigitDecomposeExp`**: the value's cell, its `K` part, its logarithm below `2^nbits`, the
start (`digitStart`), the digits' base, then the digits put one by one. -/
theorem runHint_digitDecomposeExp (m : Mem T) (r : Run) (value : Nat) (dst : Exec.BitsDest)
    (nbits ndigits digitBits start : Nat) (startCell : Option Nat) (sid : Nat) :
    runHint m r (.digitDecomposeExp value dst nbits ndigits digitBits start startCell) sid =
      if r.fp + value < maxCells then
        match inK (m.word (r.fp + value)) with
        | .error e => .error e
        | .ok x =>
          match Exec.boundedDlog x nbits with
          | none => .error (.notAGPower x)
          | some n =>
            match digitStart m r.fp start startCell with
            | .error e => .error e
            | .ok s =>
              match bitsBase m r.fp dst ndigits with
              | .error e => .error e
              | .ok (bb, m') => (putEach m' bb ndigits (digitOf n s digitBits)).map (·, r)
      else .error .outOfMemory := by
  simp only [runHint, cellAt_eq]
  by_cases h1 : r.fp + value < maxCells
  · simp only [h1, ↓reduceIte, okB]
    rcases hk : inK (m.word (r.fp + value)) with e | x
    · simp only [errB]
    · simp only [okB]
      rcases hd : Exec.boundedDlog x nbits with _ | n
      · simp only [throwE]
      · simp only
        rcases startCell with _ | c
        · simp only [digitStart, pureE, okB]
          rcases hb : bitsBase m r.fp dst ndigits with e | ⟨bb, m'⟩
          · simp only [errB]
          · simp only [okB]
            exact bindPure _ _
        · rw [digitStart_some]
          by_cases hc : r.fp + c < maxCells
          · simp only [hc, ↓reduceIte, okB]
            rcases hy : inK (m.word (r.fp + c)) with e | y
            · simp only [errB]
            · simp only [okB]
              rcases hd' : Exec.boundedDlog y 7 with _ | s
              · simp only [throwB]
              · simp only [pureB]
                rcases hb : bitsBase m r.fp dst ndigits with e | ⟨bb, m'⟩
                · simp only [errB]
                · simp only [okB]
                  exact bindPure _ _
          · simp only [hc, ↓reduceIte, errB]
  · simp only [h1, ↓reduceIte]; rfl

end

end ProverX64V3Clmul.Execute.WalkMem.E2
