module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Model
public import ProverX64V3Clmul.Execute.WalkMem.Handler

/-!
# `walk::<Mem>`'s `WitnessStack` and `WitnessHeap` handlers (x86-64): the model and the open step

`RHint::WitnessStack { base, len }` and `RHint::WitnessHeap { ptr, lo, len }` (`execute.rs:1104`,
`1112`): the run's base `b` (`run_at`), the stream's next entry `vs` (`Stream::pop`), then
`m.put(b + k, vs[k])` for each `k` (`putRun`).

- `putRun_snoc`: `putRun` one value more, as the handlers' loops meet it.
- `runHint_witnessStack`, `runHint_witnessHeap`: the model's steps in the code's order.
- `popStream_ok`: the pop's success, its stream's entry.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2

open NativeRustcX64 ProverAsm.Runtime
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute

@[expose] public section

section
variable {T : Type} [GPowTable T]

omit [GPowTable T] in
/-- **`putRun` one value more**: the first values, then `v` at `b` plus their count. -/
theorem putRun_snoc (m : Mem T) (b : Nat) (vs : List E) (v : E) :
    putRun m b (vs ++ [v]) = (do let m ← putRun m b vs; m.put (b + vs.length) v) := by
  unfold putRun
  rw [List.zipIdx_append, List.foldlM_append]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldlM_cons, List.foldlM_nil, bind_pure,
    Nat.zero_add]

omit [GPowTable T] in
/-- **`putRun` of the first `j + 1` values.** -/
theorem putRun_take_succ (m : Mem T) (b : Nat) (vs : List E) {j : Nat} (hj : j < vs.length) :
    putRun m b (vs.take (j + 1)) = (do let m ← putRun m b (vs.take j); m.put (b + j) vs[j]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, putRun_snoc,
    List.length_take, Nat.min_eq_left hj.le]

/-- **`WitnessStack`**: the run's check, the stream's pop, then the values put one by one. -/
theorem runHint_witnessStack (m : Mem T) (r : Run) (name : String) (base len sid : Nat) :
    runHint m r (.witnessStack name base len) sid =
      if r.fp + base + len ≤ maxCells then
        match popStream r.streams sid len with
        | .error e => .error e
        | .ok (vs, streams) => (putRun m (r.fp + base) vs).map (·, { r with streams })
      else .error .outOfMemory := by
  simp only [runHint, runAt_eq]
  by_cases h : r.fp + base + len ≤ maxCells
  · simp only [h, ↓reduceIte]
    cases popStream r.streams sid len with
    | error e => rfl
    | ok p =>
      obtain ⟨vs, streams⟩ := p
      show (putRun m (r.fp + base) vs >>= fun x ↦ pure (x, { r with streams })) =
        (putRun m (r.fp + base) vs).map (·, { r with streams })
      cases putRun m (r.fp + base) vs <;> rfl
  · simp only [h, ↓reduceIte]; rfl

/-- **`WitnessHeap`**: the pointer's cell, its exponent (`heap_base`), the run's check, the stream's
pop, then the values put one by one. -/
theorem runHint_witnessHeap (m : Mem T) (r : Run) (name : String) (ptr lo len sid : Nat) :
    runHint m r (.witnessHeap name ptr lo len) sid =
      if r.fp + ptr < maxCells then
        match heapBase m (r.fp + ptr) with
        | .error e => .error e
        | .ok (h, m') =>
          if h + lo + len ≤ maxCells then
            match popStream r.streams sid len with
            | .error e => .error e
            | .ok (vs, streams) => (putRun m' (h + lo) vs).map (·, { r with streams })
          else .error .outOfMemory
      else .error .outOfMemory := by
  simp only [runHint, cellAt_eq, runAt_eq]
  by_cases h1 : r.fp + ptr < maxCells
  · simp only [h1, ↓reduceIte, okB]
    cases heapBase m (r.fp + ptr) with
    | error e => rfl
    | ok q =>
      obtain ⟨h, m'⟩ := q
      simp only [okB]
      by_cases h2 : h + lo + len ≤ maxCells
      · simp only [h2, ↓reduceIte, okB]
        cases popStream r.streams sid len with
        | error e => rfl
        | ok p =>
          obtain ⟨vs, streams⟩ := p
          show (putRun m' (h + lo) vs >>= fun x ↦ pure (x, { r with streams })) =
            (putRun m' (h + lo) vs).map (·, { r with streams })
          cases putRun m' (h + lo) vs <;> rfl
      · simp only [h2, ↓reduceIte]; rfl
  · simp only [h1, ↓reduceIte]; rfl

end

/-- **`popStream`'s success**: stream `sid` has entries, an entry at its cursor of `len` values,
and the streams after are the stream's cursor one more. -/
theorem popStream_ok {streams : Array Stream} {sid len : Nat} {vs : List E}
    {streams' : Array Stream} (h : popStream streams sid len = .ok (vs, streams')) :
    ∃ (st : Stream) (es : Array (List E)), streams[sid]? = some st ∧ st.entries = some es ∧
      es[st.next]? = some vs ∧ vs.length = len ∧
      streams' = streams.set! sid { st with next := st.next + 1 } := by
  unfold popStream Stream.pop at h
  split at h
  · cases h
  next st hs =>
    split at h
    · cases h
    next es he =>
      split at h
      · cases h
      next e hv =>
        split at h
        · cases h
        next hl =>
          cases h
          exact ⟨st, es, hs, he, hv, not_not.mp hl, rfl⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E2
