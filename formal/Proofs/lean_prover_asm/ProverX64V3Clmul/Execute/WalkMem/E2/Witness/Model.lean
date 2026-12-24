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
- `PopFailOk`: **the open step** (user DECISION 7 pending): `Stream::pop`'s failure paths build a
  `Fault::Witness` message through `alloc::fmt::format`, whose contract is undecided. A handler's
  run from its pop's precondition (directive `i0`), the loop in a state `s1` the entry's but its
  `Mem`, with `popStream` failing, reaches `HintPost`. The handlers take it as a hypothesis, one per
  hint; nothing else of their failure paths is assumed.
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

/-! ## The open step -/

/-- A witness hint's length (`len`). -/
def witLen : RHint → Nat
  | .witnessStack _ _ len => len
  | .witnessHeap _ _ _ len => len
  | _ => 0

/-- **The pop's failure, an open step** (user DECISION 7 pending): from hint `t`'s entry in
`HintPre`, at its pop's precondition (directive `i0`, RSP `R`) with the loop at a state `s1` (a step
from the entry, the locals kept, the run, the Keccak steps and the steps handed kept; RBX the
stream, R14 the hint as at the entry), the stream failing to pop (`popStream`) and so the hint
(`runHint`), the machine reaches `HintPost`. -/
def PopFailOk [Host] (K : MemWalkKit) (rt : Runtime) (S : Nat) (t i0 : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s L i n hp sp h sid m, c.K = K → c.rt = rt →
    c.S = S → hintTag h = t → HintPre c s L i n hp sp h sid m →
    ∀ (s1 : LS) (st : MachineState) (f : Fault), st.pc = Host.addrOf (k + i0) →
      On c s1 L st.data → Step c s s1 [] m st.data → KeepsLocals c true m st.data →
      s1.r = s.r → s1.ks = s.ks → s1.es = s.es →
      reg st.data .rbx = reg m .rbx → reg st.data .r14 = reg m .r14 →
      popStream s.r.streams sid (witLen h) = .error f → runHint s.mem s.r h sid = .error f →
      Eventually (step1 Host.exe) (HintPost c k s L h sid m) st

end

end ProverX64V3Clmul.Execute.WalkMem.E2
