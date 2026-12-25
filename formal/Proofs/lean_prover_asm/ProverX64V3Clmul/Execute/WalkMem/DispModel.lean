module

public import ProverX64V3Clmul.Execute.WalkMem.Run
public import ProverAsm.Model.Segments.SerialInv
public import ProverAsm.Model.Execute.EmitCount

/-!
# `walk::<Mem>`'s dispatch: the model

The hints of a pc touch neither the access counts nor the bytecode counts (`fold_counts`) and
keep nothing past `used` (`fold_clean`), so the counts in range at the loop's head (`CountsOk`)
are in range at the dispatch. The dispatch then
covers `max(pc + 2, fp)` in the g-power table (`gGrow`, which `GPow::extend` does when the stride
is not covered, `gGrow_of_covered` when it is) and counts the pc (`opFrom`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Model.Execute
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

variable {T : Type} [GPowTable T]

@[simp] theorem counts_gNote (m : Mem T) (k : Nat) : (m.gNote k).counts = m.counts := rfl

@[simp] theorem counts_gGrow (m : Mem T) (k : Nat) : (m.gGrow k).counts = m.counts := rfl

omit [GPowTable T] in
theorem okP_counts_put (m : Mem T) (c : Nat) (v : E) :
    OkP (fun m' : Mem T ↦ m'.counts = m.counts) (m.put c v) :=
  fun _ h ↦ (Mem.sameCounts_put h).2

omit [GPowTable T] in
theorem okP_counts_putFold {ι : Type} (p : ι → Nat) (q : ι → E) :
    ∀ (l : List ι) (m : Mem T), OkP (fun m' : Mem T ↦ m'.counts = m.counts)
      (l.foldlM (fun m x ↦ m.put (p x) (q x)) m)
  | [], _ => okP_pure rfl
  | x :: l, m => by
    simp only [List.foldlM_cons]
    exact okP_bind (okP_counts_put m _ _) fun m' h ↦
      (okP_counts_putFold p q l m').mono fun _ h' ↦ h'.trans h

omit [GPowTable T] in
theorem okP_counts_putRun (m : Mem T) (b : Nat) (vs : List E) :
    OkP (fun m' : Mem T ↦ m'.counts = m.counts) (putRun m b vs) := by
  unfold putRun
  exact okP_counts_putFold (fun x : E × Nat ↦ b + x.2) (fun x ↦ x.1) _ m

omit [GPowTable T] in
theorem okP_counts_putEach (m : Mem T) (b n : Nat) (f : Nat → E) :
    OkP (fun m' : Mem T ↦ m'.counts = m.counts) (putEach m b n f) := by
  unfold putEach
  exact okP_counts_putFold (fun j ↦ b + j) f _ m

theorem okP_counts_gLogOr (m : Mem T) (x : K) (b : Nat) (f : Fault) :
    OkP (fun y : Nat × Mem T ↦ y.2.counts = m.counts) (m.gLogOr x b f) := by
  unfold Mem.gLogOr Mem.gLogBelow
  generalize GPowTable.logBelow m.g x b = q
  obtain ⟨k, t⟩ := q
  cases k
  · exact okP_throw _
  · exact okP_pure rfl

theorem okP_counts_heapBase (m : Mem T) (c : Nat) :
    OkP (fun y : Nat × Mem T ↦ y.2.counts = m.counts) (heapBase m c) := by
  unfold heapBase
  exact okP_bind (okP_any _) fun _ _ ↦ okP_counts_gLogOr m _ _ _

theorem okP_counts_bitsBase (m : Mem T) (fp : Nat) (d : Exec.BitsDest) (len : Nat) :
    OkP (fun y : Nat × Mem T ↦ y.2.counts = m.counts) (bitsBase m fp d len) := by
  unfold bitsBase
  cases d with
  | stack base => exact okP_bind (okP_any _) fun _ _ ↦ okP_pure rfl
  | heap ptr =>
    refine okP_bind (okP_any _) fun c _ ↦ okP_bind (okP_counts_heapBase m c) ?_
    rintro ⟨b, m'⟩ h
    exact okP_bind (okP_any _) fun _ _ ↦ okP_pure h

theorem okP_counts_allocate (m : Mem T) (r : Run) (ptr size : Nat) :
    OkP (fun y : Mem T × Run ↦ y.1.counts = m.counts ∧ y.2.bytecodeCount = r.bytecodeCount)
      (allocate m r ptr size) := by
  unfold allocate
  refine okP_bind (okP_any _) fun c _ ↦ ?_
  intro y hy
  unfold runAt at hy
  dsimp only at hy
  split at hy
  · simp only [pure_bind] at hy
    revert hy
    generalize hp : Mem.put _ c _ = e
    cases e with
    | error => rintro ⟨⟩
    | ok m' =>
      rintro ⟨⟩
      refine ⟨?_, rfl⟩
      rw [(Mem.sameCounts_put hp).2]
      split <;> simp [Mem.counts_ensure]
  · cases hy

/-- **A hint keeps the highest access count and the bytecode counts.** -/
theorem runHint_counts {m : Mem T} {r : Run} {h : RHint} {sid : Nat} {m' : Mem T} {r' : Run}
    (hr : runHint m r h sid = .ok (m', r')) :
    m'.counts = m.counts ∧ r'.bytecodeCount = r.bytecodeCount := by
  revert hr
  suffices OkP (fun y : Mem T × Run ↦ y.1.counts = m.counts ∧ y.2.bytecodeCount = r.bytecodeCount)
      (runHint m r h sid) from this (m', r')
  cases h <;> simp only [runHint] <;>
    repeat' (first
      | exact okP_throw _
      | exact (okP_counts_allocate _ _ _ _).mono fun y ⟨h1, h2⟩ ↦ ⟨by simp_all, h2⟩
      | refine okP_bind (okP_counts_put _ _ _) fun _ _ ↦ ?_
      | refine okP_bind (okP_counts_putRun _ _ _) fun _ _ ↦ ?_
      | refine okP_bind (okP_counts_putEach _ _ _ _) fun _ _ ↦ ?_
      | refine okP_bind (okP_counts_gLogOr _ _ _ _) fun ⟨_, _⟩ _ ↦ ?_
      | refine okP_bind (okP_counts_heapBase _ _) fun ⟨_, _⟩ _ ↦ ?_
      | refine okP_bind (okP_counts_bitsBase _ _ _ _) fun ⟨_, _⟩ _ ↦ ?_
      | refine okP_bind (okP_any _) fun ⟨_, _⟩ _ ↦ ?_
      | refine okP_bind (okP_any _) fun _ _ ↦ ?_
      | (refine okP_pure ?_; simp_all)
      | split)

/-- **The hints of a pc keep the counts**: each cell's, the highest, the bytecode counts. -/
theorem fold_counts : ∀ {hs : List (RHint × Nat)} {m m' : Mem T} {r r' : Run},
    hs.foldlM hintStep (m, r) = .ok (m', r') →
      m'.cnt = m.cnt ∧ m'.counts = m.counts ∧ r'.bytecodeCount = r.bytecodeCount
  | [], m, m', r, r', h => by
    simp only [List.foldlM_nil] at h
    cases h
    exact ⟨rfl, rfl, rfl⟩
  | x :: hs, m, m', r, r', h => by
    simp only [List.foldlM_cons] at h
    cases hx : hintStep (m, r) x with
    | error e => rw [hx] at h; cases h
    | ok y =>
      rw [hx] at h
      obtain ⟨m1, r1⟩ := y
      have h1 := runHint_counts (m := m) (r := r) hx
      have h1' := runHint_cnt (m := m) (r := r) hx
      have h2 := fold_counts (hs := hs) h
      exact ⟨h2.1.trans h1', h2.2.1.trans h1.1, h2.2.2.trans h1.2⟩

/-- **The hints of a pc keep nothing past `used`.** -/
theorem fold_clean : ∀ {hs : List (RHint × Nat)} {m m' : Mem T} {r r' : Run}, m.Clean →
    hs.foldlM hintStep (m, r) = .ok (m', r') → m'.Clean
  | [], m, m', r, r', hm, h => by
    simp only [List.foldlM_nil] at h
    cases h
    exact hm
  | x :: hs, m, m', r, r', hm, h => by
    simp only [List.foldlM_cons] at h
    cases hx : hintStep (m, r) x with
    | error e => rw [hx] at h; cases h
    | ok y =>
      rw [hx] at h
      obtain ⟨m1, r1⟩ := y
      exact fold_clean (ProverAsm.Model.Segments.runHint_clean hm hx) h

/-- **The counts in range after the hints**, from the loop's head. -/
theorem CountsOk.fold {hs : List (RHint × Nat)} {m m' : Mem ProverAsm.Model.Hints.GPow} {r r' : Run}
    (h : CountsOk m r) (hf : hs.foldlM hintStep (m, r) = .ok (m', r')) : CountsOk m' r' := by
  obtain ⟨hc, hcc, hcr⟩ := fold_counts hf
  obtain ⟨-, -, hst⟩ := fold_regs hf
  obtain ⟨⟨hle, hn, hb⟩, hcl⟩ := h
  refine ⟨⟨fun k ↦ ?_, by rw [hcc, hst]; exact hn, fun i ↦ by rw [hcr, hst]; exact hb i⟩,
    fold_clean hcl hf⟩
  have := congrFun hc k
  simp only [Mem.cnt] at this
  rw [this, hcc]; exact hle k

/-- `g_grow` of a covered index leaves the table. -/
theorem gGrow_of_covered (m : Mem ProverAsm.Model.Hints.GPow) {k : Nat}
    (hk : k / ProverAsm.Model.Hints.stride < m.g.strides.size) : m.gGrow k = m := by
  show { m with g := ProverAsm.Model.Hints.GPow.growTo m.g k } = m
  rw [ProverAsm.Model.Hints.GPow.growTo, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

end

end ProverX64V3Clmul.Execute.WalkMem
