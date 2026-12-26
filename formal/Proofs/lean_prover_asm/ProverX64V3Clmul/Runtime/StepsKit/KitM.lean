module

public import ProverAsm.Contract.Commit.SinkMachine
public import ProverX64V3Clmul.Runtime.StepsKit.Points
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `CodeSteps` on the pool's machine for a trampoline that calls the sink once a block

The machine's `CodeSteps` (`Runtime/Realize.lean`) for a trampoline that calls the sink once a block, for a job whose claims do
not use their worker's scratch. The ghost state is `Hand.ghost`: the runtime's state, the scratches' lines as at `drain`'s entry, and the block
a worker has in hand. The claims' segments and points are those of `StepsKit` (`tsegs`, `Pt`).

**The count of boundaries.** The model's steps say nothing of a claim's place before its first step. So the kit counts: each
claim's local state gets a number, the boundary it is at, and each segment ends with one more step that adds one (`bump`). The
sink reads it as `psOf`. The model's own run is got back by `ranTo_erase`.
-/

namespace ProverX64V3Clmul.Runtime.StepsKitM

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Contract.Commit.SinkRealized
open ProverX64V3Clmul.Runtime.StepsKit (Pt SinkW Valid posOf posOf_inj segsFrom pos pos_self pos_succ getD_pos getD_call
  flatten_segsFrom length_segsFrom pos_call_lt pos_le length_tsegs tsegs)

@[expose] public section

/-! ## Counting the boundaries -/

section
variable {σ L : Type}

/-- A step that leaves the count alone. -/
def liftN (f : σ × L → σ × L) (x : σ × (L × Nat)) : σ × (L × Nat) :=
  ((f (x.1, x.2.1)).1, (f (x.1, x.2.1)).2, x.2.2)

/-- The step that counts. -/
def tick (x : σ × (L × Nat)) : σ × (L × Nat) := (x.1, x.2.1, x.2.2 + 1)

/-- A segment, with the step that counts at its end. -/
def bump (l : List (σ × L → σ × L)) : List (σ × (L × Nat) → σ × (L × Nat)) := l.map liftN ++ [tick]

/-- The model's state without the counts. -/
def er (s : σ × (Claim → L × Nat)) : σ × (Claim → L) := (s.1, fun c ↦ (s.2 c).1)

theorem er_liftN (c : Claim) (f : σ × L → σ × L) (s : σ × (Claim → L × Nat)) :
    er (liftStep c (liftN f) s) = liftStep c f (er s) := by
  refine Prod.ext rfl (funext fun c' ↦ ?_)
  by_cases h : c' = c <;> simp [er, liftStep, liftN, h]

theorem er_tick (c : Claim) (s : σ × (Claim → L × Nat)) : er (liftStep c tick s) = er s := by
  refine Prod.ext rfl (funext fun c' ↦ ?_)
  by_cases h : c' = c <;> simp [er, liftStep, tick, h]

theorem run_liftN (c : Claim) : ∀ (l : List (σ × L → σ × L)) (s : σ × (Claim → L × Nat)),
    er (runSteps ((l.map liftN).map (liftStep c)) s) = runSteps (l.map (liftStep c)) (er s) ∧
      ∀ c', ((runSteps ((l.map liftN).map (liftStep c)) s).2 c').2 = (s.2 c').2
  | [], _ => ⟨rfl, fun _ ↦ rfl⟩
  | f :: l, s => by
    obtain ⟨h1, h2⟩ := run_liftN c l (liftStep c (liftN f) s)
    refine ⟨h1.trans (by rw [er_liftN]; rfl), fun c' ↦ (h2 c').trans ?_⟩
    by_cases h : c' = c <;> simp [liftStep, liftN, h]

/-- **A segment's run**: the model's, and one more boundary. -/
theorem run_bump (c : Claim) (l : List (σ × L → σ × L)) (s : σ × (Claim → L × Nat)) :
    er (runSteps ((bump l).map (liftStep c)) s) = runSteps (l.map (liftStep c)) (er s) ∧
      ∀ c', ((runSteps ((bump l).map (liftStep c)) s).2 c').2 = if c' = c then (s.2 c).2 + 1 else (s.2 c').2 := by
  obtain ⟨h1, h2⟩ := run_liftN c l s
  have e : runSteps ((bump l).map (liftStep c)) s =
      liftStep c tick (runSteps ((l.map liftN).map (liftStep c)) s) := by
    rw [bump, List.map_append, runSteps_append]; rfl
  rw [e]
  refine ⟨(er_tick c _).trans h1, fun c' ↦ ?_⟩
  by_cases h : c' = c
  · subst h; rw [← h2 c']; simp only [liftStep, tick, ↓reduceIte]
  · rw [← h2 c']; simp only [liftStep, h, ↓reduceIte]

/-- `l'` is `l` with steps added that the model does not see. -/
inductive Er : List (σ × (Claim → L × Nat) → σ × (Claim → L × Nat)) → List (σ × (Claim → L) → σ × (Claim → L)) → Prop
  | nil : Er [] []
  | skip {x l' l} (h : ∀ s, er (x s) = er s) (t : Er l' l) : Er (x :: l') l
  | cons {x y l' l} (h : ∀ s, er (x s) = y (er s)) (t : Er l' l) : Er (x :: l') (y :: l)

theorem Er.run {l' : List (σ × (Claim → L × Nat) → σ × (Claim → L × Nat))} {l} (h : Er l' l) :
    ∀ s, er (runSteps l' s) = runSteps l (er s) := by
  induction h with
  | nil => exact fun _ ↦ rfl
  | skip h _ ih => exact fun s ↦ (ih _).trans (by rw [h])
  | cons h _ ih => exact fun s ↦ (ih _).trans (by rw [h]; rfl)

theorem Er.append {a' b' : List (σ × (Claim → L × Nat) → σ × (Claim → L × Nat))} {a b} (h : Er a' a) (h' : Er b' b) :
    Er (a' ++ b') (a ++ b) := by
  induction h with
  | nil => exact h'
  | skip h _ ih => exact .skip h ih
  | cons h _ ih => exact .cons h ih

theorem er_bump (c : Claim) (l : List (σ × L → σ × L)) : Er ((bump l).map (liftStep c)) (l.map (liftStep c)) := by
  have h1 : Er ((l.map liftN).map (liftStep c)) (l.map (liftStep c)) := by
    induction l with
    | nil => exact .nil
    | cons f l ih => exact .cons (er_liftN c f) ih
  have h := h1.append (Er.skip (er_tick c) .nil)
  rw [List.append_nil] at h
  rw [bump, List.map_append]
  exact h

/-- An interleaving of lists with added steps is one of the lists without them, with added steps. -/
theorem er_interleaving {ls' : List (List (σ × (Claim → L × Nat) → σ × (Claim → L × Nat)))} {ι'}
    (h : Interleaving ls' ι') : ∀ {ls : List (List (σ × (Claim → L) → σ × (Claim → L)))}, ls'.length = ls.length →
      (∀ (i : Nat) (h1 : i < ls'.length) (h2 : i < ls.length), Er ls'[i] ls[i]) → ∃ ι, Interleaving ls ι ∧ Er ι' ι := by
  induction h with
  | @nil ls' h =>
    intro ls hn hf
    refine ⟨[], .nil fun l hl ↦ ?_, .nil⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have he := hf i (hn ▸ hi) hi
    rw [h _ (List.getElem_mem _)] at he
    generalize ls[i] = l at he
    cases he; rfl
  | @step ls' ι' i x rest hi _ ih =>
    intro ls hn hf
    obtain ⟨hlt, hx⟩ := List.getElem?_eq_some_iff.mp hi
    have hlt' : i < ls.length := hn ▸ hlt
    have he := hf i hlt hlt'
    rw [hx] at he
    have hset : ∀ {r}, Er rest r → ∀ (j : Nat) (h1 : j < (ls'.set i rest).length) (h2 : j < (ls.set i r).length),
        Er (ls'.set i rest)[j] (ls.set i r)[j] := fun {r} hr j h1 h2 ↦ by
      rw [List.getElem_set, List.getElem_set]
      by_cases hj : i = j
      · rw [ite_eq_left hj, ite_eq_left hj]; exact hr
      · rw [ite_eq_right hj, ite_eq_right hj]; exact hf j _ _
    have hl : ∀ r, (ls'.set i rest).length = (ls.set i r).length := fun r ↦ by simp [hn]
    generalize hy : ls[i] = l at he
    cases he with
    | skip h t =>
      obtain ⟨ι, h1, h2⟩ := ih (hl _) (hset t)
      rw [← hy, List.set_getElem_self] at h1
      exact ⟨ι, h1, .skip h h2⟩
    | @cons _ y _ r h t =>
      obtain ⟨ι, h1, h2⟩ := ih (hl _) (hset t)
      exact ⟨y :: ι, .step i (by rw [List.getElem?_eq_getElem hlt', hy]) h1, .cons h h2⟩

end

/-- **The model's run without the counts.** -/
theorem ranTo_erase {Loc : Type} {T : Nat} {segs : Claim → List (List (DataMem × Loc → DataMem × Loc))} {l0 : Claim → Loc}
    {d : DataMem} {cs : List Claim} {s : DataMem × (Claim → Loc × Nat)}
    (h : RanTo T (fun c ↦ ((segs c).map bump).flatten) (fun c ↦ (l0 c, 0)) d cs s) :
    RanTo T (fun c ↦ (segs c).flatten) l0 d cs (er s) := by
  obtain ⟨ι', hi, rfl⟩ := h
  have hc : ∀ c : Claim, Er (((segs c).map bump).flatten.map (liftStep c)) ((segs c).flatten.map (liftStep c)) := fun c ↦ by
    induction segs c with
    | nil => exact .nil
    | cons l ls ih =>
      rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, List.map_append]
      exact (er_bump c l).append ih
  have hw : ∀ cs' : List Claim, Er (cs'.flatMap fun c ↦ ((segs c).map bump).flatten.map (liftStep c))
      (cs'.flatMap fun c ↦ (segs c).flatten.map (liftStep c)) := fun cs' ↦ by
    induction cs' with
    | nil => exact .nil
    | cons c cs' ih => rw [List.flatMap_cons, List.flatMap_cons]; exact (hc c).append ih
  obtain ⟨ι, h1, h2⟩ := er_interleaving hi (ls := workerSteps (fun c ↦ (segs c).flatten) T cs)
    (by simp [workerSteps]) fun i h1 h2 ↦ by
      simp only [workerSteps, List.getElem_map]
      exact hw _
  exact ⟨ι, h1, h2.run _⟩

/-- Larger sets take every step. -/
theorem runStepIn_mono3 [Kraken.Labels] {exe : Executable} {rt : Runtime} {Rd Wr Rd' Wr' : BitVec 64 → Prop}
    (hRd : ∀ q, Rd q → Rd' q) (hWr : ∀ q, Wr q → Wr' q) {st : MachineState} {post : MachineState → Prop}
    (h : RunStepIn exe rt Rd Wr st post) : RunStepIn exe rt Rd' Wr' st post := by
  rcases h with h | ⟨S, h0, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, h0, h1, h2, h3, h4, h5, h6⟩ |
    ⟨S, h0, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, h0, h1, h2, h3, h4, h5, h6⟩
  · exact .inl (ProverAsm.Runtime.allIn_mono hRd hWr (fun _ h ↦ h) _ h)
  · exact .inr (.inl ⟨S, h0, h1, h2, h3, h4, fun q hq ↦ hRd q (h5 q hq), fun q hq ↦ hWr q (h6 q hq), h7⟩)
  · exact .inr (.inr (.inl ⟨S, h0, h1, h2, h3, fun q hq ↦ hRd q (h4 q hq), fun q hq ↦ hWr q (h5 q hq), h6⟩))
  · exact .inr (.inr (.inr (.inl ⟨S, h0, h1, h2, h3, h4, fun q hq ↦ hRd q (h5 q hq), fun q hq ↦ hWr q (h6 q hq), h7⟩)))
  · exact .inr (.inr (.inr (.inr ⟨S, h0, h1, h2, h3, fun q hq ↦ hRd q (h4 q hq), fun q hq ↦ hWr q (h5 q hq), h6⟩)))

/-- Larger sets take every call of the C library that uses its memory. -/
theorem rtCallIn_sets [Kraken.Labels] {rt : Runtime} {tb : BitVec 64} {Rd Wr Rd' Wr' : BitVec 64 → Prop}
    (hRd : ∀ q, Rd q → Rd' q) (hWr : ∀ q, Wr q → Wr' q) {st : MachineState} {P : MachineState → Prop}
    (h : RtCallIn rt tb Rd Wr st P) : RtCallIn rt tb Rd' Wr' st P := by
  rcases h with ⟨S, σ, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ | ⟨S, σ, h1, h2, h3, h4, h5, h⟩ |
    ⟨S, σ, h1, h2, h3, h4, h5, h6, h⟩ | ⟨S, σ, h1, h2, h3, h4, h5, h6, h⟩ | ⟨S, σ, h1, h2, h3, h4, h5, h6, h⟩
  · exact .inl ⟨S, σ, h1, h2, h3, h4, h5, h6, fun q hq ↦ hRd q (h7 q hq), fun q hq ↦ hWr q (h8 q hq), h⟩
  · exact .inr (.inl ⟨S, σ, h1, h2, h3, h4, fun q hq ↦ ⟨hRd q (h5 q hq).1, hWr q (h5 q hq).2⟩, h⟩)
  · exact .inr (.inr (.inl ⟨S, σ, h1, h2, h3, h4, fun q hq ↦ ⟨hRd q (h5 q hq).1, hWr q (h5 q hq).2⟩,
      fun q hq ↦ hWr q (h6 q hq), h⟩))
  · exact .inr (.inr (.inr (.inl ⟨S, σ, h1, h2, h3, h4, h5, fun q hq ↦ ⟨hRd q (h6 q hq).1, hWr q (h6 q hq).2⟩, h⟩)))
  · exact .inr (.inr (.inr (.inr ⟨S, σ, h1, h2, h3, h4, h5, fun q hq ↦ ⟨hRd q (h6 q hq).1, hWr q (h6 q hq).2⟩, h⟩)))

/-- Larger sets take every end of a segment. -/
theorem segEnd_sets [Kraken.Labels] {exe : Executable} {rt : Runtime} {tb : BitVec 64} {on : Option OnceRun}
    {Rd Wr Rd' Wr' oR oW held Sh : BitVec 64 → Prop} (hRd : ∀ q, Rd q → Rd' q) (hWr : ∀ q, Wr q → Wr' q)
    {st : MachineState} {G : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop}
    (h : SegEnd exe rt tb on Rd Wr oR oW held Sh st G) : SegEnd exe rt tb on Rd' Wr' oR oW held Sh st G := by
  rcases h with h | ⟨a, ha, hq, hat, h⟩ | ⟨S, σ, n, hb, h1, h2, h3, h4, h5⟩ |
    ⟨S, σ, n, hb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ | h | ⟨h1, h2, h3, S, σ, f, h4, h5, h6, h7, h8, h⟩ |
    ⟨o, h1, h2, h3, k1, k2, k3, k4, k5, k6, k7, k8, h⟩ | ⟨h2, S, σ, f, h4, h5, h6, h7, h8, h⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨a, ha, hq, hat, h.imp_right fun h ↦
      allIn_mono (fun q hq ↦ hq.imp_left (hRd q)) hWr (fun _ h ↦ h) _ h⟩)
  · exact .inr (.inr (.inl ⟨S, σ, n, hb, h1, h2, h3, fun q hq ↦ ⟨hRd q (h4 q hq).1, hWr q (h4 q hq).2⟩, h5⟩))
  · exact .inr (.inr (.inr (.inl ⟨S, σ, n, hb, h1, h2, h3, h4, h5, h6, h7, h8,
      fun q hq ↦ ⟨hRd q (h9 q hq).1, hWr q (h9 q hq).2⟩, h10⟩)))
  · exact .inr (.inr (.inr (.inr (.inl (rtCallIn_sets hRd hWr h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨h1, h2, h3, S, σ, f, h4, h5, h6, fun q hq ↦ hRd q (h7 q hq),
      fun q hq ↦ hWr q (h8 q hq), h⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨o, h1, h2, h3, k1, k2, k3, k4, k5, k6, fun q hq ↦ hRd q (k7 q hq),
      fun q hq ↦ hWr q (k8 q hq), h⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h2, S, σ, f, h4, h5, h6, fun q hq ↦ hRd q (h7 q hq),
      fun q hq ↦ hWr q (h8 q hq), h⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))

/-! ## The hypotheses -/

/-- **The sink's realization of its claims' steps** (`SinkCodeStepsAt`'s witnesses). -/
structure SinkM (Loc : Type) where
  bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc)
  Rep : DataMem → Hand → DataMem × (Claim → Loc) → (Claim → Nat → Nat → Prop) → Prop
  Bl : Claim → Nat → Loc → Prop
  Rd : Claim → Nat → MachineData → Nat → List (BitVec 64 × Nat) → DataMem × (Claim → Loc) → BitVec 64 → Prop
  Wr : Claim → Nat → MachineData → Nat → List (BitVec 64 × Nat) → DataMem × (Claim → Loc) → BitVec 64 → Prop
  segs : Claim → Nat → List (List (DataMem × Loc → DataMem × Loc))
  At : Claim → Nat → MachineData → Nat → Hand → Option OnceRun → MachineState → DataMem × (Claim → Loc) → Prop
  /-- The atomic words, in a memory. -/
  L : DataMem → List (BitVec 64 × Nat)
  /-- The `Once` word. -/
  wd : BitVec 64

/-- **The trampoline's own code**, as `StepsKit.Own`, with the runtime's state and the hands. -/
structure OwnM (Loc : Type) where
  E : DataMem → Hand → DataMem × (Claim → Loc) → Prop
  Mid : Claim → MachineData → Nat → Hand → MachineState → DataMem × (Claim → Loc) → Prop
  Call : Claim → MachineData → Nat → MachineData → Prop
  Kf : Claim → MachineData → Nat → MachineData → DataMem → DataMem × (Claim → Loc) → Prop
  Rd : Claim → MachineData → Nat → BitVec 64 → Prop
  Wr : Claim → MachineData → Nat → BitVec 64 → Prop
  Priv : Claim → MachineData → BitVec 64 → Prop

section
variable {Loc : Type}

/-- The sink's segments as `StepsKit` takes them. -/
def SinkM.w0 (w : SinkM Loc) : SinkW Loc :=
  ⟨w.bsteps, fun _ _ ↦ True, w.Bl, fun _ _ _ _ _ _ _ ↦ False, fun _ _ _ _ _ _ _ ↦ False, w.segs,
    fun _ _ _ _ _ _ _ ↦ True⟩

variable (D : Disp) (w : SinkM Loc) (o : OwnM Loc)

/-- **Where the claims are**, by their counts: claim `c` is at boundary `b` of block `i`'s call. -/
def psOf (s : DataMem × (Claim → Loc × Nat)) (c : Claim) (i b : Nat) : Prop :=
  Valid w.w0 c (.call i b) ∧ (s.2 c).2 = posOf w.w0 c (.call i b)

/-- The representation: the sink's, and the envelope. -/
def RepM (M : DataMem) (θ : Hand) (s : DataMem × (Claim → Loc × Nat)) : Prop :=
  w.Rep M θ (er s) (psOf w s) ∧ o.E M θ (er s)

/-- The machine at a point. -/
def AtP (c : Claim) (m0 : MachineData) : Pt → Hand → Option OnceRun → MachineState →
    DataMem × (Claim → Loc × Nat) → Prop
  | .own i, θ, on, st, s => (on = none ∧ θ.ext c.worker = []) ∧ o.Mid c m0 i θ st (er s) ∧ w.Bl c i ((er s).2 c) ∧
      RepM w o st.data.dmem θ s
  | .call i b, θ, on, st, s => ∃ m1, o.Call c m0 i m1 ∧ w.At c i m1 b θ on st (er s) ∧
      o.Kf c m0 i m1 st.data.dmem (er s) ∧ RepM w o st.data.dmem θ s
  | .ret, θ, on, st, s => (on = none ∧ θ.ext c.worker = []) ∧ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧ st.data.df = false) ∧
      RepM w o st.data.dmem θ s

/-- The bytes the claim may read at a point. -/
def RdP (c : Claim) (m0 : MachineData) : Pt → List (BitVec 64 × Nat) → DataMem × (Claim → Loc) → BitVec 64 → Prop
  | .own i, _, _, q => o.Rd c m0 i q
  | .call i b, hd, s, q => ∃ m1, o.Call c m0 i m1 ∧ w.Rd c i m1 b hd s q
  | .ret, _, _, _ => False

/-- The bytes the claim may write at a point. -/
def WrP (c : Claim) (m0 : MachineData) : Pt → List (BitVec 64 × Nat) → DataMem × (Claim → Loc) → BitVec 64 → Prop
  | .own i, _, _, q => o.Wr c m0 i q
  | .call i b, hd, s, q => ∃ m1, o.Call c m0 i m1 ∧ w.Wr c i m1 b hd s q
  | .ret, _, _, _ => False

/-- `CodeSteps.At`: at the point of index `p`, which the claim's count names too. -/
def AtM (c : Claim) (m0 : MachineData) (p : Nat) (γ : Ghost) (on : Option OnceRun) (st : MachineState)
    (s : DataMem × (Claim → Loc × Nat)) : Prop :=
  c.worker < D.T ∧ (s.2 c).2 = p ∧
    ∃ θ pt, γ = θ.ghost D.lines ∧ Valid w.w0 c pt ∧ posOf w.w0 c pt = p ∧ AtP w o c m0 pt θ on st s

/-- `CodeSteps.Rd`. -/
def RdM (c : Claim) (m0 : MachineData) (p : Nat) (γ : Ghost) (s : DataMem × (Claim → Loc × Nat)) (q : BitVec 64) :
    Prop :=
  ∃ hd pt, γ.tok c.worker = lineTok (D.lines c.worker) ++ hd ∧ Valid w.w0 c pt ∧ posOf w.w0 c pt = p ∧
    RdP w o c m0 pt hd (er s) q

/-- `CodeSteps.Wr`. -/
def WrM (c : Claim) (m0 : MachineData) (p : Nat) (γ : Ghost) (s : DataMem × (Claim → Loc × Nat)) (q : BitVec 64) :
    Prop :=
  ∃ hd pt, γ.tok c.worker = lineTok (D.lines c.worker) ++ hd ∧ Valid w.w0 c pt ∧ posOf w.w0 c pt = p ∧
    WrP w o c m0 pt hd (er s) q

/-- **The bytes that no segment changes once a block was handed out**: the runtime's, the hands' and the scratches'
lines. -/
def Quiet (D : Disp) (w : SinkM Loc) (γ : Ghost) (q : BitVec 64) : Prop :=
  (⟨γ.rt, none⟩ : Hand).Al D.σ D.mem w.wd ∧ (γ.rt.own q ∨ ∃ v < D.T, InWords (γ.tok v) q)

/-- **What another claim's segment tells a waiting claim** about memory and the runtime. -/
def MovedM (D : Disp) (w : SinkM Loc) (o : OwnM Loc) (c c' : Claim) (m0 : MachineData) (θ θ' : Hand) (M M' : DataMem) : Prop :=
  GhostStep c'.worker (θ.ghost D.lines) (θ'.ghost D.lines) M M' ∧
    ∀ q, D.Local q ∨ o.Priv c m0 q ∨ Quiet D w (θ.ghost D.lines) q → M'.get? q = M.get? q

/-- A shared byte (`SegEnd`'s `Sh`). -/
def ShM [Kraken.Labels] (θ : Hand) (M : DataMem) (q : BitVec 64) : Prop :=
  ¬ D.Local q ∧ (M.get? q).isSome ∧ ¬ θ.rt.own q ∧ ¬ D.Barred q ∧ ¬ D.Fixed q

end

section
variable [Host] {Loc : Type}

/-- **The trampoline's hypotheses**, from which `codeSteps` builds `CodeSteps`. -/
structure TrampM (D : Disp) (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
    (Inv : DataMem → Prop) (Ready : Claim → DataMem → Prop) (Post : Ghost → DataMem → Prop) (w : SinkM Loc)
    (o : OwnM Loc) : Prop where
  init : w.Rep D.mem ⟨D.σ, none⟩ (D.mem, l0) (fun _ _ _ ↦ False) ∧ o.E D.mem ⟨D.σ, none⟩ (D.mem, l0)
  entry : ∀ M θ s ps ps', w.Rep M θ s ps → (∀ c i b, 0 < b → (ps' c i b ↔ ps c i b)) → w.Rep M θ s ps'
  ok : ∀ M θ s, RepM w o M θ s → RtAt D.rt θ.rt M ∧ (∀ v < D.T, ∀ b ∈ lineTok (D.lines v), b ∈ θ.rt.live) ∧
    (∀ v < D.T, ∀ v' < D.T, v ≠ v' → ∀ b ∈ lineTok (D.lines v), b ∉ lineTok (D.lines v')) ∧
    (∀ q, D.Local q → (M.get? q).isSome ∧ ¬ θ.rt.own q) ∧
    (∀ v < D.T, ScratchAt M (scratchCell (D.tbs v) D.off) (D.lines v)) ∧
    ∀ v b, θ.hold = some (v, b) → b ∈ θ.rt.live ∧ ∀ v' < D.T, b ∉ lineTok (D.lines v')
  view : ∀ M M' θ s, RepM w o M θ s → D.View M M' → RepM w o M' θ s
  split : ∀ c, steps c = (List.range' c.start (c.stop - c.start)).flatMap (w.bsteps c)
  flat : ∀ c i, (w.segs c i).flatten = w.bsteps c i
  bl0 : ∀ c, w.Bl c c.start (l0 c)
  start : ∀ c m0 θ s, ClaimOf D.T D.job.tasks c →
    ClaimPre D.S D.job D.cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) c m0 →
    rspOf m0 = D.stk c.worker → RepM w o m0.dmem θ s → Inv s.1 → Ready c s.1 →
    (er s).2 c = l0 c → o.Mid c m0 c.start θ ⟨m0, D.job.entry⟩ (er s)
  own : ∀ c m0 i θ st s, c.start ≤ i → i ≤ c.stop → AtP w o c m0 (.own i) θ none st s →
    Eventually (RunStepIn Host.exe D.rt (o.Rd c m0 i) (o.Wr c m0 i)) (fun st₁ ↦ D.stop st₁ ∨
      ((∀ q, ¬ D.Local q → st₁.data.dmem.get? q = st.data.dmem.get? q) ∧ RepM w o st₁.data.dmem θ s ∧
        ((i < c.stop ∧ ∃ m1, o.Call c m0 i m1 ∧ w.At c i m1 0 θ none st₁ (er s) ∧
            o.Kf c m0 i m1 st₁.data.dmem (er s)) ∨
          (i = c.stop ∧ st₁.pc = retOf m0 ∧ rspOf st₁.data = rspOf m0 + 8#64 ∧
            (∀ g, calleeSaved g = true → st₁.data.regs.get64 g = m0.regs.get64 g) ∧ st₁.data.df = false)))) st
  call : ∀ c m0 i m1 b θ on st s, c.start ≤ i → i < c.stop → b < (w.segs c i).length → o.Call c m0 i m1 →
    w.At c i m1 b θ on st (er s) → o.Kf c m0 i m1 st.data.dmem (er s) → RepM w o st.data.dmem θ s →
    (∀ i' b', psOf w s c i' b' ↔ i' = i ∧ b' = b) →
    let s' := runSteps (((w.segs c i).getD b []).map (liftStep c)) (er s)
    ∀ oR oW held Sh : BitVec 64 → Prop,
      (∀ q, InWords (w.L st.data.dmem) q → Sh q ∧ ¬ oR q ∧ ¬ oW q) →
      (∀ q, InRange w.wd 4 q → Sh q ∧ ¬ oW q ∧ (¬ θ.Dn D.σ D.mem w.wd → ¬ oR q)) → (∀ a, held a → a = w.wd) →
      (∀ c' i' b', psOf w s c' i' b' → 0 < b' → c' = c ∨ Concurrent c c' ∧ ∃ m0' on' st',
        w.At c' i' m0' b' θ on' st' (er s) ∧ ∀ o, on' = some o → held (reg o.m .rdi)) →
      Eventually (RunStepIn Host.exe D.rt (w.Rd c i m1 b (θ.ext c.worker) (er s)) (w.Wr c i m1 b (θ.ext c.worker) (er s)))
        (fun st₁ ↦ D.stop st₁ ∨ SegEnd Host.exe (D.rt.at θ.rt) (D.tbs c.worker) on (w.Rd c i m1 b (θ.ext c.worker) (er s)) (w.Wr c i m1 b (θ.ext c.worker) (er s))
          oR oW held Sh st₁ fun fr on' st' ↦ (∀ q, ¬ fr q) ∧ ∃ θ', w.At c i m1 (b + 1) θ' on' st' s' ∧
            o.Kf c m0 i m1 st'.data.dmem s' ∧ w.Rep st'.data.dmem θ' s' (stepPs (psOf w s) c i b (w.segs c i).length) ∧
            o.E st'.data.dmem θ' s' ∧ GhostStep c.worker (θ.ghost D.lines) (θ'.ghost D.lines) st.data.dmem st'.data.dmem ∧
            ∀ c' m0' q, ¬ D.Local q → o.Priv c' m0' q ∨ Quiet D w (θ.ghost D.lines) q →
              st'.data.dmem.get? q = st.data.dmem.get? q) st
  ret : ∀ c m0 i m1 θ on st s, c.start ≤ i → i < c.stop → o.Call c m0 i m1 →
    w.At c i m1 (w.segs c i).length θ on st s → o.Kf c m0 i m1 st.data.dmem s → o.E st.data.dmem θ s →
    (on = none ∧ θ.ext c.worker = []) ∧ o.Mid c m0 (i + 1) θ st s ∧ w.Bl c (i + 1) (s.2 c)
  stableOwn : ∀ c c' m0 i θ θ' st s s' M', c.start ≤ i → i ≤ c.stop → AtP w o c m0 (.own i) θ none st s →
    c.worker ≠ c'.worker → OtherSinkSeg D.T D.job.tasks w.segs c (er s) (er s') → RepM w o M' θ' s' →
    MovedM D w o c c' m0 θ θ' st.data.dmem M' → o.Mid c m0 i θ' ⟨{ st.data with dmem := M' }, st.pc⟩ (er s')
  stableCall : ∀ c c' m0 i m1 b θ θ' on st s s' M', c.start ≤ i → i < c.stop → b < (w.segs c i).length →
    o.Call c m0 i m1 → w.At c i m1 b θ on st (er s) → o.Kf c m0 i m1 st.data.dmem (er s) → RepM w o st.data.dmem θ s →
    c.worker ≠ c'.worker → c'.worker < D.T → OtherSinkSeg D.T D.job.tasks w.segs c (er s) (er s') →
    (∀ i' b', psOf w s c i' b' ↔ i' = i ∧ b' = b) →
    OtherSinkMove D.T D.job.tasks w.segs c (er s) (er s') (psOf w s) (psOf w s') → RepM w o M' θ' s' →
    MovedM D w o c c' m0 θ θ' st.data.dmem M' →
    w.At c i m1 b θ' on ⟨{ st.data with dmem := M' }, st.pc⟩ (er s') ∧ o.Kf c m0 i m1 M' (er s')
  openAt : ∀ c i m1 b θ o' st s, w.At c i m1 b θ (some o') st s →
    reg o'.m .rdi = w.wd ∧ ¬ θ.Dn D.σ D.mem w.wd
  keep : ∀ c i m1 b hd s s' q, s'.2 c = s.2 c → (w.Rd c i m1 b hd s q → w.Rd c i m1 b hd s' q) ∧
    (w.Wr c i m1 b hd s q → w.Wr c i m1 b hd s' q)
  foot : ∀ c m0 p θ on st s q, Valid w.w0 c p → AtP w o c m0 p θ on st s →
    RdP w o c m0 p (θ.ext c.worker) (er s) q ∨ WrP w o c m0 p (θ.ext c.worker) (er s) q → (st.data.dmem.get? q).isSome ∧ ¬ θ.rt.own q ∧ ¬ D.Barred q ∧
      (D.Local q → D.Stk c.worker q ∨ InRange (D.idAt c.worker) 8 q) ∧ (WrP w o c m0 p (θ.ext c.worker) (er s) q → ¬ D.Fixed q)
  shar : ∀ c m0 i b θ on st s q, AtP w o c m0 (.call i b) θ on st s →
    InWords (w.L st.data.dmem) q ∨ InRange w.wd 4 q → ShM D θ st.data.dmem q
  excl : ∀ c c' m0 m0' p p' θ on on' st st' s q, Concurrent c c' → Valid w.w0 c p → Valid w.w0 c' p' →
    AtP w o c m0 p θ on st s → AtP w o c' m0' p' θ on' st' s → WrP w o c m0 p (θ.ext c.worker) (er s) q → ¬ D.Local q →
    ¬ RdP w o c' m0' p' (θ.ext c'.worker) (er s) q ∧ ¬ WrP w o c' m0' p' (θ.ext c'.worker) (er s) q
  words : ∀ c c' m0 m0' i b p' θ on on' st st' s q, Concurrent c c' → Valid w.w0 c (.call i b) → Valid w.w0 c' p' →
    AtP w o c m0 (.call i b) θ on st s → AtP w o c' m0' p' θ on' st' s → InWords (w.L st.data.dmem) q →
    ¬ RdP w o c' m0' p' (θ.ext c'.worker) (er s) q ∧ ¬ WrP w o c' m0' p' (θ.ext c'.worker) (er s) q
  once : ∀ c m0 p θ on st s q, Valid w.w0 c p → AtP w o c m0 p θ on st s → InRange w.wd 4 q →
    ¬ WrP w o c m0 p (θ.ext c.worker) (er s) q ∧ (¬ θ.Dn D.σ D.mem w.wd → ¬ RdP w o c m0 p (θ.ext c.worker) (er s) q)
  final : ∀ M θ s ps cs, w.Rep M θ s ps → o.E M θ s → (∀ c i b, ¬ ps c i b) → (∀ w' < D.T, θ.ext w' = []) →
    (∀ q, D.Id q → M.get? q = D.mem.get? q) → Tiles D.T D.first D.job.tasks cs → RanTo D.T steps l0 D.mem cs s →
    Post (θ.ghost D.lines) M

end

/-! ## The kit -/

section
variable [Host] {Loc : Type} {D : Disp} {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc}
  {Inv : DataMem → Prop} {Ready : Claim → DataMem → Prop} {Post : Ghost → DataMem → Prop} {w : SinkM Loc}
  {o : OwnM Loc}

omit [Host] in
theorem rdP_of {c : Claim} {m0 : MachineData} {pt : Pt} {θ : Hand} {s : DataMem × (Claim → Loc × Nat)} {q : BitVec 64}
    (hv : Valid w.w0 c pt) (h : RdM D w o c m0 (posOf w.w0 c pt) (θ.ghost D.lines) s q) :
    RdP w o c m0 pt (θ.ext c.worker) (er s) q := by
  obtain ⟨hd, pt', ht, hv', hp, hr⟩ := h
  obtain rfl : θ.ext c.worker = hd := List.append_cancel_left ht
  rwa [posOf_inj w.w0 hv' hv hp] at hr

omit [Host] in
theorem wrP_of {c : Claim} {m0 : MachineData} {pt : Pt} {θ : Hand} {s : DataMem × (Claim → Loc × Nat)} {q : BitVec 64}
    (hv : Valid w.w0 c pt) (h : WrM D w o c m0 (posOf w.w0 c pt) (θ.ghost D.lines) s q) :
    WrP w o c m0 pt (θ.ext c.worker) (er s) q := by
  obtain ⟨hd, pt', ht, hv', hp, hr⟩ := h
  obtain rfl : θ.ext c.worker = hd := List.append_cancel_left ht
  rwa [posOf_inj w.w0 hv' hv hp] at hr

omit [Host] in
/-- The representation is kept at the point. -/
theorem AtP.rep {c : Claim} {m0 : MachineData} {p : Pt} {θ : Hand} {on : Option OnceRun} {st : MachineState}
    {s : DataMem × (Claim → Loc × Nat)} (h : AtP w o c m0 p θ on st s) : RepM w o st.data.dmem θ s := by
  cases p with
  | own i => exact h.2.2.2
  | call i b => obtain ⟨m1, -, -, -, h⟩ := h; exact h
  | ret => exact h.2.2

omit [Host] in
/-- A claim with its count at boundary `b` of block `i`'s call is there and nowhere else. -/
theorem psOf_iff {s : DataMem × (Claim → Loc × Nat)} {c : Claim} {pt : Pt} (hv : Valid w.w0 c pt)
    (hp : (s.2 c).2 = posOf w.w0 c pt) (i b : Nat) : psOf w s c i b ↔ pt = .call i b :=
  ⟨fun ⟨hv', h⟩ ↦ posOf_inj w.w0 hv hv' (hp.symm.trans h), fun h ↦ by subst h; exact ⟨hv, hp⟩⟩

omit [Host] in
/-- The words of a scratch cell determine its line. -/
theorem scratchAt_unique {d : DataMem} {cell : BitVec 64} {l l' : BitVec 64 × Nat} (h : ScratchAt d cell l)
    (h' : ScratchAt d cell l') : l = l' := by
  refine Prod.ext (BitVec.eq_of_toNat_eq ?_) ?_
  · exact h.2.2.1.2.symm.trans h'.2.2.1.2
  · exact h.2.1.2.symm.trans h'.2.1.2

omit [Host] in
/-- **A worker is at rest when its hand is empty**, and only then. -/
theorem atRest_iff [Host] (h : TrampM D steps l0 Inv Ready Post w o) {M : DataMem} {θ : Hand}
    {s : DataMem × (Claim → Loc × Nat)} (hr : RepM w o M θ s) {v : Nat} (hv : v < D.T) :
    AtRest D.tbs D.off (θ.ghost D.lines) M v ↔ θ.ext v = [] := by
  have hs := (h.ok _ _ _ hr).2.2.2.2.1 v hv
  constructor
  · rintro ⟨line, hl, ht⟩
    obtain rfl := scratchAt_unique hl hs
    exact List.append_cancel_left (as := lineTok (D.lines v)) (ht.trans (List.append_nil _).symm)
  · intro he
    exact ⟨D.lines v, hs, by show lineTok (D.lines v) ++ θ.ext v = _; rw [he, List.append_nil]⟩

omit [Host] in
/-- Another worker's step leaves a hand as it is. -/
theorem ext_of_step {v v' : Nat} (hne : v ≠ v') {θ θ' : Hand} {M M' : DataMem}
    (h : GhostStep v' (θ.ghost D.lines) (θ'.ghost D.lines) M M') : θ'.ext v = θ.ext v :=
  List.append_cancel_left (h.2.1 v hne)

/-- A change of memory in `Local` alone is a ghost step that keeps the runtime's state. -/
theorem ghostStep_local (h : TrampM D steps l0 Inv Ready Post w o) {v : Nat} {θ : Hand} {M M' : DataMem}
    {s' : DataMem × (Claim → Loc × Nat)} (h' : RepM w o M' θ s')
    (hs : ∀ q, ¬ D.Local q → M'.get? q = M.get? q) :
    GhostStep v (θ.ghost D.lines) (θ.ghost D.lines) M M' := by
  refine ⟨fun q _ hq ↦ ?_, fun _ _ ↦ rfl, fun _ hb ↦ .inl hb, fun _ hq ↦ .inl hq, fun _ hb hn ↦ absurd hb hn,
    fun _ hb ↦ .inl hb, fun _ hq ↦ .inl hq, ⟨rfl, rfl⟩⟩
  by_cases hl : D.Local q
  · exact ((h.ok _ _ _ h').2.2.2.1 q hl).1
  · rw [hs q hl]; exact hq

/-- The claim's segments, each with the step that counts. -/
def csegs (w : SinkM Loc) (c : Claim) : List (List (DataMem × (Loc × Nat) → DataMem × (Loc × Nat))) :=
  (tsegs w.w0 c).map bump

omit [Host] in
theorem csegs_getD {c : Claim} {i : Nat} (hi : i < (tsegs w.w0 c).length) :
    (csegs w c).getD i [] = bump ((tsegs w.w0 c).getD i []) := by
  unfold csegs
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

omit [Host] in
/-- A segment of a claim is empty or one of a block's call. -/
theorem tsegs_getD (c : Claim) (i : Nat) : (tsegs w.w0 c).getD i [] = [] ∨ ∃ k b, c.start ≤ k ∧ k < c.stop ∧
    b < (w.segs c k).length ∧ (tsegs w.w0 c).getD i [] = (w.segs c k).getD b [] := by
  by_cases hi : i < (tsegs w.w0 c).length
  · have hm : (tsegs w.w0 c).getD i [] ∈ tsegs w.w0 c := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact List.getElem_mem hi
    generalize (tsegs w.w0 c).getD i [] = x at hm
    unfold tsegs segsFrom at hm
    rcases List.mem_append.1 hm with h | h
    · obtain ⟨k, hk, hx⟩ := List.mem_flatMap.1 h
      rw [List.mem_range'_1] at hk
      rcases List.mem_cons.1 hx with rfl | hx
      · exact .inl rfl
      · obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hx
        refine .inr ⟨k, b, hk.1, by omega, hb, ?_⟩
        rw [List.getD_eq_getElem?_getD]
        exact (congrArg (·.getD []) (List.getElem?_eq_getElem hb)).symm
    · exact .inl (List.mem_singleton.1 h)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    exact .inl rfl

omit [Host] in
/-- Another claim's segment, without the counts, and this claim's local state kept. -/
theorem other_of {T n : Nat} {c c' : Claim} {s s' : DataMem × (Claim → Loc × Nat)} (hw : c.worker ≠ c'.worker)
    (h : OtherSeg T n (csegs w) c c' s s') : OtherSinkSeg T n w.segs c (er s) (er s') ∧ s'.2 c = s.2 c := by
  obtain ⟨h1, h2, i, rfl⟩ := h
  refine ⟨?_, runLift_other (fun e ↦ hw (by rw [e])) _ _⟩
  by_cases hi : i < (tsegs w.w0 c').length
  · rw [csegs_getD hi, (run_bump c' _ s).1]
    rcases tsegs_getD (w := w) c' i with e | ⟨k, b, hk, hk', hb, e⟩
    · rw [e]; exact .inl rfl
    · rw [e]; exact .inr ⟨c', h1, ⟨hw, h2⟩, k, b, hk, hk', hb, rfl⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa [csegs] using hi)]
    exact .inl rfl

omit [Host] in
/-- Another claim's segment from its place, the counts read as places. -/
theorem other_move {T n : Nat} {c c' : Claim} {s : DataMem × (Claim → Loc × Nat)} {pt : Pt} (hc : ClaimOf T n c')
    (hcc : Concurrent c c') (hv : Valid w.w0 c' pt) (hcnt : (s.2 c').2 = posOf w.w0 c' pt)
    (hlt : posOf w.w0 c' pt < (tsegs w.w0 c').length) :
    OtherSinkMove T n w.segs c (er s)
      (er (runSteps (((csegs w c').getD (posOf w.w0 c' pt) []).map (liftStep c')) s)) (psOf w s)
      (psOf w (runSteps (((csegs w c').getD (posOf w.w0 c' pt) []).map (liftStep c')) s)) := by
  rw [csegs_getD hlt]
  obtain ⟨he, hn⟩ := run_bump c' ((tsegs w.w0 c').getD (posOf w.w0 c' pt) []) s
  generalize runSteps ((bump ((tsegs w.w0 c').getD (posOf w.w0 c' pt) [])).map (liftStep c')) s = s' at he hn ⊢
  have hc' : (s'.2 c').2 = posOf w.w0 c' pt + 1 := by rw [hn, ite_eq_left rfl, hcnt]
  have hvr : Valid w.w0 c' .ret := StepsKit.valid_ret hv
  refine ⟨c', hc, hcc, fun c'' hne i b ↦ by unfold psOf; rw [hn, ite_eq_right hne], ?_⟩
  cases pt with
  | own i =>
    have hg : (tsegs w.w0 c').getD (posOf w.w0 c' (.own i)) [] = [] :=
      getD_pos _ hv.1 (by have := hv.1; have := hv.2; omega)
    rw [hg] at he
    refine .inl ⟨he, fun i' b' ⟨hv', h'⟩ ↦ ?_, fun i' b' ⟨hv', h'⟩ ↦ ?_⟩
    · exact Pt.noConfusion (posOf_inj w.w0 hv hv' (hcnt.symm.trans h'))
    · rcases b' with _ | b'
      · rfl
      · rw [hc'] at h'
        have hv'' : Valid w.w0 c' (.call i' b') := ⟨hv'.1, hv'.2.1, Nat.lt_of_succ_lt hv'.2.2⟩
        exact Pt.noConfusion (posOf_inj w.w0 hv hv'' (by simp only [posOf] at h' ⊢; omega))
  | call i b =>
    have hg : (tsegs w.w0 c').getD (posOf w.w0 c' (.call i b)) [] = (w.segs c' i).getD b [] :=
      getD_call _ hv.1 (by have := hv.1; have := hv.2.1; omega) hv.2.2
    rw [hg] at he
    refine .inr ⟨i, b, hv.1, hv.2.1, hv.2.2, fun i' b' ↦ ⟨fun ⟨hv', h'⟩ ↦ ?_, ?_⟩, he, fun i' b' ↦ ⟨fun ⟨hv', h'⟩ ↦ ?_, ?_⟩⟩
    · have := posOf_inj w.w0 hv hv' (hcnt.symm.trans h')
      injection this with h1 h2
      exact ⟨h1.symm, h2.symm⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨hv, hcnt⟩
    · rw [hc'] at h'
      rcases b' with _ | b'
      · have hv'' : Valid w.w0 c' (.own i') := ⟨hv'.1, Nat.le_of_lt hv'.2.1⟩
        exact Pt.noConfusion (posOf_inj w.w0 hv hv'' (by simp only [posOf] at h' ⊢; omega))
      · have hv'' : Valid w.w0 c' (.call i' b') := ⟨hv'.1, hv'.2.1, Nat.lt_of_succ_lt hv'.2.2⟩
        have := posOf_inj w.w0 hv hv'' (by simp only [posOf] at h' ⊢; omega)
        injection this with h1 h2
        subst h1; subst h2
        exact ⟨rfl, rfl, hv'.2.2⟩
    · rintro ⟨rfl, rfl, h3⟩
      exact ⟨⟨hv.1, hv.2.1, h3⟩, by rw [hc']; simp only [posOf]; omega⟩
  | ret =>
    rw [length_tsegs w.w0 c' hvr] at hlt
    exact absurd hlt (Nat.lt_irrefl _)

/-- **The kit on the pool's machine.** -/
theorem TrampM.codeSteps (h : TrampM D steps l0 Inv Ready Post w o) :
    CodeSteps D False (fun c ↦ (csegs w c).flatten) (fun c ↦ (l0 c, 0)) Inv Ready Post
      (fun M γ s ↦ ∃ θ, γ = θ.ghost D.lines ∧ RepM w o M θ s) (fun c m0 γ q ↦ o.Priv c m0 q ∨ Quiet D w γ q)
      (RdM D w o) (WrM D w o) (csegs w) (AtM D w o) (fun _ _ _ ↦ False)
      (fun c _ _ s ↦ (s.2 c).2 = (tsegs w.w0 c).length) := by
  have hlen : ∀ c, (csegs w c).length = (tsegs w.w0 c).length := fun c ↦ by simp [csegs]
  have hopen : ∀ {c : Claim} {m0 : MachineData} {i : Nat} {θ : Hand} {o' : OnceRun} {st : MachineState}
      {s : DataMem × (Claim → Loc × Nat)}, AtM D w o c m0 i (θ.ghost D.lines) (some o') st s →
      reg o'.m .rdi = w.wd ∧ ¬ θ.Dn D.σ D.mem w.wd := by
    rintro c m0 i θ o' st s ⟨-, -, θ', pt, e, -, -, ha⟩
    obtain rfl := Hand.ghost_inj e
    cases pt with
    | own i => cases ha.1.1
    | call i b => obtain ⟨m1, -, hat, -⟩ := ha; exact h.openAt _ _ _ _ _ _ _ _ hat
    | ret => cases ha.1.1
  constructor
  case init =>
    refine ⟨⟨D.σ, none⟩, ?_, h.entry _ _ _ _ _ h.init.1 fun c i b _ ↦ ⟨fun ⟨hv, hp⟩ ↦ ?_, False.elim⟩, h.init.2⟩
    · simp only [Hand.ghost, Hand.ext, List.append_nil]
    · simp only [posOf] at hp; omega
  case ghost =>
    rintro M γ s ⟨θ, rfl, hr⟩
    obtain ⟨h1, h2, h3, h4, -, h5⟩ := h.ok _ _ _ hr
    refine ⟨⟨h1, fun v hv b hb ↦ ?_, fun v hv v' hv' hne b hb hb' ↦ ?_, fun _ hq ↦ hq.elim⟩, fun q hq ↦ (h4 q hq).1⟩
    · exact (List.mem_append.mp hb).elim (h2 v hv b) fun hb ↦ (h5 _ _ (Hand.mem_ext.mp hb)).1
    · rcases List.mem_append.mp hb with hb | hb <;> rcases List.mem_append.mp hb' with hb' | hb'
      · exact h3 v hv v' hv' hne b hb hb'
      · exact (h5 _ _ (Hand.mem_ext.mp hb')).2 v hv hb
      · exact (h5 _ _ (Hand.mem_ext.mp hb)).2 v' hv' hb'
      · have := (Hand.mem_ext.mp hb).symm.trans (Hand.mem_ext.mp hb')
        exact hne (congrArg Prod.fst (Option.some.inj this))
  case pool =>
    rintro M M' γ s ⟨θ, rfl, hr⟩ hv
    have hr' := h.view _ _ _ _ hr hv
    exact ⟨⟨θ, rfl, hr'⟩, fun v hvT ha ↦ (atRest_iff h hr' hvT).mpr ((atRest_iff h hr hvT).mp ha)⟩
  case flat => exact fun _ ↦ rfl
  case start =>
    rintro c m0 γ s hc - hcp hstk - ⟨θ, rfl, hr⟩ har hl hinv hrdy -
    have hl1 : (er s).2 c = l0 c := congrArg Prod.fst hl
    have hz : posOf w.w0 c (.own c.start) = 0 := pos_self _ _
    exact ⟨hc.2.2, congrArg Prod.snd hl, θ, .own c.start, rfl, ⟨Nat.le_refl _, Nat.le_of_lt hc.1⟩, hz,
      ⟨rfl, (atRest_iff h hr hc.2.2).mp har⟩, h.start c m0 θ s hc hcp hstk hr hinv hrdy hl1,
      by rw [hl1]; exact h.bl0 c, hr⟩
  case rep =>
    rintro c m0 p γ on st s ⟨-, -, θ, pt, rfl, -, -, ha⟩
    exact ⟨θ, rfl, ha.rep⟩
  case foot =>
    rintro c m0 p γ on st s q ⟨-, -, θ, pt, rfl, hv, rfl, ha⟩ hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.foot c m0 pt θ on st s q hv ha (hq.imp (rdP_of hv) (wrP_of hv))
    exact ⟨h1, h2, id, h3, h4, fun hw ↦ h5 (wrP_of hv hw)⟩
  case held =>
    rintro c c' m0 m0' i i' γ o' on st st' s q - hA ⟨-, -, θ, pt, rfl, hv, rfl, ha⟩ hq
    rw [(hopen hA).1] at hq
    have hn := h.once _ _ _ _ _ _ _ _ hv ha hq
    exact ⟨fun hr ↦ hn.2 (hopen hA).2 (rdP_of hv hr), fun hr ↦ hn.1 (wrP_of hv hr)⟩
  case seg =>
    rintro c m0 p γ on st s held hp ⟨hwT, hcnt, θ, pt, rfl, hv, rfl, ha⟩ hheld hrun
    rw [hlen] at hp
    have hr := ha.rep
    dsimp only
    rw [csegs_getD hp]
    -- the state after the segment
    obtain ⟨he, hn⟩ := run_bump c ((tsegs w.w0 c).getD (posOf w.w0 c pt) []) s
    generalize runSteps ((bump ((tsegs w.w0 c).getD (posOf w.w0 c pt) [])).map (liftStep c)) s = s' at he hn ⊢
    have hc' : (s'.2 c).2 = posOf w.w0 c pt + 1 := by rw [hn, ite_eq_left rfl, hcnt]
    have hoth : ∀ c' ≠ c, ∀ i b, psOf w s' c' i b ↔ psOf w s c' i b := fun c' hne i b ↦ by
      unfold psOf; rw [hn, ite_eq_right hne]
    cases pt with
    | own i =>
      obtain rfl := ha.1.1
      have hfree := ha.1.2
      have hg : (tsegs w.w0 c).getD (posOf w.w0 c (.own i)) [] = [] :=
        getD_pos _ hv.1 (by have := hv.1; have := hv.2; omega)
      rw [hg] at he
      replace he : er s' = er s := he
      refine Eventually.monoR (Eventually.of_imp (fun st post hs ↦ (runStepIn_mono3
        (Rd' := RdM D w o c m0 (posOf w.w0 c (.own i)) (θ.ghost D.lines) s)
        (Wr' := WrM D w o c m0 (posOf w.w0 c (.own i)) (θ.ghost D.lines) s)
        (fun q hq ↦ ⟨_, .own i, rfl, hv, rfl, hq⟩) (fun q hq ↦ ⟨_, .own i, rfl, hv, rfl, hq⟩) hs))
        (h.own c m0 i θ st s hv.1 hv.2 ha)) ?_
      rintro st₁ (hstop | ⟨hs, hr₁, hend⟩)
      · exact .inl hstop
      -- the next point, and the representation there: no claim's place inside a call changed
      have key : ∃ pt', Valid w.w0 c pt' ∧ posOf w.w0 c pt' = posOf w.w0 c (.own i) + 1 ∧
          (∀ i' b', 0 < b' → pt' ≠ .call i' b') ∧ (RepM w o st₁.data.dmem θ s' → AtP w o c m0 pt' θ none st₁ s') := by
        rcases hend with ⟨hi, m1, hcall, hat, hkf⟩ | ⟨rfl, hret⟩
        · rcases Nat.eq_zero_or_pos (w.segs c i).length with hz | hz
          · obtain ⟨h0, hm, hb⟩ := h.ret c m0 i m1 θ none st₁ (er s) hv.1 hi hcall (hz ▸ hat) hkf hr₁.2
            refine ⟨.own (i + 1), ⟨by have := hv.1; omega, hi⟩, ?_, fun _ _ _ h ↦ Pt.noConfusion h, fun hr' ↦
              ⟨h0, by rw [he]; exact hm, by rw [he]; exact hb, hr'⟩⟩
            simp only [posOf]
            rw [pos_succ _ hv.1]
            show _ + 1 + (w.segs c i).length = _
            rw [hz]
          · refine ⟨.call i 0, ⟨hv.1, hi, hz⟩, rfl, fun i' b' hb e ↦ ?_, fun hr' ↦
              ⟨m1, hcall, by rw [he]; exact hat, by rw [he]; exact hkf, hr'⟩⟩
            injection e with _ e; omega
        · exact ⟨.ret, hv.1, rfl, fun _ _ _ h ↦ Pt.noConfusion h, fun hr' ↦ ⟨⟨rfl, hfree⟩, hret, hr'⟩⟩
      obtain ⟨pt', hv', hp', hne, hat'⟩ := key
      have hr' : RepM w o st₁.data.dmem θ s' := by
        refine ⟨?_, by rw [he]; exact hr₁.2⟩
        rw [he]
        refine h.entry _ _ _ _ _ hr₁.1 fun c' i' b' hb ↦ ?_
        by_cases hcc : c' = c
        · subst hcc
          rw [psOf_iff hv' (hc'.trans hp'.symm), psOf_iff hv hcnt]
          exact ⟨fun e ↦ absurd e (hne _ _ hb), fun e ↦ Pt.noConfusion e⟩
        · exact hoth c' hcc i' b'
      refine .inr (.inl ⟨θ.ghost D.lines, ⟨hwT, hc', θ, pt', rfl, hv', hp', hat' hr'⟩, ghostStep_local h hr₁ hs,
        fun q hq ↦ hq.elim, fun hf ↦ hf.elim, fun v hvT _ ha ↦
          (atRest_iff h hr₁ hvT).mpr ((atRest_iff h hr hvT).mp ha), fun _ _ q hl _ ↦ hs q hl⟩)
    | call i b =>
      obtain ⟨m1, hcall, hat, hkf, -⟩ := id ha
      have hg : (tsegs w.w0 c).getD (posOf w.w0 c (.call i b)) [] = (w.segs c i).getD b [] :=
        getD_call _ hv.1 (by have := hv.1; have := hv.2.1; omega) hv.2.2
      rw [hg] at he
      have hRd : ∀ q, w.Rd c i m1 b (θ.ext c.worker) (er s) q → RdM D w o c m0 (posOf w.w0 c (.call i b)) (θ.ghost D.lines) s q := fun q hq ↦
        ⟨_, .call i b, rfl, hv, rfl, m1, hcall, hq⟩
      have hWr : ∀ q, w.Wr c i m1 b (θ.ext c.worker) (er s) q → WrM D w o c m0 (posOf w.w0 c (.call i b)) (θ.ghost D.lines) s q := fun q hq ↦
        ⟨_, .call i b, rfl, hv, rfl, m1, hcall, hq⟩
      have hself : ∀ i' b', psOf w s c i' b' ↔ i' = i ∧ b' = b := fun i' b' ↦ by
        rw [psOf_iff hv hcnt]
        exact ⟨fun e ↦ by injection e with e1 e2; exact ⟨e1.symm, e2.symm⟩, fun ⟨e1, e2⟩ ↦ by rw [e1, e2]⟩
      refine Eventually.monoR (Eventually.of_imp (fun st post hs ↦ (runStepIn_mono3 hRd hWr hs))
        (h.call c m0 i m1 b θ on st s hv.1 hv.2.1 hv.2.2 hcall hat hkf hr hself
          (fun q ↦ ∃ c' m0' i' on' st', Concurrent c c' ∧ AtM D w o c' m0' i' (θ.ghost D.lines) on' st' s ∧
            RdM D w o c' m0' i' (θ.ghost D.lines) s q)
          (fun q ↦ ∃ c' m0' i' on' st', Concurrent c c' ∧ AtM D w o c' m0' i' (θ.ghost D.lines) on' st' s ∧
            WrM D w o c' m0' i' (θ.ghost D.lines) s q) held
          (fun q ↦ ¬ D.Local q ∧ (st.data.dmem.get? q).isSome ∧ ¬ (θ.ghost D.lines).rt.own q ∧
            ¬ (θ.ghost D.lines).gone q ∧ ¬ D.Barred q ∧ ¬ D.Fixed q) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
          (fun a hah ↦ ?_) fun c' i' b' hps hb ↦ ?_)) ?_
      · -- the atomic words: in no other claim's footprint
        obtain ⟨h1, h2, h3, h4, h5⟩ := h.shar _ _ _ _ _ _ _ _ _ ha (.inl hq)
        refine ⟨⟨h1, h2, h3, id, h4, h5⟩, ?_, ?_⟩ <;>
          rintro ⟨c', m0', i', on', st', hcc, ⟨-, -, θ', pt', e, hv', rfl, ha'⟩, hr'⟩ <;>
          obtain rfl := Hand.ghost_inj e
        · exact (h.words _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcc hv hv' ha ha' hq).1 (rdP_of hv' hr')
        · exact (h.words _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcc hv hv' ha ha' hq).2 (wrP_of hv' hr')
      · -- the `Once` word: no other claim writes it, and none reads it before it is complete
        obtain ⟨h1, h2, h3, h4, h5⟩ := h.shar _ _ _ _ _ _ _ _ _ ha (.inr hq)
        refine ⟨⟨h1, h2, h3, id, h4, h5⟩, ?_, fun hd ↦ ?_⟩ <;>
          rintro ⟨c', m0', i', on', st', hcc, ⟨-, -, θ', pt', e, hv', rfl, ha'⟩, hr'⟩ <;>
          obtain rfl := Hand.ghost_inj e
        · exact (h.once _ _ _ _ _ _ _ _ hv' ha' hq).1 (wrP_of hv' hr')
        · exact (h.once _ _ _ _ _ _ _ _ hv' ha' hq).2 hd (rdP_of hv' hr')
      · obtain ⟨c', m0', i', o', st', -, hA', rfl⟩ := hheld a hah
        exact (hopen hA').1
      · -- a claim inside a call runs
        rcases hrun c' (fun e ↦ by
          have : (s.2 c').2 = 0 := congrArg Prod.snd e
          rw [hps.2] at this; simp only [posOf] at this; omega) with rfl | hf | ⟨m0', i₁, on', st', hcc, hA', hho⟩
        · exact .inl rfl
        · exfalso
          have hvr : Valid w.w0 c' .ret := StepsKit.valid_ret hps.1
          rw [hps.2, length_tsegs w.w0 c' hvr] at hf
          have := pos_call_lt w.w0 hps.1.1 hps.1.2.2
          have := pos_le w.w0 (c := c') (i := i' + 1) (i' := c'.stop) (by have := hps.1.1; omega) hps.1.2.1
          simp only [posOf] at hf
          omega
        · obtain ⟨-, hct, θ', pt', e, hv', hpp, ha'⟩ := hA'
          obtain rfl := Hand.ghost_inj e
          obtain rfl := (psOf_iff hv' (hct.trans hpp.symm) i' b').mp hps
          obtain ⟨m1', -, hat', -⟩ := ha'
          exact .inr ⟨hcc, m1', on', st', hat', hho⟩
      · refine fun st₁ hst ↦ hst.imp_right fun hst ↦ segEnd_sets hRd hWr (SegEnd.mono (fun _ _ h ↦ h) (fun _ _ h ↦ h)
          (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun fr on' st' hG ↦ ?_) hst)
        obtain ⟨hfr, θ', hat', hkf', hrw, hE, hgs, hpv⟩ := hG
        rw [← he] at hat' hkf' hrw hE
        -- the next point
        have key : ∃ pt', Valid w.w0 c pt' ∧ posOf w.w0 c pt' = posOf w.w0 c (.call i b) + 1 ∧
            (∀ i' b', pt' = .call i' b' ↔ i' = i ∧ b' = b + 1 ∧ b + 1 < (w.segs c i).length) ∧
            (RepM w o st'.data.dmem θ' s' → AtP w o c m0 pt' θ' on' st' s') := by
          rcases Nat.lt_or_ge (b + 1) (w.segs c i).length with hb | hb
          · refine ⟨.call i (b + 1), ⟨hv.1, hv.2.1, hb⟩, by simp only [posOf]; omega, fun i' b' ↦ ⟨fun e ↦ ?_, ?_⟩,
              fun hr' ↦ ⟨m1, hcall, hat', hkf', hr'⟩⟩
            · injection e with e1 e2; exact ⟨e1.symm, e2.symm, hb⟩
            · rintro ⟨rfl, rfl, -⟩; rfl
          · have hb' : b + 1 = (w.segs c i).length := by have : b < (w.segs c i).length := hv.2.2; omega
            obtain ⟨h0, hm, hbl⟩ := h.ret c m0 i m1 θ' on' st' _ hv.1 hv.2.1 hcall (hb' ▸ hat') hkf' hE
            refine ⟨.own (i + 1), ⟨by have := hv.1; omega, hv.2.1⟩, ?_, fun i' b' ↦ ⟨fun e ↦ Pt.noConfusion e,
              fun ⟨_, _, hlt⟩ ↦ absurd hlt (by omega)⟩, fun hr' ↦ ⟨h0, hm, hbl, hr'⟩⟩
            simp only [posOf]
            rw [pos_succ _ hv.1]
            show _ + 1 + (w.segs c i).length = _
            omega
        obtain ⟨pt', hv', hp', hcl, hatn⟩ := key
        have hps' : psOf w s' = stepPs (psOf w s) c i b (w.segs c i).length := by
          funext c' i' b'
          unfold stepPs
          by_cases hcc : c' = c
          · subst hcc
            rw [ite_eq_left rfl]
            exact propext ((psOf_iff hv' (hc'.trans hp'.symm) i' b').trans (hcl i' b'))
          · rw [ite_eq_right hcc]; exact propext (hoth c' hcc i' b')
        have hr' : RepM w o st'.data.dmem θ' s' := ⟨by rw [hps']; exact hrw, hE⟩
        refine ⟨θ'.ghost D.lines, ⟨hwT, hc', θ', pt', rfl, hv', hp', hatn hr'⟩, hgs, fun q hq ↦ (hfr q hq).elim,
          fun hf ↦ hf.elim, fun v hvT hne ha ↦ ?_, fun c' _ q hl hq ↦ ?_⟩
        · exact (atRest_iff h hr' hvT).mpr ((ext_of_step hne hgs).trans ((atRest_iff h hr hvT).mp ha))
        · rcases hq with ⟨-, m0', -, -, -, -, -, hq⟩ | hq
          · exact hpv c' m0' q hl hq
          · exact hq.elim
    | ret =>
      exfalso
      rw [length_tsegs w.w0 c hv] at hp
      simp only [posOf] at hp
      omega
  case excl =>
    rintro c c' m0 m0' p p' γ on on' st st' s q hcc ⟨-, -, θ, pt, rfl, hv, rfl, ha⟩ ⟨-, -, θ', pt', e, hv', rfl, ha'⟩ - hw hl
    obtain rfl := Hand.ghost_inj e
    have hn := h.excl c c' m0 m0' pt pt' θ on on' st st' s q hcc hv hv' ha ha' (wrP_of hv hw) hl
    exact ⟨fun hq ↦ hn.1 (rdP_of hv' hq), fun hq ↦ hn.2 (wrP_of hv' hq)⟩
  case keep =>
    rintro c c' m0 p γ γ' on st s s' q ⟨-, -, θ, pt, rfl, hv, rfl, ha⟩ ho hw ht
    have hloc : (er s').2 c = (er s).2 c := congrArg Prod.fst (other_of hw ho).2
    refine ⟨fun hq ↦ ⟨θ.ext c.worker, pt, ht, hv, rfl, ?_⟩, fun hq ↦ ⟨θ.ext c.worker, pt, ht, hv, rfl, ?_⟩⟩
    · have hq := rdP_of hv hq
      cases pt with
      | own i => exact hq
      | call i b => obtain ⟨m1, h1, h2⟩ := hq; exact ⟨m1, h1, (h.keep _ _ _ _ _ _ _ _ hloc).1 h2⟩
      | ret => exact hq
    · have hq := wrP_of hv hq
      cases pt with
      | own i => exact hq
      | call i b => obtain ⟨m1, h1, h2⟩ := hq; exact ⟨m1, h1, (h.keep _ _ _ _ _ _ _ _ hloc).2 h2⟩
      | ret => exact hq
  case stable =>
    rintro c c' m0 p γ γ' on st s s' M' ⟨hwT, hcnt, θ, pt, rfl, hv, rfl, ha⟩ ho
      ⟨m0', p', on', st', hlt, ⟨-, hcnt', -, pt', -, hv', rfl, -⟩, es⟩ hw ⟨θ', rfl, hr'⟩ hgs - hpv
    obtain ⟨ho', hloc⟩ := other_of hw ho
    have hloc1 : (er s').2 c = (er s).2 c := congrArg Prod.fst hloc
    have hext := ext_of_step hw hgs
    refine ⟨hwT, by rw [hloc]; exact hcnt, θ', pt, rfl, hv, rfl, ?_⟩
    cases pt with
    | own i =>
      obtain rfl := ha.1.1
      exact ⟨⟨rfl, hext.trans ha.1.2⟩, h.stableOwn _ _ _ _ _ _ _ _ _ _ hv.1 hv.2 ha hw ho' hr' ⟨hgs, hpv⟩,
        by rw [hloc1]; exact ha.2.2.1, hr'⟩
    | call i b =>
      obtain ⟨m1, hcall, hat, hkf, hr⟩ := ha
      obtain ⟨h1, h2⟩ := h.stableCall _ _ _ _ _ _ _ _ _ _ _ _ _ hv.1 hv.2.1 hv.2.2 hcall hat hkf hr hw ho.1.2.2 ho'
        (fun i' b' ↦ ⟨fun ⟨hv1, h1⟩ ↦ by
          have := posOf_inj w.w0 hv hv1 (hcnt.symm.trans h1)
          injection this with e1 e2
          exact ⟨e1.symm, e2.symm⟩, fun ⟨e1, e2⟩ ↦ by subst e1; subst e2; exact ⟨hv, hcnt⟩⟩)
        (es ▸ other_move ho.1 ⟨hw, ho.2.1⟩ hv' hcnt' (hlen c' ▸ hlt)) hr' ⟨hgs, hpv⟩
      exact ⟨m1, hcall, h1, h2, hr'⟩
    | ret => exact ⟨⟨ha.1.1, hext.trans ha.1.2⟩, ha.2.1, hr'⟩
  case done =>
    rintro c m0 γ on st s ⟨hwT, hcnt, θ, pt, rfl, hv, hp, ha⟩
    rw [hlen] at hp hcnt
    have hvr : Valid w.w0 c .ret := StepsKit.valid_ret hv
    rw [length_tsegs w.w0 c hvr] at hp
    obtain rfl := posOf_inj w.w0 hv hvr hp
    exact ⟨⟨ha.1.1, ha.2.1.1, ha.2.1.2.1, ha.2.1.2.2.1, ha.2.1.2.2.2, (atRest_iff h ha.2.2 hwT).mpr ha.1.2⟩, hcnt⟩
  case finView => exact fun _ _ _ _ _ _ hf _ ↦ hf
  case finStable =>
    rintro c c' γ γ' M M' s s' hf - ⟨h1, h2, i, rfl⟩ - - - -
    have hne : c ≠ c' := by
      rintro rfl
      have := h1.1
      rcases h2 with h2 | h2 <;> omega
    rw [runLift_other hne]
    exact hf
  case final =>
    rintro M γ s cs ⟨θ, rfl, hr⟩ hrest hid ht hfin hin hran
    have hran' := ranTo_erase (segs := tsegs w.w0) hran
    have hst : (fun c ↦ (tsegs w.w0 c).flatten) = steps := funext fun c ↦ by
      rw [tsegs, flatten_segsFrom, h.split c,
        show (fun i ↦ (w.w0.segs c i).flatten) = w.bsteps c from funext fun i ↦ h.flat c i]
    rw [hst] at hran'
    refine h.final M θ (er s) (psOf w s) cs hr.1 hr.2 (fun c i b hps ↦ ?_)
      (fun v hv ↦ (atRest_iff h hr hv).mp (hrest v hv)) hid ht hran'
    have hf := hfin c (hin c fun e ↦ by
      have : (s.2 c).2 = 0 := congrArg Prod.snd e
      rw [hps.2] at this; simp only [posOf] at this; omega)
    have hvr : Valid w.w0 c .ret := StepsKit.valid_ret hps.1
    rw [hps.2, length_tsegs w.w0 c hvr] at hf
    have := pos_call_lt w.w0 hps.1.1 hps.1.2.2
    have := pos_le w.w0 (c := c) (i := i + 1) (i' := c.stop) (by have := hps.1.1; omega) hps.1.2.1
    simp only [posOf] at hf
    omega

end

#guard_axioms run_bump
#guard_axioms ranTo_erase
#guard_axioms TrampM.codeSteps

end

end ProverX64V3Clmul.Runtime.StepsKitM
