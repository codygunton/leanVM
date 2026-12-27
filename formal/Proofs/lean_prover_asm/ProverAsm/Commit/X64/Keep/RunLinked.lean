module

public import ProverAsm.Commit.X64.Keep.RunLink
import ProverAsm.Heavy

/-!
# The openers of the model are the open calls of the machine, move by move

`Linked` speaks of a whole state of the machine (`Conf`), and each boundary of a sink call gives only its own claim's
`OnLink` (`RunAt0.link` to `RunAt4.link`). This module goes from the claims to the state:

- `Linked.init`: it holds at the start, with no claim running.
- `Linked.start`, `Linked.move`, `Linked.stop`: a worker takes a claim, a claim ends a segment, a claim returns. The
  mover's `OnLink` after the move is a premise. The model's step changes the mover's local state alone
  (`runSteps_other`).
- `Linked.held`: a word on which another claim has a call open is the builder's word, and that claim is the opener.
- `Linked.opener_held`: the premise `hh` of `RunRep.held_of_running` and `run_seg2`, for the machine's own `Conf.held`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-- **A claim's steps leave the other claims' local states.** -/
theorem runSteps_other {Loc : Type} {c c' : Claim} (hne : c' ≠ c) (fs : List (DataMem × Loc → DataMem × Loc)) :
    ∀ s : DataMem × (Claim → Loc), (runSteps (fs.map (liftStep c)) s).2 c' = s.2 c' := by
  induction fs with
  | nil => exact fun _ ↦ rfl
  | cons f fs ih =>
    intro s
    refine (ih (liftStep c f s)).trans ?_
    unfold liftStep
    simp only [hne, ↓reduceIte]

/-- The link of a claim reads only its own local state. -/
theorem OnLink.of_loc {m0 : MachineData} {s s' : DataMem × (Claim → RLoc)} {c : Claim} {on : Option OnceRun}
    (h : OnLink m0 s c on) (he : s'.2 c = s.2 c) : OnLink m0 s' c on :=
  ⟨⟨fun ho ↦ h.flag.mp (by unfold Opens at ho ⊢; rwa [he] at ho),
    fun ho ↦ by have h' := h.flag.mpr ho; unfold Opens at h' ⊢; rwa [he]⟩, h.word⟩

section
variable {D : Disp} {m0 : MachineData} {C C' : Conf} {s s' : DataMem × (Claim → RLoc)} {w n k : Nat} {d : DataMem}
  {γ : Ghost}

/-- **At the start** no claim runs and no call is open. -/
theorem Linked.init (ht : ∀ v, C.thr v = none) (hs : s.2 = runL0) : Linked m0 C s where
  run := fun v r hr ↦ by rw [ht v] at hr; cases hr
  open_ := fun c hc ↦ by
    unfold Opens at hc
    rw [hs] at hc
    cases hc

/-- The other workers' claims after a move of worker `w`. -/
theorem moved_other {x : Option Running} (hm : C.Moved D w x d γ n C') {v : Nat} (hv : v ≠ w) {r' : Running}
    (hr : C'.thr v = some r') : ∃ r, C.thr v = some r ∧ r'.c = r.c ∧ r'.once = r.once := by
  obtain ⟨-, -, -, -, ho⟩ := hm
  cases hc : C.thr v with
  | none =>
    rw [(ho v hv).1 hc] at hr
    cases hr
  | some r =>
    obtain ⟨M, h1, -⟩ := (ho v hv).2 r hc
    rw [h1] at hr
    cases hr
    exact ⟨r, rfl, rfl, rfl⟩

/-- A claim of another worker still runs after a move of worker `w`. -/
theorem moved_runs {x : Option Running} (hm : C.Moved D w x d γ n C') {v : Nat} (hv : v ≠ w) {r : Running}
    (hr : C.thr v = some r) : ∃ r', C'.thr v = some r' ∧ r'.c = r.c := by
  obtain ⟨-, -, -, -, ho⟩ := hm
  obtain ⟨M, h1, -⟩ := (ho v hv).2 r hr
  exact ⟨_, h1, rfl⟩

/-- **A claim ends a segment**: worker `w` ran the claim `r.c`, the model changed that claim's local state alone, and
the claim has its link after the move. -/
theorem Linked.move (h : Linked m0 C s) {r : Running} (hr : C.thr w = some r) {st : MachineState}
    {on : Option OnceRun} (hm : C.Moved D w (some { r with left := k, st := st, once := on }) d γ n C')
    (hloc : ∀ c, c ≠ r.c → s'.2 c = s.2 c) (hl : OnLink m0 s' r.c on) : Linked m0 C' s' := by
  have hw : C'.thr w = some { r with left := k, st := st, once := on } := hm.2.2.2.1
  have hwk := (h.run w r hr).1
  refine ⟨fun v r' hr' ↦ ?_, fun c hc ↦ ?_⟩
  · by_cases hv : v = w
    · subst hv
      rw [hw] at hr'
      cases hr'
      exact ⟨hwk, hl⟩
    · obtain ⟨r₀, h0, e1, e2⟩ := moved_other hm hv hr'
      obtain ⟨hv', hl'⟩ := h.run v r₀ h0
      rw [e1, e2]
      exact ⟨hv', hl'.of_loc (hloc _ fun e ↦ hv (by rw [← hv', e, hwk]))⟩
  · by_cases e : c = r.c
    · exact ⟨w, _, hw, e.symm⟩
    · have hc' : Opens s c := by
        unfold Opens at hc ⊢
        rwa [hloc c e] at hc
      obtain ⟨v, r₀, h0, rfl⟩ := h.open_ c hc'
      have hv : v ≠ w := fun hv ↦ by
        subst hv
        rw [hr] at h0
        cases h0
        exact e rfl
      obtain ⟨r', h1, e1⟩ := moved_runs hm hv h0
      exact ⟨v, r', h1, e1⟩

/-- **A worker takes a claim**, which has no call open and has taken no step. -/
theorem Linked.start (h : Linked m0 C s) (hr : C.thr w = none) {r : Running} (hwk : r.c.worker = w)
    (hon : r.once = none) (hs : s.2 r.c = runL0 r.c) (hm : C.Moved D w (some r) d γ n C') : Linked m0 C' s := by
  have hw : C'.thr w = some r := hm.2.2.2.1
  have hidle : ¬Opens s r.c := fun ho ↦ by
    unfold Opens at ho
    rw [hs] at ho
    cases ho
  refine ⟨fun v r' hr' ↦ ?_, fun c hc ↦ ?_⟩
  · by_cases hv : v = w
    · subst hv
      rw [hw] at hr'
      cases hr'
      exact ⟨hwk, by rw [hon]; exact .idle hidle⟩
    · obtain ⟨r₀, h0, e1, e2⟩ := moved_other hm hv hr'
      rw [e1, e2]
      exact h.run v r₀ h0
  · obtain ⟨v, r₀, h0, rfl⟩ := h.open_ c hc
    have hv : v ≠ w := fun hv ↦ by
      subst hv
      rw [hr] at h0
      cases h0
    obtain ⟨r', h1, e1⟩ := moved_runs hm hv h0
    exact ⟨v, r', h1, e1⟩

/-- **A claim returns**, with no call open. -/
theorem Linked.stop (h : Linked m0 C s) {r : Running} (hr : C.thr w = some r) (hon : r.once = none)
    (hm : C.Moved D w none d γ n C') : Linked m0 C' s := by
  have hw : C'.thr w = none := hm.2.2.2.1
  refine ⟨fun v r' hr' ↦ ?_, fun c hc ↦ ?_⟩
  · have hv : v ≠ w := fun hv ↦ by
      subst hv
      rw [hw] at hr'
      cases hr'
    obtain ⟨r₀, h0, e1, e2⟩ := moved_other hm hv hr'
    rw [e1, e2]
    exact h.run v r₀ h0
  · obtain ⟨v, r₀, h0, rfl⟩ := h.open_ c hc
    have hv : v ≠ w := fun hv ↦ by
      subst hv
      rw [hr] at h0
      cases h0
      exact (h.run v r hr).2.flag.mp hc hon
    obtain ⟨r', h1, e1⟩ := moved_runs hm hv h0
    exact ⟨v, r', h1, e1⟩

/-- **A held word is the builder's**, and the claim that holds it is the model's opener. -/
theorem Linked.held (h : Linked m0 C s) {b : BitVec 64} (hb : C.held w b) :
    b = lockWord m0 ∧ ∃ c o, c.worker ≠ w ∧ OnLink m0 s c (some o) ∧ reg o.m .rdi = b := by
  obtain ⟨v, r, o, hv, hr, ho, rfl⟩ := hb
  obtain ⟨hwk, hl⟩ := h.run v r hr
  rw [ho] at hl
  exact ⟨hl.word o rfl, r.c, o, by rw [hwk]; exact hv, hl, rfl⟩

/-- **Each other claim that has a call open holds its word**: what a waiting claim of worker `w` needs of the
machine. -/
theorem Linked.opener_held (h : Linked m0 C s) {r : Running} (hr : C.thr w = some r) (c' : Claim) :
    c' = r.c ∨ ¬Opens s c' ∨ ∃ on', OnLink m0 s c' on' ∧ ∀ o, on' = some o → C.held w (reg o.m .rdi) := by
  by_cases hc : Opens s c'
  · obtain ⟨v, r', hr', rfl⟩ := h.open_ c' hc
    by_cases hv : v = w
    · subst hv
      rw [hr] at hr'
      cases hr'
      exact .inl rfl
    · exact .inr (.inr ⟨r'.once, (h.run v r' hr').2, fun o ho ↦ ⟨v, r', o, hv, hr', ho, rfl⟩⟩)
  · exact .inr (.inl hc)

end

end

#guard_axioms runSteps_other
#guard_axioms Linked.init
#guard_axioms Linked.move
#guard_axioms Linked.start
#guard_axioms Linked.stop
#guard_axioms Linked.held
#guard_axioms Linked.opener_held

end ProverAsm.Commit.X64.Keep
