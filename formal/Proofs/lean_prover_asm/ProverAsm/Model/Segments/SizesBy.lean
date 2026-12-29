module

public import ProverAsm.Model.Execute.Count
public import ProverAsm.Model.Execute.Emit
public import ProverAsm.Model.Execute.Equiv
public import ProverAsm.Model.Segments.LinkBound
import ProverAsm.Heavy

/-!
# How long the executor's lists get

A `Vec` whose growth overflows its capacity panics, so the step limit must bound each list that a run pushes to.

- The cells read unwritten: a step reads at most `readBumps = 17` cells (`KECCAK`'s; `XOR`, `MUL`, `DEREF` and `JUMP` read
  fewer, a hint none), and only `Mem.read` records one (`walkStep_reads_le`).
- The Keccak inputs: one a step at most (`walkStep_ks_le`).
- The links: `LinksBy`.
- `SizesBy x`: these bounds at `x`, and its steps within the limit. A fresh run has it (`SizesBy.of_seed`), a step
  (`SizesBy.step`) and a serial piece (`SizesBy.reaches`) keep it.
- `RowsBy es x`: the rows `es` handed to the trace, one a step at most, and so along `walk` (`RowsBy.step`).
-/

namespace ProverAsm.Model.Execute

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover ProverAsm.Model.Hints

/-- The cells that a step reads at most: `KECCAK`'s seventeen. -/
@[expose] public def readBumps : Nat := 17

section
variable {T : Type}

/-- `M'` records at most `n` unwritten reads more than `M`. -/
def ReadsLe (n : Nat) (M M' : Mem T) : Prop := M'.unwrittenReads.size ≤ M.unwrittenReads.size + n

namespace ReadsLe
variable {n : Nat} {m M M' : Mem T}

theorem refl (n : Nat) (m : Mem T) : ReadsLe n m m := Nat.le_add_right _ _

theorem of_eq (h : ReadsLe n m M) (e : M'.unwrittenReads = M.unwrittenReads) : ReadsLe n m M' := by
  unfold ReadsLe at h ⊢; rwa [e]

theorem read (h : ReadsLe n m M) (c : Nat) : ReadsLe (n + 1) m (M.read c).2.2 := by
  unfold ReadsLe at h ⊢
  rw [read_reads]
  split
  · omega
  · rw [Array.size_push]; omega

theorem bump (h : ReadsLe n m M) (c : Nat) : ReadsLe n m (M.bump c).2 := h.of_eq (Mem.reads_bump c)

theorem gNote [GPowTable T] (h : ReadsLe n m M) (k : Nat) : ReadsLe n m (M.gNote k) := h

theorem mono {n' : Nat} (h : ReadsLe n m M) (hn : n ≤ n') : ReadsLe n' m M := Nat.le_trans h (Nat.add_le_add_left hn _)

end ReadsLe

/-- What a part of a step that reads no cell keeps. -/
abbrev NoReads (M M' : Mem T) : Prop := ∀ n m0, ReadsLe n m0 M → ReadsLe n m0 M'

theorem okP_putN (M : Mem T) (c : Nat) (v : E) : OkP (NoReads M) (M.put c v) := fun _ h _ _ hg ↦ hg.of_eq (Mem.reads_put h)

theorem okP_putCountedN (M : Mem T) (c : Nat) (v : E) : OkP (fun x : Nat × Mem T ↦ NoReads M x.2) (M.putCounted c v) :=
  okP_bind (okP_putN M c v) fun _ h ↦ okP_pure fun _ _ hg ↦ (h _ _ hg).bump c

theorem okP_derefCellN (M : Mem T) (a2 a3 : Nat) : OkP (NoReads M) (M.derefCell a2 a3) := by
  unfold Mem.derefCell
  split
  · exact okP_putN _ _ _
  · split
    · exact okP_putN _ _ _
    · exact okP_pure fun _ _ hg ↦ hg.of_eq (reads_link a2 a3)

theorem okP_backSolveN (M : Mem T) (aa ab ac : Nat) : OkP (NoReads M) (backSolve M aa ab ac) := by
  unfold backSolve
  dsimp only
  repeat' (first | (exact okP_pure fun _ _ hg ↦ hg) | (exact okP_putN _ _ _) | (intro _ h; cases h) | split)

theorem keccakReads_le : ∀ {rm : Mem T} {cs : List Nat} {x}, keccakReads rm cs = .ok x → ∀ {n : Nat} {m : Mem T}, ReadsLe n m rm →
    ReadsLe (n + cs.length) m x.2
  | _, [], _, hx, _, _, h => by cases hx; exact h
  | rm, c :: cs, x, hx, n, m, h => by
    simp only [keccakReads, bind, Except.bind] at hx
    split_ifs at hx
    split at hx
    · cases hx
    · rename_i y hy
      cases hx
      have := keccakReads_le hy (h.read c)
      rwa [Nat.add_assoc, Nat.add_comm 1] at this

variable [GPowTable T]

theorem okP_gLogOrN (M : Mem T) (x : K) (b : Nat) (f : Fault) : OkP (fun y : Nat × Mem T ↦ NoReads M y.2) (M.gLogOr x b f) :=
  (okP_gLogOr M x b f).mono fun _ h _ _ hg ↦ hg.of_eq h

theorem okP_derefA2N (M : Mem T) (p : E) (pAddr : K) (o2 : Nat) :
    OkP (fun y : Nat × Mem T ↦ NoReads M y.2) (derefA2 M p pAddr o2) := by
  unfold derefA2 Mem.gLogBelow
  generalize GPowTable.logBelow M.g pAddr maxCells = q
  obtain ⟨k, t⟩ := q
  cases k with
  | none => exact okP_gLogOrN _ _ _ _
  | some bb =>
    dsimp only
    split
    · exact okP_pure fun _ _ hg ↦ hg
    · exact okP_gLogOrN _ _ _ _

theorem okP_derefModeN (M : Mem T) (r : Run) (a2 a3 : Nat) (mode : DerefMode) : OkP (NoReads M) (derefMode M r a2 a3 mode) := by
  cases mode with
  | cell => exact okP_derefCellN _ _ _
  | pc => exact okP_putN (M.gNote (r.pc + 2)) _ _
  | fp => exact okP_putN (M.gNote r.fp) _ _

/-- Close a `ReadsLe` goal from what the parts keep. -/
local macro "reads_auto" : tactic => `(tactic| repeat' (first
  | with_reducible exact ReadsLe.refl _ _
  | assumption
  | (with_reducible apply ReadsLe.bump)
  | (with_reducible apply ReadsLe.read)
  | (with_reducible apply ReadsLe.gNote)
  | (with_reducible apply_assumption)))

/-- Step through an instruction's binds, each with what it keeps. -/
local macro "op_auto" : tactic => `(tactic| repeat' (first
  | with_reducible exact okP_throw _
  | with_reducible refine okP_bind (okP_putN _ _ _) fun _ _ ↦ ?_
  | with_reducible refine okP_bind (okP_putCountedN _ _ _) fun ⟨_, _⟩ _ ↦ ?_
  | with_reducible refine okP_bind (okP_derefModeN _ _ _ _ _) fun _ _ ↦ ?_
  | with_reducible refine okP_bind (okP_derefA2N _ _ _ _) fun ⟨_, _⟩ _ ↦ ?_
  | with_reducible refine okP_bind (okP_gLogOrN _ _ _ _) fun ⟨_, _⟩ _ ↦ ?_
  | with_reducible refine okP_bind (okP_backSolveN _ _ _ _) fun _ _ ↦ ?_
  | with_reducible refine okP_bind (okP_any _) fun _ _ ↦ ?_
  | ((with_reducible refine okP_pure ?_); reads_auto; done)
  | split))

theorem bind_ok {ε α β : Type} {X : Except ε α} {f : α → Except ε β} {b : β} (h : (X >>= f) = .ok b) :
    ∃ a, X = .ok a ∧ f a = .ok b := by
  cases X with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- **An instruction records at most `readBumps` unwritten reads.** -/
theorem runOp_reads_le {plan : Plan} {ks ks' : Array KeccakState} {m m' : Mem T} {r r' : Run} {op : Op}
    (h : runOp plan ks m r op = .ok (m', r', ks')) : ReadsLe readBumps m m' := by
  cases op with
  | keccak mo tail b8 cap out x flags =>
    simp only [runOp] at h
    generalize keccakInputOf flags = inp at h
    obtain ⟨cells, hc, h⟩ := bind_ok h
    obtain ⟨⟨reads, m1⟩, hr, h⟩ := bind_ok h
    dsimp only at h
    split at h
    · obtain ⟨base, -, h⟩ := bind_ok h
      obtain ⟨m2, hw, h⟩ := bind_ok h
      cases h
      have h1 := keccakReads_le hr (ReadsLe.refl 0 m)
      rw [mapM_length hc, List.length_range] at h1
      exact h1.of_eq (keccakWrite_reads hw)
    · cases h
  | xor a b c =>
    revert h
    suffices OkP (fun y : Mem T × Run × Array KeccakState ↦ ReadsLe 2 m y.1) (runOp plan ks m r (.xor a b c)) from
      fun h ↦ (this (m', r', ks') h).mono (by decide)
    rw [runOp_xor, runArith_eq]
    simp only [arithTail, ↓reduceIte, pure_bind, bind_assoc]
    op_auto
  | mul a b c =>
    revert h
    suffices OkP (fun y : Mem T × Run × Array KeccakState ↦ ReadsLe 2 m y.1) (runOp plan ks m r (.mul a b c)) from
      fun h ↦ (this (m', r', ks') h).mono (by decide)
    rw [runOp_mul, runArith_eq]
    simp only [arithTail, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    op_auto
  | set o k =>
    revert h
    suffices OkP (fun y : Mem T × Run × Array KeccakState ↦ ReadsLe 0 m y.1) (runOp plan ks m r (.set o k)) from
      fun h ↦ (this (m', r', ks') h).mono (by decide)
    simp only [runOp]
    op_auto
  | deref o1 o2 o3 mode =>
    revert h
    suffices OkP (fun y : Mem T × Run × Array KeccakState ↦ ReadsLe 1 m y.1) (runOp plan ks m r (.deref o1 o2 o3 mode)) from
      fun h ↦ (this (m', r', ks') h).mono (by decide)
    rw [runOp_deref]
    simp only
    op_auto
  | jump c d f =>
    revert h
    suffices OkP (fun y : Mem T × Run × Array KeccakState ↦ ReadsLe 3 m y.1) (runOp plan ks m r (.jump c d f)) from
      fun h ↦ (this (m', r', ks') h).mono (by decide)
    simp only [runOp]
    op_auto

/-- A `pc`'s hints record no read. -/
public theorem hints_reads : ∀ {hs : List (RHint × Nat)} {m m' : Mem T} {r r' : Run}, hs.foldlM hintStep (m, r) = .ok (m', r') →
    m'.unwrittenReads = m.unwrittenReads
  | [], _, _, _, _, h => by
    simp only [List.foldlM_nil] at h
    cases h; rfl
  | x :: xs, m, _, r, _, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨p, hp, h⟩ := bind_ok h
    exact (hints_reads (m := p.1) (r := p.2) h).trans (runHint_frame (m' := p.1) (r' := p.2) hp).2.2.2.2

public section

/-- **A step records at most `readBumps` unwritten reads and one Keccak input.** -/
theorem walkStep_sizes_le {plan : Plan} {ks ks' : Array KeccakState} {m m' : Mem T} {r r' : Run}
    (h : walkStep plan ks m r = .ok (m', r', ks')) :
    m'.unwrittenReads.size ≤ m.unwrittenReads.size + readBumps ∧ ks'.size ≤ ks.size + 1 := by
  unfold walkStep at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i m1 r1 ks1 hp
      cases h
      rw [stepAt_eq] at hp
      obtain ⟨q, hq, hp⟩ := bind_ok hp
      have h1 := runOp_reads_le hp
      have h2 : q.1.unwrittenReads = m.unwrittenReads := hints_reads (m' := q.1) (r' := q.2) hq
      refine ⟨?_, ?_⟩
      · rw [← h2]; exact h1
      · rw [runOp_ks hp]; split <;> omega

end

end

end ProverAsm.Model.Execute

namespace ProverAsm.Model.Segments

open ProverAsm.Model.Execute (WalkState Plan GPowTable readBumps maxSteps walkStep walkStep_steps walkStep_links_le walkStep_sizes_le)

@[expose] public section

/-- **The run's lists are within its steps**: the links, the cells read unwritten, the Keccak inputs; the steps within the limit. -/
structure SizesBy {T : Type} (x : WalkState T) : Prop where
  links : LinksBy x
  reads : x.1.unwrittenReads.size ≤ readBumps * x.2.1.steps
  ks : x.2.2.size ≤ x.2.1.steps
  steps : x.2.1.steps ≤ maxSteps

/-- **The rows handed to the trace are within the run's steps.** -/
def RowsBy {T : Type} (es : List ProverAsm.Model.Trace.Emit) (x : WalkState T) : Prop := es.length ≤ x.2.1.steps

end

public section

variable {T : Type} {x t : WalkState T} {plan : Plan}

/-- **A fresh run**: no links, no read, no Keccak input. -/
theorem SizesBy.of_seed (hl : ∀ k, x.1.links k = []) (hr : x.1.unwrittenReads = #[]) (hk : x.2.2 = #[]) (hs : x.2.1.steps ≤ maxSteps) :
    SizesBy x :=
  ⟨.of_empty hl, by rw [hr]; exact Nat.zero_le _, by rw [hk]; exact Nat.zero_le _, hs⟩

variable [GPowTable T]

/-- **A step keeps it.** -/
theorem SizesBy.step (hx : SizesBy x) (hs : walkStep plan x.2.2 x.1 x.2.1 = .ok (t.1, t.2.1, t.2.2)) : SizesBy t := by
  obtain ⟨h1, h2⟩ := walkStep_steps hs
  obtain ⟨h3, h4⟩ := walkStep_sizes_le hs
  refine ⟨fun k ↦ ?_, ?_, ?_, by omega⟩
  · have h5 := walkStep_links_le hs k
    have h6 : _ ≤ 4 * _ := hx.links k
    show _ ≤ 4 * _
    omega
  · have h5 : _ ≤ 17 * _ := hx.reads
    have h6 : _ ≤ _ + 17 := h3
    show _ ≤ 17 * _
    omega
  · have := hx.ks
    omega

/-- **A serial piece keeps it.** -/
theorem SizesBy.reaches (h : Reaches (execInterp plan) x t) (hx : SizesBy x) : SizesBy t := by
  induction h with
  | refl => exact hx
  | step _ hs _ ih => exact ih (hx.step hs)

/-- **A step hands the trace one row.** -/
theorem RowsBy.step {es : List ProverAsm.Model.Trace.Emit} (hx : RowsBy es x) (e : ProverAsm.Model.Trace.Emit)
    (hs : walkStep plan x.2.2 x.1 x.2.1 = .ok (t.1, t.2.1, t.2.2)) : RowsBy (es ++ [e]) t := by
  have h1 := (walkStep_steps hs).1
  have h2 : es.length ≤ _ := hx
  show (es ++ [e]).length ≤ _
  rw [List.length_append, List.length_singleton]
  omega

end

#guard_axioms SizesBy.reaches
#guard_axioms RowsBy.step

end ProverAsm.Model.Segments
