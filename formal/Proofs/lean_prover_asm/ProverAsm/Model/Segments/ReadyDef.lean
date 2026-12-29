module

public import ProverAsm.Model.Segments.Serial
public import ProverAsm.Model.Segments.Bounds
public import ProverAsm.Model.Segments.Exec

/-!
# Part of `Ready` (x86-64)

Declarations of `ProverAsm.Model.Segments.Ready`:
`owns_disjoint`, `segs`, `DispatchReady`.
-/

namespace ProverAsm.Model.Segments

@[expose] public section

variable {S E C A G : Type}

open ProverAsm.Model.Execute (WalkState Plan GPowTable)

variable {T : Type} [GPowTable T]

/-- **What the merge's claim takes from the tests before a dispatch** of the loop `p`, whose stream has `n` entries, from `v` (`ready_of_prep` gives it): they say nothing of the serial run
that led to `v`. -/
structure DispatchReady (plan : Plan) (threads : Nat) (p : Prediction Arg) (n : Nat) (v : WalkState T) : Prop where
  /-- The dispatch's test held, for a heap's start below iteration 2's heap. -/
  qualifies : ∃ nf0 heap0, nf0 ≤ p.at2.nextFree ∧ Segments.qualifies p n nf0 heap0 (segmentCount n threads) Execute.maxCells = true
  /-- `v` is iteration `FIRST`'s predicted start. -/
  start : (execDriver plan).startOf v = p.start firstIter
  argsHold : (execDriver plan).argsHold v p firstIter = true
  unseen : (execDriver plan).unseenIsEmpty v p (bounds n (segmentCount n threads)) = true
  /-- The arguments lie in the loop's frame, written. -/
  args : ∀ a ∈ p.args, a.1 < p.stride ∧ a.2.1.state = .written
  nodup : (p.args.map (·.1)).Nodup
  cursors : ∀ k, v.2.1.streams.size ≤ (p.start k).cursors.length
  pc : v.2.1.pc = p.pc

/-- A dispatch has at least two segments, so more iterations than `firstIter`. -/
theorem DispatchReady.segs {plan : Plan} {threads : Nat} {p : Prediction Arg} {n : Nat} {v : WalkState T} (h : DispatchReady plan threads p n v) :
    2 ≤ segmentCount n threads ∧ firstIter < n := by
  obtain ⟨_, _, -, hq⟩ := h.qualifies
  obtain ⟨hsegs, -, -, -⟩ := qualifies_eq_true.mp hq
  have := segmentCount_le n threads
  refine ⟨hsegs, ?_⟩
  simp only [firstIter, minIterations] at this ⊢
  omega

/-- **The segments' own cells are disjoint**: iterations `a..b` and `c..d`, with `b ≤ c ≤ d ≤ n`, own no common cell. -/
theorem DispatchReady.owns_disjoint {plan : Plan} {threads : Nat} {p : Prediction Arg} {n : Nat} {v : WalkState T} (h : DispatchReady plan threads p n v)
    {a b c d x : Nat} (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ n) (h1 : p.Owns a b x) (h2 : p.Owns c d x) : False := by
  obtain ⟨_, _, hnf, hq⟩ := h.qualifies
  obtain ⟨_, hres, _, _⟩ := qualifies_eq_true.mp hq
  have hn := h.segs.2
  simp only [firstIter] at hn
  exact Prediction.owns_disjoint hres hnf (by omega) hbc hcd hd h1 h2

end

end ProverAsm.Model.Segments
