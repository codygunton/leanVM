module

public import ProverAsm.Model.Segments.DispatchRows
public import ProverAsm.Model.Segments.SegAt
import ProverAsm.Heavy

/-!
# A dispatch's serial rows from its segments' rows

`finRows`: the rows `finish` leaves of a dispatch, from each segment's rows `R c` and outs: segment `c`'s
made serial (`fixRow`) by its merge's deltas and by the bytecode counts before it.
`segsCountRows_of`: they are the dispatch's (`SegsCountRows`), where the segments ran and merged and `R c`
are segment `c`'s rows from its start.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan GPowTable PassRow ExecError)

@[expose] public section

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **The rows `finish` leaves** from segment `c` of `segs` on, the merges at `m`, the earlier segments'
bytecode counts `acc`, the outs `gs`. -/
def finRows (p : Prediction Arg) (bs : List Nat) (segs : Nat) (R : Nat → List PassRow) :
    Nat → WalkState T → (Nat → Nat) → List SegOut → List Trace.CountRow
  | _, _, _, [] => []
  | c, m, acc, g :: gs =>
    (R c).map (fixRow (mergeFix m g (Nat.beq (c + 1) segs)) fun i ↦ m.2.1.bytecodeCount i + acc i) ++
      match segMerge m g p (bs.getD (c + 1) 0) (Nat.beq (c + 1) segs) with
      | some m' => finRows p bs segs R (c + 1) m' (fun i ↦ acc i + g.1.bytecodeCount i) gs
      | none => []

/-- **They are the dispatch's rows made serial.** -/
theorem segsCountRows_of {plan : Plan} {prog : LeanIsaProgram} {p : Prediction Arg} {bs : List Nat}
    {segs : Nat} {R : Nat → List PassRow} {c : Nat} {s s' : WalkState T} {gs : List SegOut}
    (h : RunSegs (segMachine (T := T) plan) p bs c s (some (s', gs))) :
    ∀ {m w : WalkState T} {acc : Nat → Nat}, mergeAll (segMachine plan) p bs segs c m gs = some w →
      (∀ i si, i < gs.length → RunSegsAt (segMachine plan) p bs c s i si →
        SegRows plan prog (p.stop (bs.getD (c + i + 1) 0)) (segInit si p bs (c + i)) (R (c + i))) →
      SegsCountRows plan prog p bs segs c s m acc (finRows p bs segs R c m acc gs) := by
  generalize hx : (some (s', gs) : Option (WalkState T × List SegOut)) = x at h
  induction h generalizing s' gs with
  | done hle =>
    intro m w acc _ _
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact .done hle
  | failed => cases hx
  | @ran c s s1 g r rest hlt hw ho _ ih =>
    rcases rest with _ | ⟨s2, gs2⟩
    · cases hx
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    intro m w acc hm hR
    unfold mergeAll at hm
    obtain ⟨m', hm', hm⟩ := Option.bind_eq_some_iff.1 hm
    have hm1 : segMerge m g p (bs.getD (c + 1) 0) (Nat.beq (c + 1) segs) = some m' := hm'
    unfold finRows
    rw [hm1]
    refine .ran hlt hw ho (hR 0 s (Nat.succ_pos _) .here) hm1 (ih rfl hm fun i si hi hat ↦ ?_)
    have := hR (i + 1) si (Nat.succ_lt_succ hi) (.there hw ho hat)
    rw [show c + (i + 1) = c + 1 + i by omega] at this
    exact this

end

#guard_axioms segsCountRows_of

end ProverAsm.Model.Segments
