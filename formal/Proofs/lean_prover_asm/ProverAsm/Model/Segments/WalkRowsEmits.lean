module

public import ProverAsm.Model.Segments.LoopsCounts
public import ProverAsm.Model.Segments.SegCounts
public import ProverAsm.Model.Segments.SegEmitsTail

/-!
# A serial walk's rows are its emits

`walk_rows_emits`: a serial walk from memory with nothing past `used` has rows (`WalkRows`), whose
emits are `walkEmits`, the list `walk::<Mem>`'s contract speaks of.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan GPowTable ExecError walkStep walkEmits
  walkEmits_eq_step interpStep)
open ProverAsm.Model.Trace (CountRow)

public section

variable {T : Type} [GPowTable T] [SharedGPowTable T] {plan : Plan} {prog : LeanIsaProgram}

omit [SharedGPowTable T] in
/-- **A serial walk's rows' emits** are `walkEmits`, from memory with nothing past `used`. -/
theorem walkRows_emits {stop : Stop} {x : WalkState T} {rs : List CountRow}
    (h : WalkRows (execInterp plan) (serialRow plan prog) stop x rs) (hc : x.1.Clean) :
    walkEmits plan prog (toExecStop stop) x.2.2 x.1 x.2.1 = rs.map (·.emit) := by
  induction h with
  | @done x hd =>
    rw [walkEmits]
    split
    · rfl
    · rfl
    · rename_i hh
      split
      · rfl
      · rename_i hr
        rw [reached_exec plan stop x] at hr
        split
        · rfl
        · rename_i m' r' ks' hs
          rcases hd with hd | hd | ⟨e, hd⟩
          · exact absurd hh hd
          · exact absurd hd hr
          · have hs' : interpStep plan x = .ok (m', r', ks') := hs
            rw [show interpStep plan x = .error e from hd] at hs'
            cases hs'
  | @next x t rs hh hr hs _ ih =>
    have hs' : walkStep plan x.2.2 x.1 x.2.1 = .ok (t.1, t.2.1, t.2.2) := hs
    rw [walkEmits_eq_step hh ((reached_exec plan stop x).trans hr) hs',
      ih (walkStep_clean hc hs'), List.map_cons]
    exact congrArg (· :: _) (memEmit_eq_of_clean hc hs').symm

omit [SharedGPowTable T] in
/-- **A serial walk's rows**, their emits `walkEmits`. -/
theorem walk_rows_emits {stop : Stop} {x : WalkState T}
    {r : Except ExecError (Bool × WalkState T)} (h : Walk (execInterp plan) stop x r)
    (hc : x.1.Clean) :
    ∃ rs : List CountRow, WalkRows (execInterp plan) (serialRow plan prog) stop x rs ∧
      rs.map (·.emit) = walkEmits plan prog (toExecStop stop) x.2.2 x.1 x.2.1 := by
  obtain ⟨rs, hrs⟩ := h.rows (serialRow plan prog)
  exact ⟨rs, hrs, (walkRows_emits hrs hc).symm⟩

end

end ProverAsm.Model.Segments
