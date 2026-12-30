module

public import ProverAsm.Model.Shim.AdviceCtx
import ProverAsm.Heavy

/-!
# The streams' lengths in the program that `start` returns

`StartProgram.streams`: a stream of the witness has fewer than `2 ^ 32` entries. The input has one area for the entries of all its streams, and the
shim refuses an area of `2 ^ 32` or more (`WordArea`, `AreaOk`).
-/

namespace ProverAsm.Model.End

open ProverAsm.Statement ProverX64V3Clmul.Shim

public section

/-- **`start`'s program has streams of fewer than `2 ^ 32` entries.** -/
theorem _root_.ProverX64V3Clmul.Shim.StartProgram.streams {x : Input} {program : ProverAsm.Model.Shim.Program} (hv : ValidInput x)
    (h : StartProgram x program) : ∀ w ∈ program.decoded.witness, w.2.length < 2 ^ 32 := by
  obtain ⟨-, -, hwit, -⟩ := h.context hv
  obtain ⟨A, _, _, _, _, _, _, _, _, _, henc, -, ⟨-, -, -, -, -, -, hE, -⟩, -⟩ := h
  intro w hw
  rw [hwit] at hw
  have hs : (w.2.map List.length).Sublist (x.adv.streams.flatMap (·.2.map List.length)) :=
    List.sublist_flatten_of_mem (List.mem_map_of_mem hw)
  have hl := hs.length_le
  rw [← henc.2.2.2.2.1, List.length_map] at hl
  exact Nat.lt_of_le_of_lt hl hE.1

end

#guard_axioms ProverX64V3Clmul.Shim.StartProgram.streams

end ProverAsm.Model.End
