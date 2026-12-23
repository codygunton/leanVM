module

public import ProverX64V3Clmul.Shim.Start.PhaseA

/-!
# `start`'s phase B: the names, in the model

On the input `InputWith` spells, `start`'s model runs its eight `area` checks to `pure ()`
(`areas_eq`) and decodes the names to the input's (`decodeNames_eq`), so its run through the names
(`toNames`) consumes one oracle answer, the names' `Vec`'s allocation: `true` gives the names
(`toNames_true`), `false` the status `ALLOC_FAILED` (`toNames_false`). `start` is `toNames`, then
`afterNames` on the names (`start_names`).
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open ProverAsm.Model.Shim ProverAsm.Model.Execute ProverAsm.Model.End

@[expose] public section

/-- **`start` past the names**: the instructions' `Vec`, the instructions, their `pc`s' check, the
map's `Vec`, the hint lists, then the rest (`restF`). -/
def afterNames (hd : Header) (ct : Contents) (names : List String) : Dec ProverAsm.Model.Shim.Program := do
  reserve
  let prog ← (ct.instructions.mapM decodeOp : Except Nat (List Op))
  let lists ← checkPcs prog.length ct.hints none 0
  reserve
  let _ := lists
  let r ← groupHints names [] ct.hints ct.armSizes ct.hints.length
  restF hd ct names prog r

/-- **`start` in two**: through the names, then past them. -/
theorem start_names (hd : Header) (ct : Contents) :
    start hd ct = toNames hd ct >>= afterNames hd ct := by
  rw [start_eq]
  unfold toGroup toOps afterNames
  simp only [bind_assoc, pure_bind]

/-- An `area` check that passes. -/
theorem area_pass {p n al : Nat} (hn : n < 2 ^ 32) (hp : n ≠ 0 → p ≠ 0 ∧ p % al = 0) :
    area p n al = pure () := by
  unfold area
  by_cases h0 : n = 0
  · simp [h0]
  · have := hp h0
    have h32 : ¬ 4294967296 ≤ n := by omega
    simp [h32, h0, this.1, this.2]

section
variable [Host] {c : SC}

/-- Area `j`'s check passes, its alignment `1` for the names' bytes (area `3`), else `8`. -/
theorem area_j (h : SHyp c) {j : Nat} (hj : j < 8) (al : Nat) (h3 : j = 3 → al = 1)
    (h8 : j ≠ 3 → al = 8) : area (c.ptr j) (c.cnt j) al = pure () := by
  obtain ⟨h1, h2⟩ := area_ok h hj
  refine area_pass h1 fun h0 ↦ ⟨(h2 h0).1, ?_⟩
  by_cases e : j = 3
  · rw [h3 e]
    exact Nat.mod_one _
  · rw [h8 e]
    exact (h2 h0).2 e

/-- **The eight `area` checks pass** on the input. -/
theorem areas_eq (h : SHyp c) : areas c.hd = pure () := by
  have a0 : area c.pI c.A.instructions.length 8 = pure () :=
    area_j h (j := 0) (by decide) 8 (by decide) fun _ ↦ rfl
  have a1 : area c.pH c.A.hints.length 8 = pure () :=
    area_j h (j := 1) (by decide) 8 (by decide) fun _ ↦ rfl
  have a2 : area c.pA c.A.armSizes.length 8 = pure () :=
    area_j h (j := 2) (by decide) 8 (by decide) fun _ ↦ rfl
  have a3 : area c.pNB (ProverAsm.Statement.nameBytes c.A.names).length 1 = pure () :=
    area_j h (j := 3) (by decide) 1 (fun _ ↦ rfl) (by decide)
  have a4 : area c.pNL c.A.names.length 8 = pure () :=
    area_j h (j := 4) (by decide) 8 (by decide) fun _ ↦ rfl
  have a5 : area c.pS c.A.streams.length 8 = pure () :=
    area_j h (j := 5) (by decide) 8 (by decide) fun _ ↦ rfl
  have a6 : area c.pE c.A.entries.length 8 = pure () :=
    area_j h (j := 6) (by decide) 8 (by decide) fun _ ↦ rfl
  have a7 : area c.pV c.A.values.length 8 = pure () :=
    area_j h (j := 7) (by decide) 8 (by decide) fun _ ↦ rfl
  simp only [areas, SC.hd, Header.ofInput, a0, a1, a2, a3, a4, a5, a6, a7, pure_bind]

/-- The names decode from the input's byte counts and bytes. -/
theorem decodeNames_ct (c : SC) :
    decodeNames c.ct.nameLengths c.ct.nameBytes [] = Pure.pure c.A.names := by
  have := decodeNames_eq c.A.names []
  rw [List.nil_append] at this
  exact this

/-- **Through the names, the allocation granted**: the input's names. -/
theorem toNames_true (h : SHyp c) : Consumes (toNames c.hd c.ct) [true] (.ok c.A.names) := by
  unfold toNames
  rw [areas_eq h, pure_bind, decodeNames_ct c]
  exact Consumes.bind Consumes.reserve_true (Consumes.pure _)

/-- **Through the names, the allocation refused**: `ALLOC_FAILED`. -/
theorem toNames_false (h : SHyp c) : Consumes (toNames c.hd c.ct) [false] (.error allocFailed) := by
  unfold toNames
  rw [areas_eq h, pure_bind]
  exact Consumes.bind_error Consumes.reserve_false

end

end

end ProverX64V3Clmul.Shim.Start
