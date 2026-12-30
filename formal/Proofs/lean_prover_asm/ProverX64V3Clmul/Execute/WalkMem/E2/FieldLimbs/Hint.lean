module

public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Chain
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks

/-!
# `walk::<Mem>`'s `FieldLimbs` handler (x86-64): `HintOk`

`hintOk_fieldLimbs`: from `HintPre` at the handler's entry (`.LBB484_146`, `jtTarget 0 13 = 893`),
`HintPost`. The entry (`entry_step`: the assert's panic, or the value's cell), the cell past
`MAX_CELLS` (`err_step`) or `Mem::get` and `run`'s check (`get_step`), the run past `MAX_CELLS`
(`err2_step`) or the limbs (`limb0_step`).

The callees are hypotheses: `Mem`'s grow, conflict and spread (`WalkMem/Callees.lean`) and
`ExecError::new`; the one-cell put is `put_cell`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)

@[expose] public section

/-- **`FieldLimbs`' handler** (`RHint`'s tag `13`), given the callees' contracts. -/
theorem hintOk_fieldLimbs [Host] {K : MemWalkKit} {rt : Runtime} {S : Nat}
    (hG : MemGrowSpec rt S) (hC : MemConflictSpec rt S) (hSp : MemSpreadSpec rt S)
    (hE : ExecErrorNewAllocSpec rt S) : HintOk K rt S 13 := by
  intro k hpl c s L i n hp sp h sid m hK hrt hS ht H
  subst hK hrt hS
  obtain ⟨value, base, len, rfl⟩ : ∃ value base len, h = .fieldLimbs value base len := by
    cases h <;> simp [hintTag] at ht
    exact ⟨_, _, _, rfl⟩
  refine (entry_step hpl H).bind fun st0 h0 ↦ ?_
  rcases h0 with hstop | hA
  · exact .done _ (.inr hstop)
  obtain ⟨-, -, -, -, -, -, -, hpc0⟩ := id hA
  rcases hpc0 with ⟨hpc0, hlt⟩ | ⟨hpc0, hge⟩
  · refine (get_step hpl H hA hpc0 hlt).bind fun st1 h1 ↦ ?_
    rcases h1 with hstop | hW
    · exact .done _ (.inr hstop)
    obtain ⟨-, -, -, -, -, -, -, -, hpc1⟩ := id hW
    rcases hpc1 with ⟨hpc1, hle⟩ | ⟨hpc1, hgt⟩
    · exact limb0_step hpl hG hC hSp H.on hlt hW hpc1 hle H.wf.2
    · exact err2_step hpl hE babyBlocksPos H hlt hW hpc1 hgt
  · exact err_step hpl hE babyBlocksPos H hA hpc0 hge

#guard_axioms hintOk_fieldLimbs

end

end ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs
