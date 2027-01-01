import ProverAsm.Commit.X64.Keep.CalleesNamed
import ProverAsm.Heavy

/-!
# C5.05 (finish): `MerkleBuilder::finish` with the call that fails

`finish_specVia` proves `Deployment.C5.Target.C505Finish` (`c505_finish`). No text was fixed in advance for this row.
-/

namespace Deployment.C5.Target
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Commit.Room

/-- C5.05 (finish): `MerkleBuilder::finish`. The text was not fixed in advance.
Scope: "Merkle finish under the resize and entry conditions, not a proof of the actual window handoff."
Covered: the statement is `finish`'s contract (`FinishSpec`) for a batch width from `1` to `512`, from `realloc`'s and
`drop_in_place::<Progress>`'s contracts and a stack bound, with its stops named: `finish`'s `realloc` returned null (`finishStage`), or, if
a flag of a block is not set (`¬ FlagsSet`), any stop entry. In `commit_named`, the commitment from 3267 to 3673, the flags are set at the
call, and there the null answer is the only stop. -/
def C505Finish [Host] : Prop :=
  ∀ {k : Nat} {rt : Runtime} {S Sr : Nat}, Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code k →
    ReallocSpec rt Sr → Sr + 64 ≤ S → ProverAsm.Commit.X64.Finish.DropSpec rt S → ∀ {lanes : Nat}, 0 < lanes →
    lanes ≤ 512 → ∀ σ st np up ups fp m, FinishPre rt S lanes σ st np up ups fp m →
      Eventually (step1 Host.exe) (fun s ↦
        (s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ FinishPostCap rt S σ st np up ups fp m s.data ∧ s.data.df = false) ∨
          StageStop (finishStage k) ⟨m, Kraken.label! finishLabel⟩ s ∨ (AtStop s ∧ ¬ ProverAsm.Commit.X64.Finish.FlagsSet m.dmem fp))
        ⟨m, Kraken.label! finishLabel⟩

/-- **`finish`'s contract**, in the row's target. -/
theorem c505_finish [Host] : Deployment.C5.Target.C505Finish := by
  intro k rt S Sr hp hrea hS hdrop lanes hl0 hl σ st np up ups fp m hm
  refine (eventually_reaches (ProverAsm.Commit.X64.Finish.finish_specVia Weaker.rfl hp hS hdrop hl0 hl σ st np up ups fp m
    (reallocVia_from ⟨m, Kraken.label! finishLabel⟩ hrea
      (by have := (ProverAsm.Commit.X64.Finish.lenOf_pos (ProverAsm.Commit.X64.Finish.fpre_b hm)).1; omega)) hm)).mono
    fun s ⟨h, hr⟩ ↦ h.imp_right fun h ↦ ?_
  rcases h with h | ⟨r, hpc, hN, hrs, hfs⟩ | h
  · exact .inr h
  · exact .inl (ProverAsm.Commit.X64.Keep.allocStage_stop (l := "realloc") (d := 45) (by decide) hpc hN hrs hfs)
  · exact absurd hr h

#guard_axioms C505Finish
#guard_axioms c505_finish

end Deployment.C5.Target
