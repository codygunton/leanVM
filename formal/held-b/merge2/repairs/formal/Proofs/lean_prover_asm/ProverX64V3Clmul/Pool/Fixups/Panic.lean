module

public import ProverX64V3Clmul.Pool.Fixups.Common

/-!
# The fixups trampoline's walks never panic (x86-64)

`walk_good`: a walk whose leaves are good ones, or panics each under a condition that does not hold of the start, reaches a good leaf.
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02
open ProverAsm.Runtime (EnvIn walk_casesIn)

public section

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-- **A walk whose leaves are dead panics or good**: from a machine state the walk's start describes, where no condition of `D` holds,
the machine reaches `R` when it does from each good leaf. -/
theorem walk_good (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf} {D : List (SBool × Bool)}
    {good : Leaf → Bool} (hw : run code (jumpTable code) cuts i S = some lv)
    (hshape : lv.all (fun lf ↦ deadLeaf D lf || (good lf && nonCall lf.stop)) = true)
    {m st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vars : Nat → BitVec 64}
    {ret : BitVec 64} (hwf : (fenv m st rs ro vars ret).WFRo) {pc : Int64}
    (hpc : pc = Host.addrOf (k + i)) (hm : Match (fenv m st rs ro vars ret) S st)
    (hin : EnvIn Rd Wr (fenv m st rs ro vars ret)) (hD : ∀ x ∈ D, x.1.eval (fenv m st rs ro vars ret) ≠ x.2)
    {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, good lf = true → ∀ st', lf.Holds (fenv m st rs ro vars ret) k st' →
      Eventually (step1Acc Rd Wr Host.exe) R st') :
    Eventually (step1Acc Rd Wr Host.exe) R ⟨st, pc⟩ := by
  have hlf : ∀ lf ∈ lv, deadLeaf D lf = true ∨ (good lf = true ∧ nonCall lf.stop = true) :=
    fun lf h ↦ by
      have := List.all_eq_true.mp hshape lf h
      simpa [Bool.or_eq_true, Bool.and_eq_true] using this
  refine walk_casesIn hp hw hwf hin (fun lf h ↦ ?_) hpc hm fun lf h st' hh ↦ ?_
  · rcases hlf lf h with hpl | ⟨-, hnc⟩
    · simp only [deadLeaf, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hpl
      obtain ⟨⟨j, -, hj⟩, -⟩ := hpl
      rw [hj]
      trivial
    · cases hs : lf.stop <;> rw [hs] at hnc <;> simp_all [nonCall, Stop.RetOk]
  · rcases hlf lf h with hpl | ⟨hg, -⟩
    · obtain ⟨x, hx, hxD⟩ := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp hpl).2
      exact absurd (mem_of_allOf hh.2.1 hx) (hD x (List.contains_iff_mem.mp hxD))
    · exact cont lf h hg st' hh

end

end ProverX64V3Clmul.Pool.Fixups
