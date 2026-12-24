module

public import ProverAsm.Prove.Exec.Recut
public import ProverAsm.Prove.Exec.G5.Cuts

/-!
# G5's refinement cuts (B2.7)

A call leaf reaches a cut whose words hold the callee's memory results as ghosts; the walk from there starts at the
same directive with literals. Each lemma here refines the one into the other (`At2.recut`), given the ghosts' values
from the callee's postcondition.
-/

namespace ProverAsm.Prove.Exec.G5

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

omit [Host] in
/-- `c4873`'s words are `c4873r`'s with its memory result's literal. -/
theorem c4873_recutOk : recutOk c4873r.words c4873.words [(.var 24, .lit 3)] = true := by
  decide +kernel

/-- **After `powers`** (4873): the count, its memory result, is `3`: from `c4873r` to `c4873`. -/
theorem c4873_of_r (hA : At2 k m0 fsz Out H c4873r P g st) (h24 : g 24 = 3#64) :
    At2 k m0 fsz Out H c4873 P g st :=
  At2.recut hA (ws := c4873.words) rfl c4873_recutOk fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    exact h24

end

end ProverAsm.Prove.Exec.G5
