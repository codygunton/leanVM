module

public import ProverX64V3Clmul.Shim.ProveExec.Recut
public import ProverX64V3Clmul.Shim.ProveExec.G2.Cuts

/-!
# G2's refinement cuts (B2.7)

A call leaf reaches a cut whose words hold the callee's memory results as ghosts; the walk from there starts at the
same directive with literals. Each lemma here refines the one into the other (`At2.recut`), given the ghosts' values
from the callee's postcondition.
-/

namespace ProverX64V3Clmul.Shim.ProveExec.G2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

omit [Host] in
/-- `c2982`'s words are `c2982r`'s with its memory results' literals. -/
theorem c2982_recutOk : recutOk c2982r.words c2982.words [(.var 60, .lit 0), (.var 61, .lit 0)] = true := by
  decide +kernel

/-- **After `FiatShamirState::new`'s `duplex`** (2982): the state's count and ground, the call's memory results, are
`0` (nothing waiting, no ground): from `c2982r` to `c2982`. -/
theorem c2982_of_r (hA : At2 k m0 fsz Out H c2982r P g st) (h60 : g 60 = 0#64) (h61 : g 61 = 0#64) :
    At2 k m0 fsz Out H c2982 P g st :=
  At2.recut hA (ws := c2982.words) rfl c2982_recutOk fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact h60
    · exact h61

omit [Host] in
/-- `c3146`'s words are `c3146r`'s with its memory results' literals. -/
theorem c3146_recutOk : recutOk c3146r.words c3146.words [(.var 61, .lit 0), (.var 60, .lit 0)] = true := by
  decide +kernel

/-- **After the fifth scalar's `duplex`** (3146): the count and the ground, the call's memory results, are `0`: from
`c3146r` to `c3146`. -/
theorem c3146_of_r (hA : At2 k m0 fsz Out H c3146r P g st) (h60 : g 60 = 0#64) (h61 : g 61 = 0#64) :
    At2 k m0 fsz Out H c3146 P g st :=
  At2.recut hA (ws := c3146.words) rfl c3146_recutOk fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact h61
    · exact h60

end

end ProverX64V3Clmul.Shim.ProveExec.G2
