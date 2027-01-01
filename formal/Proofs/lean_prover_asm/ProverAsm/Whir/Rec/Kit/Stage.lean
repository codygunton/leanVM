module

public import ProverAsm.Contract.Prove.Cut
public import ProverAsm.Runtime.X64.Reach
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
import ProverAsm.Heavy

/-!
# The recursive prover's stage

`recStage`: the recursive prover's stage, its code at `k`: its own allocations, and the functions that it calls, with a refused allocation as their only end. `rec_sub`: such an end is one of the
stage's named stops.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.Cut
open ProverX64V3Clmul.Runtime (AllocAbort)

set_option linter.unusedSectionVars false

@[expose] public section

abbrev recCode : List Directive := ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code

/-- **The recursive prover's stage**, its code at `k`. -/
def recStage [Host] (k : Nat) : Stage := stageOf recCode k 0 recCode.length

/-- The functions of the prover that the code calls and that are no stop entries. -/
def recCallees : List Label := (((callsIn recCode 0 recCode.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup

end

public section

variable [Host] {k : Nat} {s0 st : MachineState}

private theorem stageOf_sub {F : List Directive} {lo hi : Nat} {l : Label} (hl : l ∈ (((callsIn F lo hi).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup) :
    SubSite.place l AllocAbort ∈ (stageOf F k lo hi).subs := List.mem_map.mpr ⟨l, hl, rfl⟩

omit [Host] in
/-- A function that the code calls at directive `i`. To decide this is much cheaper than to decide the membership itself. -/
theorem callee_of_site {l : Label} (i : Nat) (h : (i, some l) ∈ callsIn recCode 0 recCode.length) (hs : decide (l ∉ stopEntries ∧ '@' ∉ l.toList) = true) : l ∈ recCallees :=
  List.mem_dedup.mpr (List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨_, h, rfl⟩, hs⟩)

/-- **A refused allocation inside a function that the code calls** is a named stop. -/
theorem rec_sub {l : Label} {c : MachineState} (hl : l ∈ recCallees) (hr : Reaches s0 c) (hc : c.pc = Kraken.label! l) (h : Reaches c st) (ha : AllocAbort st) : StageStop (recStage k) s0 st :=
  .sub (d := SubSite.place l AllocAbort) (stageOf_sub hl) hr hc ⟨h, ha⟩

end

end ProverAsm.Whir.Rec.Kit
