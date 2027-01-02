module

public import ProverAsm.Contract.Prove.Cut
public import ProverAsm.Runtime.X64.Reach
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
import ProverAsm.Heavy

/-!
# The recursive prover's stage

`recStage`: the recursive prover's stage, its code at `k`: its own allocations, and the functions that it calls, with a refused allocation as their end, and for `rows`, `with_message` and
`LigeroWitness::open` the C library's end too. `rec_sub`, `rec_memory`: such an end is one of the stage's named stops.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.Cut
open ProverX64V3Clmul.Runtime (AllocAbort MemoryAbort)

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

private theorem stageOf_memory {F : List Directive} {lo hi i : Nat} {l : Label} {c : MachineState} (hl : l ∈ (((callsIn F lo hi).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup)
    (hi' : (i, some l) ∈ callsIn F lo hi) (hd : l ∈ dtorFns) (hr : Reaches s0 c) (hc : c.pc = Kraken.label! l) (h : Reaches c st) (ha : MemoryAbort st) : StageStop (stageOf F k lo hi) s0 st :=
  .call (stageOf_sub hl) (mem_dtorsOf hi' hd) hr hc h ha

omit [Host] in
/-- A function that the code calls at directive `i`. To decide this is much cheaper than to decide the membership itself. -/
theorem callee_of_site {l : Label} (i : Nat) (h : (i, some l) ∈ callsIn recCode 0 recCode.length) (hs : decide (l ∉ stopEntries ∧ '@' ∉ l.toList) = true) : l ∈ recCallees :=
  List.mem_dedup.mpr (List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨_, h, rfl⟩, hs⟩)

/-- **A refused allocation inside a function that the code calls** is a named stop. -/
theorem rec_sub {l : Label} {c : MachineState} (hl : l ∈ recCallees) (hr : Reaches s0 c) (hc : c.pc = Kraken.label! l) (h : Reaches c st) (ha : AllocAbort st) : StageStop (recStage k) s0 st :=
  .sub (d := SubSite.place l AllocAbort) (stageOf_sub hl) hr hc ⟨h, ha⟩

/-- **An end for want of memory inside a function that the code calls at directive `i`**, one of `dtorFns`, is a named stop. -/
theorem rec_memory {l : Label} {c : MachineState} (hl : l ∈ recCallees) (i : Nat) (hi : (i, some l) ∈ callsIn recCode 0 recCode.length) (hd : l ∈ dtorFns) (hr : Reaches s0 c) (hc : c.pc = Kraken.label! l)
    (h : Reaches c st) (ha : MemoryAbort st) : StageStop (recStage k) s0 st := stageOf_memory hl hi hd hr hc h ha

end

end ProverAsm.Whir.Rec.Kit
