module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Frame
public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Cuts
public import ProverAsm.Contract.Prove.Cut
import ProverAsm.Heavy

/-!
# The ends of the stretch from the table sumcheck to the Keccak reduction

`Refused`: the stretch's one other end, a refused allocation that the code names between 5290 and 6326: of `malloc` or `__rust_alloc` (`refused_lib`), or inside a function that it calls there (`refused_sub`).
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables

@[expose] public section

/-- **The stretch's end at a refused allocation**, for the run from `s0`. -/
def Refused [Host] (k : Nat) (s0 st : MachineState) : Prop := StageStop (stageOf peCode k 5290 6326) s0 st

/-- The stretch's calls, each with its directive. -/
def lateCalls : List (Nat × Option Label) := callsIn peCode 5290 6326

/-- The functions that it calls and that may refuse an allocation. -/
def lateSubs : List Label := ((lateCalls.filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup

end

public section

set_option maxRecDepth 20000 in
/-- The stretch's calls of its own functions. -/
theorem stage_subs [Host] (k : Nat) : (stageOf peCode k 5290 6326).subs = lateSubs.map fun l ↦ SubSite.place l ProverX64V3Clmul.Runtime.AllocAbort := by
  unfold stageOf lateSubs lateCalls
  rfl

variable [Host] {k : Nat} {s0 st : MachineState}

set_option maxRecDepth 20000 in
/-- **A refused `malloc`**, the code then at `raw_vec::handle_error` with a layout. -/
theorem refused_malloc {i : Nat} (hi : (i, some "malloc@GOTPCREL") ∈ lateCalls) (hpc : st.pc = Kraken.label! handleL) (hdi : reg st.data .rdi = 8) (href : Host.refuses)
    (ha : AnsweredVia s0 "malloc" (Host.addrOf (k + (i + 1))) (· = 0) (fun _ _ ↦ True) st) : Refused k s0 st := by
  refine .lib (c := ⟨"malloc", Host.addrOf (k + (i + 1)), (· = 0), RefusedExit, fun _ _ ↦ True⟩) ?_ (.inl ⟨hpc, by rw [hdi]; decide, href⟩) ha
  show _ ∈ allocsOf peCode k 5290 6326
  unfold allocsOf sitesOf
  unfold lateCalls at hi
  refine List.mem_filterMap.mpr ⟨(i, "malloc@GOTPCREL"), List.mem_map.mpr ⟨_, hi, rfl⟩, ?_⟩
  have e : allocOf.lookup "malloc@GOTPCREL" = some ("malloc", (· = 0)) := by simp [allocOf]
  simp only [e, Option.map_some]

/-- **A refused allocation inside a function that the code calls.** -/
theorem refused_sub {l : Label} (hl : l ∈ lateSubs) {c : MachineState} (hc : Reaches s0 c) (hpc : c.pc = Kraken.label! l) (hr : Reaches c st) (ha : ProverX64V3Clmul.Runtime.AllocAbort st) : Refused k s0 st := by
  refine .sub (d := SubSite.place l ProverX64V3Clmul.Runtime.AllocAbort) ?_ hc hpc ⟨hr, ha⟩
  rw [stage_subs]
  exact List.mem_map.mpr ⟨l, hl, rfl⟩

omit [Host] in
theorem malloc_calls : ∀ i ∈ [5442, 5624, 5759, 5943], (i, some "malloc@GOTPCREL") ∈ lateCalls := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
