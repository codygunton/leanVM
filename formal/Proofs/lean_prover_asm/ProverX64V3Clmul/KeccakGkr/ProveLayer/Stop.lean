module

public import ProverAsm.Contract.Prove.Cut
public import ProverAsm.Runtime.X64.NullFrom
public import ProverAsm.Runtime.X64.Reach
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.PolyEvalNew
public meta import ProverAsm.Runtime.X64.CommitStage
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.PolyEvalNew
import ProverAsm.Heavy

/-!
# The named stops of `prove_layer`'s skip phase (x86-64)

`layerStage k`: the allocations that `prove_layer`'s code at `k` makes by name, and the prover's functions that it calls. A stop of the skip phase outside its dispatch is
`StageStop (layerStage k)`: one of its own allocations was refused, or one inside a function that it calls.

- `andReach`: a run may go on with the fact that the machine came to where it is;
- `layer_lib`: a refused allocation of the phase's own is a stop of the stage;
- `layer_eval`: one inside `PolyEval::new` is one.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- **The stage of `prove_layer`**, its code at `k`: its own allocations, computed from the code, and its callees, each with a refused allocation as its only end. -/
def layerStage [Host] (k : Nat) : Stage := Cut.stageOf ProverProveLayer.code k 0 ProverProveLayer.code.length

/-- The skip phase's own allocations: the workers' slots, the merged totals, the ternary points. -/
def skipAllocs : List (Nat × Label) := [(2481, "posix_memalign@GOTPCREL"), (2699, "calloc@GOTPCREL"), (2786, "calloc@GOTPCREL")]

end

public section

variable [Host] {k : Nat} {s s1 st : MachineState}

/-- **On from a state, with the run to it.** -/
theorem andReach {R : MachineState → Prop} (h : Eventually (step1 Host.exe) (fun s2 ↦ Reaches s s2 → Eventually (step1 Host.exe) R s2) s) :
    Eventually (step1 Host.exe) R s := (eventually_reaches h).bind fun _ ⟨h, hr⟩ ↦ h hr

/-- For any code `F`: its allocation at a directive is one of its stage. -/
theorem lib_mem {F : List Directive} {i : Nat} {l f : Label} {fails : BitVec 64 → Prop}
    (h : (i, l) ∈ (callsIn F 0 F.length).map fun c ↦ (c.1, c.2.getD "")) (hl : Cut.allocOf.lookup l = some (f, fails)) :
    (⟨f, Host.addrOf (k + (i + 1)), fails, Cut.RefusedExit, fun _ _ ↦ True⟩ : LibSite) ∈ (Cut.stageOf F k 0 F.length).libs :=
  List.mem_filterMap.mpr ⟨_, h, by simp only [hl, Option.map_some]⟩

/-- For any code `F`: a function that it calls is one of its stage. -/
theorem sub_mem {F : List Directive} {i : Nat} {l : Label} (h : (i, some l) ∈ callsIn F 0 F.length) (hl : l ∉ stopEntries ∧ '@' ∉ l.toList) :
    SubSite.place l AllocAbort ∈ (Cut.stageOf F k 0 F.length).subs :=
  List.mem_map.mpr ⟨_, List.mem_dedup.mpr (List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨_, h, rfl⟩, by simpa using hl⟩), rfl⟩

omit [Host] in
theorem skipAllocs_calls : ∀ c ∈ skipAllocs, c ∈ (callsIn ProverProveLayer.code 0 ProverProveLayer.code.length).map fun c ↦ (c.1, c.2.getD "") := by
  heavy_decide

/-- An allocation of the skip phase is one of the stage. -/
theorem layer_site {i : Nat} {l f : Label} {fails : BitVec 64 → Prop} (hi : (i, l) ∈ skipAllocs) (hl : Cut.allocOf.lookup l = some (f, fails)) :
    (⟨f, Host.addrOf (k + (i + 1)), fails, Cut.RefusedExit, fun _ _ ↦ True⟩ : LibSite) ∈ (layerStage k).libs := by
  unfold layerStage
  exact lib_mem (skipAllocs_calls _ hi) hl

omit [Host] in
/-- `PolyEval::new` is a function that the code calls. -/
theorem evalCall : (2783, some PolyEvalNew.entryLabel) ∈ callsIn ProverProveLayer.code 0 ProverProveLayer.code.length := by heavy_decide

theorem evalSite : SubSite.place PolyEvalNew.entryLabel AllocAbort ∈ (layerStage k).subs := by
  unfold layerStage
  exact sub_mem evalCall (by decide +kernel)

/-- **A refused allocation of the skip phase's own**: the call at directive `i` was entered at `c` and came back at `r` with a refusal, and the run went on to the exit. -/
theorem layer_lib {i : Nat} {l f : Label} {fails : BitVec 64 → Prop} (hi : (i, l) ∈ skipAllocs) (hl : Cut.allocOf.lookup l = some (f, fails))
    {c r : MachineState} (h1 : Reaches s c) (h2 : c.pc = Kraken.label! f) (h3 : retOf c.data = Host.addrOf (k + (i + 1))) (h4 : Reaches c r)
    (h5 : r.pc = retOf c.data) (h6 : rspOf r.data = rspOf c.data + 8#64) (h7 : fails (reg r.data .rax)) (h8 : Reaches r st)
    (h9 : Cut.RefusedExit st) : StageStop (layerStage k) s st :=
  .lib (layer_site hi hl) h9 ⟨c, r, ⟨h1, h2, h3⟩, h4, h5.trans h3, h6, h7, trivial, h8⟩

/-- **A refused allocation inside `PolyEval::new`.** -/
theorem layer_eval {c : MachineState} (h1 : Reaches s c) (h2 : c.pc = Kraken.label! PolyEvalNew.entryLabel) (h3 : Reaches c st) (h4 : AllocAbort st) :
    StageStop (layerStage k) s st :=
  .sub evalSite h1 h2 ⟨h3, h4⟩

/-- A stop of a later part of the run. -/
theorem layer_up (h : StageStop (layerStage k) s1 st) (hr : Reaches s s1) : StageStop (layerStage k) s st :=
  h.up hr (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.layer_lib
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.layer_eval
