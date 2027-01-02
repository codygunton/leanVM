module

public import ProverAsm.Contract.Prove.Cut
public import ProverAsm.Contract.Prove.LayoutStops
public import Bridge.ProverX64V3Clmul.Code.Witness.LayoutLayoutOf
import ProverAsm.Heavy

/-!
# The named ends of `layout_of`

`layoutStage k`: the allocations of `layout_of`'s code at `k`, each by its function and its return address, and the functions of the prover
that it calls. `LayoutOfNamed`: `layout_of` returns with its postcondition, or is at a named stop of this stage.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

variable [Host]

/-- **The stage of `layout_of`**, its code at `k`: its own allocations, computed from the code, and its callees, each with a refused allocation
as its only end (`stageOf`). -/
def layoutStage (k : Nat) : Stage :=
  Cut.stageOf ProverX64V3Clmul.Witness.LayoutLayoutOf.code k 0 ProverX64V3Clmul.Witness.LayoutLayoutOf.code.length

/-- **`layout_of`'s contract with the cause of each stop**: a call returns with its postcondition, or is at a named stop of `layoutStage k`
for the run from its entry. No panic of the prover is one. -/
def LayoutOfNamed (k : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ logBc logMem rows m, LayoutOfFormatPre rt S σ logBc logMem rows m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ LayoutOfPost rt S σ logBc logMem rows m st.data) ∨
      StageStop (layoutStage k) ⟨m, Kraken.label! layoutOfLabel⟩ st) ⟨m, Kraken.label! layoutOfLabel⟩

end

public section

variable [Host] {rt : Runtime} {S k : Nat} {s0 st : MachineState}

/-- **A stop of `stageOf` is at the entry of a failed allocation**, for a code that calls no function of `dtorFns`. -/
theorem stageOf_abort {F : List Directive} {lo hi : Nat} (h : StageStop (Cut.stageOf F k lo hi) s0 st) (hd : Cut.dtorsOf F lo hi = []) : AllocAbort st := by
  cases h with
  | lib mem at_ ans =>
    obtain ⟨c, -, hc⟩ := List.mem_filterMap.mp mem
    obtain ⟨f, -, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact at_.elim (fun h ↦ .of_raw h.1 h.2.1 h.2.2) fun h ↦ .of_alloc h.1 h.2
  | sub mem call entry ends =>
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp mem
    exact ends.2
  | claim mem => exact absurd mem List.not_mem_nil
  | record mem =>
    have h : _ ∈ Cut.dtorsOf F lo hi := mem
    rw [hd] at h
    cases h

/-- A call of an allocation is one of the stage. -/
theorem stageOf_lib {F : List Directive} {lo hi j : Nat} {l f : Label} {fails : BitVec 64 → Prop}
    (hl : Cut.allocOf.lookup l = some (f, fails)) (h : (j, l) ∈ (callsIn F lo hi).map fun c ↦ (c.1, c.2.getD "")) :
    (⟨f, Host.addrOf (k + (j + 1)), fails, Cut.RefusedExit, fun _ _ ↦ True⟩ : LibSite) ∈ (Cut.stageOf F k lo hi).libs :=
  List.mem_filterMap.mpr ⟨_, h, by simp only [hl, Option.map_some]⟩

/-- A function that the code calls and that is no stop entry is a callee of the stage. -/
theorem stageOf_sub {F : List Directive} {lo hi : Nat} {l : Label}
    (h : l ∈ (((callsIn F lo hi).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup) :
    SubSite.place l AllocAbort ∈ (Cut.stageOf F k lo hi).subs := List.mem_map.mpr ⟨l, h, rfl⟩

/-- A named stop of `layout_of` is at the entry of a failed allocation. -/
theorem layoutStage_abort (h : StageStop (layoutStage k) s0 st) : AllocAbort st := stageOf_abort h (by decide +kernel)

/-- **The named contract gives the one without causes.** -/
theorem LayoutOfNamed.alloc (h : LayoutOfNamed k rt S) : LayoutOfAllocSpec rt S := fun σ b c d m hm ↦
  (h σ b c d m hm).mono fun _ h ↦ h.imp_right layoutStage_abort

end

#guard_axioms stageOf_abort
#guard_axioms stageOf_lib
#guard_axioms stageOf_sub
#guard_axioms layoutStage_abort
#guard_axioms LayoutOfNamed.alloc

end ProverAsm.Contract.Prove.EntryImage
