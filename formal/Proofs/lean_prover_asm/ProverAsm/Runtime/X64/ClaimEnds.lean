module

public import ProverAsm.Runtime.X64.StageStop
public import ProverAsm.Runtime.X64.AllocStop
public import Elf.X64.Sym.Access
import ProverAsm.Heavy

/-!
# The ends of a dispatch's claims: a failed allocation, its call named

The pool's contract (`DrainSpecMachine`) takes the set of the claims' stops. Where each of them ends the process, no dispatch raises a
claim's panic again (`StopsOk`). `ClaimNull calls` is such a set: a claim stops only where one of `calls` has failed.

- `claimNull_ok`: a dispatch's claims may have these stops, if each exit is a failed allocation's (`AllocExits`);
- `ClaimNull.of_run`: the stop from a run that starts at the failed call's return;
- `eventually_reachesAcc`: a confined run ends at a state that its start reaches.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- **Each exit of `calls` is the stop of a failed allocation.** -/
def AllocExits [Host] (calls : List LibSite) : Prop := ∀ s ∈ calls, ∀ st, s.exit st → Host.refuses → AllocStop st

end

public section

/-! ## The stops end the process -/

/-- A failed allocation ends the process. -/
theorem AllocStop.abortStop [Host] {st : MachineState} (h : AllocStop st) : AbortStop st := by
  rcases h.1 with h | h
  · exact .inl ⟨_, by simp [handleAllocErrorLabel, abortEntries], h⟩
  · exact .inr h

variable [Host] {calls calls' : List LibSite} {st : MachineState}

theorem ClaimNull.alloc (hc : AllocExits calls) (h : ClaimNull calls st) : AllocStop st :=
  let ⟨s, hs, _, _, _, _, he, hr⟩ := h
  hc s hs st he hr

theorem ClaimNull.mono (hc : ∀ s ∈ calls, s ∈ calls') (h : ClaimNull calls st) : ClaimNull calls' st :=
  let ⟨s, hs, h⟩ := h
  ⟨s, hc s hs, h⟩

/-- **A dispatch's claims may have these stops**, and none is the entry of `resume_unwind`'s case of `StopsOk`. -/
theorem claimNull_ok (hc : AllocExits calls) : StopsOk (ClaimNull calls) :=
  ⟨fun _ h ↦ (h.alloc hc).atStop, .inl fun _ h ↦ (h.alloc hc).abortStop⟩

/-! ## The run from the failed call's return -/

omit [Host] in
/-- The results of an effect tree's confined run are among the results of each run of the tree. -/
private theorem allAcc_meet {Rd Wr : BitVec 64 → Prop} {mid R : MachineState → Prop} {e : Effects} (h : e.AllAcc Rd Wr mid)
    (hR : ∀ st, mid st → (∀ Q : MachineState → Prop, e.All Q → Q st) → R st) : e.AllAcc Rd Wr R := by
  induction e with
  | done a => exact hR a h fun _ hq ↦ hq
  | @undefined _ _ cont ih => exact fun v ↦ ih v (h v) fun st h1 h2 ↦ hR st h1 fun Q hq ↦ h2 Q (hq v)
  | require_read_access sp cont ih => exact ⟨h.1, ih () h.2 hR⟩
  | require_write_access sp cont ih => exact ⟨h.1, ih () h.2 hR⟩
  | require_exec_access p cont ih => exact ih () h hR
  | _ => exact h.elim

/-- **A confined run from `s` ends at a state that `s` reaches.** -/
theorem eventually_reachesAcc {Rd Wr : BitVec 64 → Prop} {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1Acc Rd Wr Host.exe) Q s) : Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ Q st ∧ Reaches s st) s := by
  induction h with
  | done s hq => exact .done _ ⟨hq, .refl s⟩
  | step s mid hs _ ih =>
    by_cases hl : Host.library.entry s.pc
    · -- The machine's own step stands still there.
      exact ih s (step1_lib hl (Kraken.Effects.AllAcc.all hs))
    exact .step _ (fun st ↦ mid st ∧ ∀ Q : MachineState → Prop, _root_.step1 Host.exe s Q → Q st) (allAcc_meet hs fun _ h1 h2 ↦ ⟨h1, h2⟩) fun st h ↦
      (ih st h.1).monoR fun _ h' ↦ ⟨h'.1, .step ⟨_, .inr ⟨hl, Kraken.Effects.AllAcc.all hs⟩⟩
        (fun Q hQ ↦ h.2 Q (hQ.resolve_left fun hx ↦ hl hx.1).2) h'.2⟩

/-- The stops of claims that may register a destructor are stop entries. -/
theorem ClaimStop.atStop (hc : AllocExits calls) (h : ClaimStop calls st) : AtStop st := h.elim (fun h ↦ (h.alloc hc).atStop) fun h ↦ ⟨"abort", List.mem_cons_self, h⟩

/-- **No claim's panic is a stop**, where the claims may register a destructor. -/
theorem claimStop_ok (hc : AllocExits calls) : StopsOk (ClaimStop calls) :=
  ⟨fun _ h ↦ h.atStop hc, .inl fun _ h ↦ h.elim (fun h ↦ (h.alloc hc).abortStop) fun h ↦ .inl ⟨_, by simp [abortEntries], h⟩⟩

/-- The stops of claims that may register a destructor are stop entries. -/
theorem ClaimStop.atStop (hc : AllocExits calls) (h : ClaimStop calls st) : AtStop st := h.elim (fun h ↦ (h.alloc hc).atStop) fun h ↦ ⟨"abort", List.mem_cons_self, h⟩

/-- **No claim's panic is a stop**, where the claims may register a destructor. -/
theorem claimStop_ok (hc : AllocExits calls) : StopsOk (ClaimStop calls) :=
  ⟨fun _ h ↦ h.atStop hc, .inl fun _ h ↦ h.elim (fun h ↦ (h.alloc hc).abortStop) fun h ↦ .inl ⟨_, by simp [abortEntries], h⟩⟩

/-- **The stop after the failed call `s`**, from a run of the code alone that starts at the call's return. -/
theorem ClaimNull.of_run {Rd Wr : BitVec 64 → Prop} {s : LibSite} (hs : s ∈ calls) (hpc : st.pc = s.ret) (h0 : s.fails (reg st.data .rax)) (hR : Host.refuses)
    (h : Eventually (step1Acc Rd Wr Host.exe) s.exit st) : Eventually (step1Acc Rd Wr Host.exe) (ClaimNull calls) st :=
  (eventually_reachesAcc h).monoR fun _ ⟨h, hr⟩ ↦ ⟨s, hs, st, hpc, h0, hr, h, hR⟩

end

end ProverAsm.Runtime

#guard_axioms ProverAsm.Runtime.claimNull_ok
#guard_axioms ProverAsm.Runtime.eventually_reachesAcc
#guard_axioms ProverAsm.Runtime.ClaimNull.of_run
