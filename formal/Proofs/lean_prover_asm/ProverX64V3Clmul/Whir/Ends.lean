module

public import ProverAsm.Runtime.X64.CommitStage
public import ProverAsm.Contract.Prove.Cut
public import ProverX64V3Clmul.Runtime.AllocAbort

/-!
# Contracts whose only ends are refused allocations of named calls (x86-64)

- `SpecOrStage G`: a run returns, or ends at a named stop of the stage `G` (`StageStop`): a call of `G` was refused.
- `allocEnds`: the stage of a code: its own allocations, read off the code, and its growing callees.
- `growSub`: a callee that grows a `Vec`, by its name: a run enters it and ends at an entry of a refused allocation. It does not name the allocator's call inside it.
- `SpecOrStage.orAbort`: such a contract gives `SpecOrAbort`, when each exit of the stage is an allocation failure's entry (`AllocStage`).
-/

namespace ProverX64V3Clmul.Whir

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.Cut (allocsOf RefusedExit)

@[expose] public section

/-- **A contract whose run returns or ends at a named stop of `G`.** -/
def SpecOrStage [Host] (G : Stage) (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ StageStop G ⟨m, entry⟩ st) ⟨m, entry⟩

/-- **A callee that grows a `Vec`**: its ends are the entries of a refused allocation. -/
def growSub [Host] (l : Label) : SubSite := SubSite.place l AllocAbort

/-- **The ends of the code `F` placed at `k`**: a refused allocation of one of its own calls, which are read off the code (`allocsOf`), or one inside the growing callees `ls`. -/
def allocEnds [Host] (F : List Directive) (k : Nat) (ls : List Label) : Stage := ⟨allocsOf F k 0 F.length, ls.map growSub, [], []⟩

/-- Every exit of the stage is an entry of a refused allocation. -/
structure AllocStage [Host] (G : Stage) : Prop where
  libs : ∀ s ∈ G.libs, ∀ st, s.exit st → AllocAbort st
  subs : ∀ d ∈ G.subs, ∀ c st, d.Ends c st → AllocAbort st
  disps : G.disps = []
  dtors : G.dtors = []

end

public section

variable [Host] {G : Stage} {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}

theorem AllocStage.abort (h : AllocStage G) {s0 st : MachineState} : StageStop G s0 st → AllocAbort st
  | .lib mem at_ _ => h.libs _ mem _ at_
  | .sub mem _ _ ends => h.subs _ mem _ _ ends
  | .claim mem _ _ _ _ => by rw [h.disps] at mem; cases mem
  | .record mem _ _ _ _ => by rw [h.dtors] at mem; cases mem

/-- **The form without the calls' names.** -/
theorem SpecOrStage.orAbort (h : SpecOrStage G entry P Q) (hG : AllocStage G) : SpecOrAbort entry P Q := fun m hm ↦
  (h m hm).mono fun _ h ↦ h.imp_right hG.abort

theorem allocEnds_ok (F : List Directive) (k : Nat) (ls : List Label) : AllocStage (allocEnds F k ls) where
  libs s hs st h := by
    obtain ⟨⟨i, l⟩, -, hl⟩ := List.mem_filterMap.mp hs
    obtain ⟨⟨f, r⟩, -, rfl⟩ := Option.map_eq_some_iff.mp hl
    exact (show RefusedExit st from h).elim (fun h ↦ .of_raw h.1 h.2.1 h.2.2) fun h ↦ .of_alloc h.1 h.2
  subs d hd c st h := by
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hd
    exact h.2
  disps := rfl
  dtors := rfl

/-- A stage of calls of the C library, each before a `raw_vec::handle_error`, and of growing callees. -/
theorem allocStage_ok (k : Nat) (calls : List (Label × Nat)) (ls : List Label) : AllocStage { allocStage k calls with subs := ls.map growSub } where
  libs s hs st h := by
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hs
    exact .of_raw h.1 h.2.1 h.2.2
  subs d hd c st h := by
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hd
    exact h.2
  disps := rfl
  dtors := rfl

/-- **A `malloc` of the code is a call of its stage.** -/
theorem malloc_mem {F : List Directive} {k i : Nat} {ls : List Label} (h : (i, some "malloc@GOTPCREL") ∈ callsIn F 0 F.length) :
    LibSite.c "malloc" (Host.addrOf (k + (i + 1))) RefusedExit ∈ (allocEnds F k ls).libs :=
  List.mem_filterMap.mpr ⟨(i, "malloc@GOTPCREL"), List.mem_map.mpr ⟨_, h, rfl⟩, rfl⟩

end

end ProverX64V3Clmul.Whir
