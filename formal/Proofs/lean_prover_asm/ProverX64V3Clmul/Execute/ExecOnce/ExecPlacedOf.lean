module

public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverX64V3Clmul.Execute.ExecOnce.OnceCodeOf
import ProverAsm.Heavy

/-!
# The executor's placed code from the lists of the ingested functions (x86-64)

- `execCode_sub`: `proverFunctions` has each body that `execCode_of_inventory` asks for;
- **`execCode_of_listPlaced`**: where each function of `proverFunctions` is in the program, `OnceCode`, `SegRunPlaced` and `ExtraPlaced` hold;
- **`execFns_of_listPlaced`**: so are `execute_once`, `segments::run`, `walk::<Mem>` and the two functions of the lookup of `DBG_PROF`.

These are the premises of `prove_published` on the executor's code. A body is found by its place in the list, as in `runCode`: no two bodies are compared.

**Open**: `ListPlaced` and `MorePlaced`, that the linked program has the functions of the two lists.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Statement.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverX64V3Clmul.Execute.SegRun.Top (SegRunPlaced segRunCode)

public section

/-- The body at place `j` of the directory at place `i`. -/
private theorem body_at (i j : Nat) {F : List (String × Program)} {l : String} {B : Program} (hF : proverDirs[i]? = some F) (hB : F[j]? = some (l, B)) :
    B ∈ proverFunctions.map Prod.snd :=
  List.mem_map.2 ⟨(l, B), List.mem_flatten.2 ⟨F, List.mem_of_getElem? hF, List.mem_of_getElem? hB⟩, rfl⟩

private theorem onceCode_sub : onceCode ⊆ proverFunctions.map Prod.snd := by
  simp only [onceCode, List.cons_subset]
  exact ⟨body_at 10 26 rfl rfl, body_at 10 24 rfl rfl, body_at 10 57 rfl rfl, body_at 10 46 rfl rfl, body_at 4 37 rfl rfl, body_at 10 17 rfl rfl,
    body_at 10 18 rfl rfl, body_at 10 25 rfl rfl, body_at 10 20 rfl rfl, body_at 10 19 rfl rfl, body_at 10 21 rfl rfl, body_at 10 23 rfl rfl,
    body_at 10 22 rfl rfl, body_at 2 0 rfl rfl, body_at 2 11 rfl rfl, body_at 11 0 rfl rfl, body_at 0 44 rfl rfl, body_at 10 13 rfl rfl,
    body_at 10 30 rfl rfl, body_at 4 38 rfl rfl, body_at 2 43 rfl rfl, body_at 2 40 rfl rfl, body_at 2 37 rfl rfl, body_at 2 48 rfl rfl,
    body_at 2 47 rfl rfl, body_at 3 5 rfl rfl, body_at 11 31 rfl rfl, body_at 3 3 rfl rfl, body_at 3 8 rfl rfl, body_at 2 53 rfl rfl,
    body_at 2 2 rfl rfl, body_at 2 23 rfl rfl, body_at 2 24 rfl rfl, body_at 2 72 rfl rfl, List.nil_subset _⟩

private theorem walkHintsCode_sub : WalkMem.walkHintsCode ⊆ proverFunctions.map Prod.snd := by
  simp only [WalkMem.walkHintsCode, List.cons_subset]
  exact ⟨body_at 2 43 rfl rfl, body_at 2 40 rfl rfl, body_at 2 37 rfl rfl, body_at 2 48 rfl rfl, body_at 2 47 rfl rfl, body_at 3 5 rfl rfl,
    body_at 11 31 rfl rfl, body_at 3 3 rfl rfl, body_at 3 8 rfl rfl, body_at 2 41 rfl rfl, body_at 2 42 rfl rfl, body_at 2 38 rfl rfl,
    body_at 2 39 rfl rfl, List.nil_subset _⟩

private theorem walkFmtCode_sub : WalkMem.walkFmtCode ⊆ proverFunctions.map Prod.snd := by
  simp only [WalkMem.walkFmtCode, List.cons_subset]
  exact ⟨body_at 10 26 rfl rfl, body_at 10 24 rfl rfl, body_at 10 57 rfl rfl, body_at 10 46 rfl rfl, body_at 4 37 rfl rfl, body_at 10 17 rfl rfl,
    body_at 10 18 rfl rfl, body_at 10 25 rfl rfl, body_at 10 20 rfl rfl, body_at 10 19 rfl rfl, body_at 10 21 rfl rfl, body_at 10 23 rfl rfl,
    body_at 10 22 rfl rfl, List.nil_subset _⟩

private theorem mergeFnCodes_sub : SegRun.Top.Merge.mergeFnCodes ⊆ proverFunctions.map Prod.snd := by
  simp only [SegRun.Top.Merge.mergeFnCodes, List.cons_subset]
  exact ⟨body_at 2 53 rfl rfl, body_at 2 54 rfl rfl, body_at 2 52 rfl rfl, body_at 2 55 rfl rfl, body_at 2 2 rfl rfl, body_at 11 30 rfl rfl,
    body_at 10 47 rfl rfl, body_at 10 13 rfl rfl, body_at 2 12 rfl rfl, body_at 11 0 rfl rfl, body_at 2 0 rfl rfl, body_at 10 26 rfl rfl,
    body_at 10 24 rfl rfl, body_at 10 57 rfl rfl, body_at 10 46 rfl rfl, body_at 4 37 rfl rfl, body_at 10 17 rfl rfl, body_at 10 18 rfl rfl,
    body_at 10 25 rfl rfl, body_at 10 20 rfl rfl, body_at 10 19 rfl rfl, body_at 10 21 rfl rfl, body_at 10 23 rfl rfl, body_at 10 22 rfl rfl,
    body_at 2 6 rfl rfl, body_at 4 42 rfl rfl, body_at 2 57 rfl rfl, body_at 2 1 rfl rfl, body_at 2 33 rfl rfl, body_at 2 70 rfl rfl,
    body_at 2 76 rfl rfl, List.nil_subset _⟩

private theorem extraCode_sub : extraCode ⊆ proverFunctions.map Prod.snd := by
  simp only [extraCode, List.cons_subset]
  exact ⟨body_at 2 15 rfl rfl, body_at 2 13 rfl rfl, body_at 2 60 rfl rfl, body_at 2 69 rfl rfl, body_at 11 27 rfl rfl, body_at 0 75 rfl rfl,
    body_at 2 28 rfl rfl, body_at 2 35 rfl rfl, body_at 2 59 rfl rfl, body_at 2 77 rfl rfl, body_at 2 78 rfl rfl, body_at 2 79 rfl rfl,
    body_at 4 42 rfl rfl, body_at 2 66 rfl rfl, body_at 3 5 rfl rfl, body_at 11 31 rfl rfl, body_at 4 37 rfl rfl, body_at 4 38 rfl rfl,
    body_at 0 44 rfl rfl, body_at 10 46 rfl rfl, body_at 10 26 rfl rfl, body_at 10 24 rfl rfl, body_at 10 57 rfl rfl, body_at 10 17 rfl rfl,
    body_at 10 18 rfl rfl, body_at 10 25 rfl rfl, body_at 10 20 rfl rfl, body_at 10 19 rfl rfl, body_at 10 21 rfl rfl, body_at 10 23 rfl rfl,
    body_at 10 22 rfl rfl, List.nil_subset _⟩

private theorem segRunCode_sub : segRunCode ⊆ proverFunctions.map Prod.snd := by
  simp only [segRunCode, WalkMem.walkMemCode, List.append_subset, List.cons_subset]
  exact ⟨⟨⟨⟨⟨body_at 2 16 rfl rfl, body_at 2 17 rfl rfl, body_at 2 53 rfl rfl, body_at 2 54 rfl rfl, body_at 2 52 rfl rfl, body_at 2 55 rfl rfl,
    body_at 2 51 rfl rfl, body_at 2 34 rfl rfl, body_at 2 71 rfl rfl, body_at 2 76 rfl rfl, body_at 2 2 rfl rfl, body_at 2 72 rfl rfl,
    body_at 11 25 rfl rfl, body_at 11 30 rfl rfl, body_at 10 47 rfl rfl, body_at 10 13 rfl rfl, body_at 2 49 rfl rfl, body_at 2 12 rfl rfl,
    body_at 11 0 rfl rfl, body_at 2 0 rfl rfl, body_at 2 50 rfl rfl, List.nil_subset _⟩, walkHintsCode_sub⟩, walkFmtCode_sub⟩, mergeFnCodes_sub⟩,
    body_at 2 27 rfl rfl, body_at 2 68 rfl rfl, body_at 2 58 rfl rfl, body_at 2 61 rfl rfl, body_at 2 62 rfl rfl, body_at 2 63 rfl rfl,
    body_at 2 64 rfl rfl, body_at 2 65 rfl rfl, body_at 2 44 rfl rfl, body_at 2 75 rfl rfl, List.nil_subset _⟩

/-- **The ingested functions have all bodies of the executor.** -/
theorem execCode_sub : onceCode ++ segRunCode ++ extraCode ⊆ proverFunctions.map Prod.snd :=
  List.append_subset.2 ⟨List.append_subset.2 ⟨onceCode_sub, segRunCode_sub⟩, extraCode_sub⟩

variable [Host]

/-- **The executor's three premises on placed code**, where the ingested functions are in the program. -/
theorem execCode_of_listPlaced (h : ListPlaced) : OnceCode ∧ SegRunPlaced ∧ ExtraPlaced := execCode_of_inventory execCode_sub h

/-- **The functions that the published run names by themselves** are in the program: `execute_once`, `segments::run`, `walk::<Mem>`, and `std::env::var`'s body and `getenv`'s
wrapper, of the lookup of `DBG_PROF`. `std::env::var`'s body is only in `proverFunctionsMore`. -/
theorem execFns_of_listPlaced (h : ListPlaced) (hm : MorePlaced) :
    (∃ k, Placed ExecuteExecuteOnce.code k) ∧ (∃ k, Placed SegmentsRun.code k) ∧ (∃ k, Placed ExecuteMemMem.code k) ∧
      (∃ k, Placed Runtime.EnvVarInner.code k) ∧ ∃ k, Placed Runtime.Getenv0.code k := by
  have key : ∀ {B : Program}, B ∈ proverFunctions.map Prod.snd → ∃ k, Placed B k := fun hB ↦ by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hB
    exact h f hf
  exact ⟨key (body_at 2 8 rfl rfl), key (body_at 2 67 rfl rfl), key (body_at 2 18 rfl rfl),
    hm (Runtime.EnvVarInner.entryLabel, _) (List.mem_of_getElem? (i := 6) rfl), key (body_at 10 29 rfl rfl)⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.execCode_sub
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.execCode_of_listPlaced
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.execFns_of_listPlaced
