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
open ProverAsm.Contract.Prove.PlacedCode (ListPlacedBut MorePlaced)
open ProverX64V3Clmul.Execute.SegRun.Top (SegRunPlaced segRunCode)

public section

/-- The body `B` is in the list of the ingested functions, at a place that is not that of `drain` or of `prove_execution`. -/
private def InBut (B : Program) : Prop := ∃ (i j : Nat) (F : List (String × Program)) (l : String), proverDirs[i]? = some F ∧ F[j]? = some (l, B) ∧ (i, j) ≠ (8, 10) ∧ (i, j) ≠ (9, 1)

/-- The body at place `j` of the directory at place `i`. -/
private theorem body_at (i j : Nat) {F : List (String × Program)} {l : String} {B : Program} (hF : proverDirs[i]? = some F) (hB : F[j]? = some (l, B)) (h1 : (i, j) ≠ (8, 10) := by decide) (h2 : (i, j) ≠ (9, 1) := by decide) : InBut B :=
  ⟨i, j, F, l, hF, hB, h1, h2⟩

private theorem onceCode_sub : ∀ F ∈ onceCode, InBut F := by
  simp only [onceCode, List.forall_mem_cons]
  exact ⟨body_at 10 26 rfl rfl, body_at 10 24 rfl rfl, body_at 10 57 rfl rfl, body_at 10 46 rfl rfl, body_at 4 37 rfl rfl, body_at 10 17 rfl rfl,
    body_at 10 18 rfl rfl, body_at 10 25 rfl rfl, body_at 10 20 rfl rfl, body_at 10 19 rfl rfl, body_at 10 21 rfl rfl, body_at 10 23 rfl rfl,
    body_at 10 22 rfl rfl, body_at 2 0 rfl rfl, body_at 2 11 rfl rfl, body_at 11 0 rfl rfl, body_at 0 44 rfl rfl, body_at 10 13 rfl rfl,
    body_at 10 30 rfl rfl, body_at 4 38 rfl rfl, body_at 2 43 rfl rfl, body_at 2 40 rfl rfl, body_at 2 37 rfl rfl, body_at 2 48 rfl rfl,
    body_at 2 47 rfl rfl, body_at 3 5 rfl rfl, body_at 11 31 rfl rfl, body_at 3 3 rfl rfl, body_at 3 8 rfl rfl, body_at 2 53 rfl rfl,
    body_at 2 2 rfl rfl, body_at 2 23 rfl rfl, body_at 2 24 rfl rfl, body_at 2 72 rfl rfl, fun _ h ↦ absurd h List.not_mem_nil⟩

private theorem walkHintsCode_sub : ∀ F ∈ WalkMem.walkHintsCode, InBut F := by
  simp only [WalkMem.walkHintsCode, List.forall_mem_cons]
  exact ⟨body_at 2 43 rfl rfl, body_at 2 40 rfl rfl, body_at 2 37 rfl rfl, body_at 2 48 rfl rfl, body_at 2 47 rfl rfl, body_at 3 5 rfl rfl,
    body_at 11 31 rfl rfl, body_at 3 3 rfl rfl, body_at 3 8 rfl rfl, body_at 2 41 rfl rfl, body_at 2 42 rfl rfl, body_at 2 38 rfl rfl,
    body_at 2 39 rfl rfl, fun _ h ↦ absurd h List.not_mem_nil⟩

private theorem walkFmtCode_sub : ∀ F ∈ WalkMem.walkFmtCode, InBut F := by
  simp only [WalkMem.walkFmtCode, List.forall_mem_cons]
  exact ⟨body_at 10 26 rfl rfl, body_at 10 24 rfl rfl, body_at 10 57 rfl rfl, body_at 10 46 rfl rfl, body_at 4 37 rfl rfl, body_at 10 17 rfl rfl,
    body_at 10 18 rfl rfl, body_at 10 25 rfl rfl, body_at 10 20 rfl rfl, body_at 10 19 rfl rfl, body_at 10 21 rfl rfl, body_at 10 23 rfl rfl,
    body_at 10 22 rfl rfl, fun _ h ↦ absurd h List.not_mem_nil⟩

private theorem mergeFnCodes_sub : ∀ F ∈ SegRun.Top.Merge.mergeFnCodes, InBut F := by
  simp only [SegRun.Top.Merge.mergeFnCodes, List.forall_mem_cons]
  exact ⟨body_at 2 53 rfl rfl, body_at 2 54 rfl rfl, body_at 2 52 rfl rfl, body_at 2 55 rfl rfl, body_at 2 2 rfl rfl, body_at 11 30 rfl rfl,
    body_at 10 47 rfl rfl, body_at 10 13 rfl rfl, body_at 2 12 rfl rfl, body_at 11 0 rfl rfl, body_at 2 0 rfl rfl, body_at 10 26 rfl rfl,
    body_at 10 24 rfl rfl, body_at 10 57 rfl rfl, body_at 10 46 rfl rfl, body_at 4 37 rfl rfl, body_at 10 17 rfl rfl, body_at 10 18 rfl rfl,
    body_at 10 25 rfl rfl, body_at 10 20 rfl rfl, body_at 10 19 rfl rfl, body_at 10 21 rfl rfl, body_at 10 23 rfl rfl, body_at 10 22 rfl rfl,
    body_at 2 6 rfl rfl, body_at 4 42 rfl rfl, body_at 2 57 rfl rfl, body_at 2 1 rfl rfl, body_at 2 33 rfl rfl, body_at 2 70 rfl rfl,
    body_at 2 76 rfl rfl, fun _ h ↦ absurd h List.not_mem_nil⟩

private theorem extraCode_sub : ∀ F ∈ extraCode, InBut F := by
  simp only [extraCode, List.forall_mem_cons]
  exact ⟨body_at 2 15 rfl rfl, body_at 2 13 rfl rfl, body_at 2 60 rfl rfl, body_at 2 69 rfl rfl, body_at 11 27 rfl rfl, body_at 0 75 rfl rfl,
    body_at 2 28 rfl rfl, body_at 2 35 rfl rfl, body_at 2 59 rfl rfl, body_at 2 77 rfl rfl, body_at 2 78 rfl rfl, body_at 2 79 rfl rfl,
    body_at 4 42 rfl rfl, body_at 2 66 rfl rfl, body_at 3 5 rfl rfl, body_at 11 31 rfl rfl, body_at 4 37 rfl rfl, body_at 4 38 rfl rfl,
    body_at 0 44 rfl rfl, body_at 10 46 rfl rfl, body_at 10 26 rfl rfl, body_at 10 24 rfl rfl, body_at 10 57 rfl rfl, body_at 10 17 rfl rfl,
    body_at 10 18 rfl rfl, body_at 10 25 rfl rfl, body_at 10 20 rfl rfl, body_at 10 19 rfl rfl, body_at 10 21 rfl rfl, body_at 10 23 rfl rfl,
    body_at 10 22 rfl rfl, fun _ h ↦ absurd h List.not_mem_nil⟩

private theorem segRunCode_sub : ∀ F ∈ segRunCode, InBut F := by
  simp only [segRunCode, WalkMem.walkMemCode, List.forall_mem_append, List.forall_mem_cons]
  exact ⟨⟨⟨⟨⟨body_at 2 16 rfl rfl, body_at 2 17 rfl rfl, body_at 2 53 rfl rfl, body_at 2 54 rfl rfl, body_at 2 52 rfl rfl, body_at 2 55 rfl rfl,
    body_at 2 51 rfl rfl, body_at 2 34 rfl rfl, body_at 2 71 rfl rfl, body_at 2 76 rfl rfl, body_at 2 2 rfl rfl, body_at 2 72 rfl rfl,
    body_at 11 25 rfl rfl, body_at 11 30 rfl rfl, body_at 10 47 rfl rfl, body_at 10 13 rfl rfl, body_at 2 49 rfl rfl, body_at 2 12 rfl rfl,
    body_at 11 0 rfl rfl, body_at 2 0 rfl rfl, body_at 2 50 rfl rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, walkHintsCode_sub⟩, walkFmtCode_sub⟩, mergeFnCodes_sub⟩,
    body_at 2 27 rfl rfl, body_at 2 68 rfl rfl, body_at 2 58 rfl rfl, body_at 2 61 rfl rfl, body_at 2 62 rfl rfl, body_at 2 63 rfl rfl,
    body_at 2 64 rfl rfl, body_at 2 65 rfl rfl, body_at 2 44 rfl rfl, body_at 2 75 rfl rfl, fun _ h ↦ absurd h List.not_mem_nil⟩

private theorem execCode_but : ∀ F ∈ onceCode ++ segRunCode ++ extraCode, InBut F :=
  List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨onceCode_sub, segRunCode_sub⟩, extraCode_sub⟩

/-- **The ingested functions have all bodies of the executor.** -/
theorem execCode_sub : onceCode ++ segRunCode ++ extraCode ⊆ proverFunctions.map Prod.snd := fun F hF ↦
  let ⟨_, _, D, l, h1, h2, _, _⟩ := execCode_but F hF
  List.mem_map.2 ⟨(l, F), List.mem_flatten.2 ⟨D, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩, rfl⟩

variable [Host]

private theorem placed_but (h : ListPlacedBut) {B : Program} (hB : InBut B) : ∃ k, Placed B k :=
  let ⟨_, _, _, _, h1, h2, h3, h4⟩ := hB; h.at_ h1 h2 h3 h4

/-- **The executor's three premises on placed code**, where the ingested functions are in the program. -/
theorem execCode_of_listPlaced (h : ListPlacedBut) : OnceCode ∧ SegRunPlaced ∧ ExtraPlaced :=
  execCode_of_inventory (fns := (onceCode ++ segRunCode ++ extraCode).map fun F ↦ (("" : Kraken.Label), F)) (by rw [List.map_map]; exact fun F hF ↦ List.mem_map.2 ⟨F, hF, rfl⟩) fun f hf ↦ by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hf
    exact placed_but h (execCode_but F hF)

/-- **The functions that the published run names by themselves** are in the program: `execute_once`, `segments::run`, `walk::<Mem>`, and `std::env::var`'s body and `getenv`'s
wrapper, of the lookup of `DBG_PROF`. `std::env::var`'s body is only in `proverFunctionsMore`. -/
theorem execFns_of_listPlaced (h : ListPlacedBut) (hm : MorePlaced) :
    (∃ k, Placed ExecuteExecuteOnce.code k) ∧ (∃ k, Placed SegmentsRun.code k) ∧ (∃ k, Placed ExecuteMemMem.code k) ∧
      (∃ k, Placed Runtime.EnvVarInner.code k) ∧ ∃ k, Placed Runtime.Getenv0.code k := by
  exact ⟨placed_but h (body_at 2 8 rfl rfl), placed_but h (body_at 2 67 rfl rfl), placed_but h (body_at 2 18 rfl rfl),
    hm (Runtime.EnvVarInner.entryLabel, _) (List.mem_of_getElem? (i := 6) rfl), placed_but h (body_at 10 29 rfl rfl)⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.execCode_sub
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.execCode_of_listPlaced
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.execFns_of_listPlaced
