module

public import ProverX64V3Clmul.Execute.Frozen.P06.CompletedEvents
public import ProverX64V3Clmul.Execute.Frozen.P06.ExecutionSeed
public import ProverX64V3Clmul.Execute.Frozen.P06.SeedFixed
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverAsm.Heavy

/-!
# The code lists of the P.06 texts in the ingested functions of the pinned prover (x86-64)

`pinnedFns` is the list of the ingested functions of the pinned prover. It has each body that the frozen lists name (`startCode_seedCode_sub`, `workerCode_sub`), and those that they do not name
(`seedExtraCode_sub`, `extraCode_sub`, `randomCode_sub`).
-/

namespace Frozen.P06

open NativeRustcX64 ProverAsm.Statement.X64
open ProverX64V3Clmul
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top

public section

/-- **The ingested functions of the pinned prover that the hosts of the examples have**, both lists but the functions of
`proverFunctionsAside`. -/
@[expose] def pinnedFns : List (String × Program) := proverFunctions ++ proverFunctionsMain

/-- The body at place `j` of the directory at place `i`. -/
private theorem body_at (i j : Nat) {F : List (String × Program)} {l : String} {B : Program} (hF : proverDirs[i]? = some F) (hB : F[j]? = some (l, B)) :
    B ∈ pinnedFns.map Prod.snd :=
  List.mem_map.2 ⟨(l, B), List.mem_append_left _ (List.mem_flatten.2 ⟨F, List.mem_of_getElem? hF, List.mem_of_getElem? hB⟩), rfl⟩

/-- `std::env::var`'s body is in the second list. -/
private theorem more_mem : Runtime.EnvVarInner.code ∈ pinnedFns.map Prod.snd :=
  List.mem_map.2 ⟨(Runtime.EnvVarInner.entryLabel, _), List.mem_append_right _ (List.mem_of_getElem? (i := 6) rfl), rfl⟩

private theorem errorFormatCode_sub : errorFormatCode ⊆ pinnedFns.map Prod.snd := by
  simp only [errorFormatCode, List.cons_subset]
  exact ⟨body_at 10 26 rfl rfl, body_at 10 24 rfl rfl, body_at 10 57 rfl rfl, body_at 10 46 rfl rfl, body_at 10 17 rfl rfl, body_at 10 18 rfl rfl,
    body_at 10 25 rfl rfl, body_at 10 20 rfl rfl, body_at 10 19 rfl rfl, body_at 10 21 rfl rfl, body_at 10 23 rfl rfl, body_at 10 22 rfl rfl,
    List.nil_subset _⟩

private theorem dispatchCode_sub : dispatchCode ⊆ pinnedFns.map Prod.snd := by
  simp only [dispatchCode, List.cons_subset]
  exact ⟨body_at 8 10 rfl rfl, body_at 8 11 rfl rfl, body_at 8 12 rfl rfl, body_at 8 17 rfl rfl, body_at 8 18 rfl rfl, List.nil_subset _⟩

private theorem mergeCode_sub : mergeCode ⊆ pinnedFns.map Prod.snd := by
  simp only [mergeCode, List.append_subset, List.cons_subset]
  exact ⟨⟨body_at 2 53 rfl rfl, body_at 2 54 rfl rfl, body_at 2 52 rfl rfl, body_at 2 55 rfl rfl, body_at 2 51 rfl rfl, body_at 2 1 rfl rfl,
    body_at 2 2 rfl rfl, body_at 2 3 rfl rfl, body_at 2 4 rfl rfl, body_at 2 0 rfl rfl, body_at 2 57 rfl rfl, body_at 2 33 rfl rfl, body_at 2 70 rfl rfl,
    body_at 2 76 rfl rfl, body_at 2 12 rfl rfl, body_at 4 42 rfl rfl, body_at 4 37 rfl rfl, body_at 10 47 rfl rfl, body_at 10 13 rfl rfl,
    body_at 11 30 rfl rfl, body_at 11 0 rfl rfl, body_at 2 6 rfl rfl, List.nil_subset _⟩, errorFormatCode_sub⟩

private theorem walkCode_sub : walkCode ⊆ pinnedFns.map Prod.snd := by
  simp only [walkCode, List.append_subset, List.cons_subset]
  exact ⟨mergeCode_sub, body_at 2 38 rfl rfl, body_at 2 39 rfl rfl, body_at 2 37 rfl rfl, body_at 2 41 rfl rfl, body_at 2 44 rfl rfl, body_at 2 42 rfl rfl,
    body_at 4 27 rfl rfl, body_at 2 71 rfl rfl, body_at 2 49 rfl rfl, body_at 2 50 rfl rfl, body_at 2 72 rfl rfl, body_at 2 74 rfl rfl,
    body_at 2 75 rfl rfl, body_at 2 84 rfl rfl, body_at 2 17 rfl rfl, body_at 2 34 rfl rfl, body_at 2 47 rfl rfl, body_at 2 48 rfl rfl,
    body_at 2 43 rfl rfl, body_at 11 25 rfl rfl, body_at 11 31 rfl rfl, body_at 3 5 rfl rfl, body_at 3 3 rfl rfl, body_at 3 8 rfl rfl, List.nil_subset _⟩

/-- **The ingested functions have each body of the frozen `workerCode`.** -/
theorem workerCode_sub : workerCode ⊆ pinnedFns.map Prod.snd := by
  simp only [workerCode, List.append_subset, List.cons_subset]
  exact ⟨⟨walkCode_sub, dispatchCode_sub⟩, body_at 2 16 rfl rfl, body_at 2 68 rfl rfl, body_at 2 27 rfl rfl, body_at 2 30 rfl rfl, body_at 2 58 rfl rfl, body_at 2 40 rfl rfl,
    body_at 2 61 rfl rfl, body_at 2 62 rfl rfl, body_at 2 63 rfl rfl, body_at 2 64 rfl rfl, body_at 2 65 rfl rfl, body_at 2 66 rfl rfl, List.nil_subset _⟩

private theorem startCode_sub : startCode ⊆ pinnedFns.map Prod.snd := by
  simp only [startCode, List.cons_subset]
  exact ⟨body_at 9 6 rfl rfl, body_at 9 7 rfl rfl, body_at 9 9 rfl rfl, body_at 4 30 rfl rfl, body_at 4 29 rfl rfl, body_at 4 27 rfl rfl,
    body_at 4 32 rfl rfl, body_at 4 25 rfl rfl, body_at 4 2 rfl rfl, body_at 4 17 rfl rfl, body_at 4 20 rfl rfl, body_at 4 34 rfl rfl,
    body_at 4 37 rfl rfl, body_at 4 42 rfl rfl, body_at 10 49 rfl rfl, body_at 4 35 rfl rfl, body_at 4 38 rfl rfl, body_at 4 12 rfl rfl,
    body_at 4 4 rfl rfl, body_at 4 8 rfl rfl, body_at 4 9 rfl rfl, body_at 4 11 rfl rfl, body_at 13 3 rfl rfl, List.nil_subset _⟩

private theorem seedCode_sub : seedCode ⊆ pinnedFns.map Prod.snd := by
  simp only [seedCode, List.append_subset, List.cons_subset]
  exact ⟨⟨dispatchCode_sub, ⟨body_at 2 23 rfl rfl, body_at 2 24 rfl rfl, body_at 2 26 rfl rfl, body_at 2 13 rfl rfl, body_at 2 40 rfl rfl, body_at 2 37 rfl rfl,
    body_at 2 53 rfl rfl, body_at 2 0 rfl rfl, body_at 2 32 rfl rfl, body_at 2 76 rfl rfl, body_at 10 47 rfl rfl, body_at 10 13 rfl rfl,
    body_at 2 11 rfl rfl, body_at 2 64 rfl rfl, body_at 2 72 rfl rfl, body_at 2 2 rfl rfl, body_at 2 48 rfl rfl, body_at 2 47 rfl rfl, more_mem,
    body_at 10 29 rfl rfl, body_at 10 30 rfl rfl, body_at 4 27 rfl rfl, body_at 4 2 rfl rfl, body_at 4 38 rfl rfl, body_at 0 44 rfl rfl,
    body_at 3 5 rfl rfl, body_at 11 0 rfl rfl, body_at 11 31 rfl rfl, List.nil_subset _⟩⟩, errorFormatCode_sub⟩

/-- **The ingested functions have each body of the frozen `startCode` and `seedCode`.** -/
theorem startCode_seedCode_sub : startCode ++ seedCode ⊆ pinnedFns.map Prod.snd := List.append_subset.2 ⟨startCode_sub, seedCode_sub⟩

/-- **`h_extraBodies` is true of the pinned prover's list.** -/
theorem seedExtraCode_sub : seedExtraCode ⊆ pinnedFns.map Prod.snd := by
  simp only [seedExtraCode, List.cons_subset]
  exact ⟨body_at 3 15 rfl rfl, body_at 3 16 rfl rfl, body_at 3 17 rfl rfl, body_at 3 20 rfl rfl, body_at 4 5 rfl rfl, body_at 4 6 rfl rfl,
    body_at 4 7 rfl rfl, body_at 4 15 rfl rfl, body_at 4 19 rfl rfl, body_at 4 21 rfl rfl, body_at 4 22 rfl rfl, body_at 4 23 rfl rfl,
    body_at 4 24 rfl rfl, body_at 4 39 rfl rfl, body_at 9 2 rfl rfl, body_at 9 3 rfl rfl, body_at 9 4 rfl rfl, body_at 9 11 rfl rfl,
    body_at 9 12 rfl rfl, body_at 10 15 rfl rfl, body_at 13 16 rfl rfl, body_at 2 43 rfl rfl, body_at 3 3 rfl rfl, body_at 3 8 rfl rfl, List.nil_subset _⟩

/-- **`h_extraCode` is true of the pinned prover's list.** -/
theorem extraCode_sub : extraCode ⊆ pinnedFns.map Prod.snd := fun _ h ↦ by
  rw [pinnedFns, List.map_append]
  exact List.mem_append_left _ ((List.append_subset.1 ExecOnce.execCode_sub).2 h)

/-- **The pinned prover's list has the callees of `hashmap_random_keys`.** -/
theorem randomCode_sub : randomCode ⊆ pinnedFns.map Prod.snd := by
  simp only [randomCode, List.cons_subset]
  exact ⟨body_at 4 3 rfl rfl, body_at 10 9 rfl rfl, body_at 10 10 rfl rfl, body_at 10 32 rfl rfl, List.nil_subset _⟩

end

end Frozen.P06

#guard_axioms Frozen.P06.workerCode_sub
#guard_axioms Frozen.P06.startCode_seedCode_sub
#guard_axioms Frozen.P06.seedExtraCode_sub
#guard_axioms Frozen.P06.extraCode_sub
#guard_axioms Frozen.P06.randomCode_sub
