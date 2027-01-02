module

public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverAsm.Witness.Place.All
public import ProverAsm.Witness.Place.Lists
import ProverAsm.Heavy

/-!
# The two lists of placed functions, on each host that has the package's functions

`list_of`, `more_of`: a host with the code of each function of `Place.All.functions` has all functions of `ListPlaced` and of `MorePlaced`.
-/

namespace ProverAsm.Witness.PlacedLists

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Statement.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Witness ProverAsm.Witness.Place ProverAsm.Witness.Place.All ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost
open ProverAsm.Witness.Place.Lists (ofBus ofCommit ofExecute ofField ofIsa ofKeccak ofKeccakGkr ofNtt ofPool ofProve ofRuntime ofStd ofTranscript ofVerifier ofWhir ofWitness)

public section

variable [Host] (hP : ∀ f ∈ functions, ∃ k, Placed f.code k)
include hP

/-- The functions of a list are placed, if their code is that of functions of the host. -/
theorem placed_of {A : List (String × Program)} {B : List Fn} (h : A.map (·.2) = B.map (·.code)) (hB : ∀ f ∈ B, f ∈ functions) :
    ∀ f ∈ A, ∃ k, Placed f.2 k := fun f hf ↦ by
  have h1 : f.2 ∈ B.map (·.code) := h ▸ List.mem_map.2 ⟨f, hf, rfl⟩
  obtain ⟨g, hg, e⟩ := List.mem_map.1 h1
  rw [← e]
  exact hP g (hB g hg)

/-- A function of a list of the host's functions, with some left out, is one of the host's. -/
local macro "list_mem " d:ident h:ident : tactic => `(tactic| (
  unfold $d at $h:ident
  repeat replace $h := List.mem_of_mem_eraseIdx $h
  try simp only [List.mem_append] at $h:ident
  unfold functions
  simp only [List.mem_append]
  tauto))

theorem busFns_of : ∀ f ∈ busFns, ∃ k, Placed f.2 k := placed_of hP (B := ofBus) rfl fun f h ↦ by
  list_mem ofBus h

theorem commitFns_of : ∀ f ∈ commitFns, ∃ k, Placed f.2 k := placed_of hP (B := ofCommit) rfl fun f h ↦ by
  list_mem ofCommit h

theorem executeFns_of : ∀ f ∈ executeFns, ∃ k, Placed f.2 k := placed_of hP (B := ofExecute) rfl fun f h ↦ by
  list_mem ofExecute h

theorem fieldFns_of : ∀ f ∈ fieldFns, ∃ k, Placed f.2 k := placed_of hP (B := ofField) rfl fun f h ↦ by
  list_mem ofField h

theorem isaFns_of : ∀ f ∈ isaFns, ∃ k, Placed f.2 k := placed_of hP (B := ofIsa) rfl fun f h ↦ by
  list_mem ofIsa h

theorem keccakFns_of : ∀ f ∈ keccakFns, ∃ k, Placed f.2 k := placed_of hP (B := ofKeccak) rfl fun f h ↦ by
  list_mem ofKeccak h

theorem keccakGkrFns_of : ∀ f ∈ keccakGkrFns, ∃ k, Placed f.2 k := placed_of hP (B := ofKeccakGkr) rfl fun f h ↦ by
  list_mem ofKeccakGkr h

theorem nttFns_of : ∀ f ∈ nttFns, ∃ k, Placed f.2 k := placed_of hP (B := ofNtt) rfl fun f h ↦ by
  list_mem ofNtt h

theorem poolFns_of : ∀ f ∈ poolFns, ∃ k, Placed f.2 k := placed_of hP (B := ofPool) rfl fun f h ↦ by
  list_mem ofPool h

theorem proveFns_of : ∀ f ∈ proveFns, ∃ k, Placed f.2 k := placed_of hP (B := ofProve) rfl fun f h ↦ by
  list_mem ofProve h

theorem runtimeFns_of : ∀ f ∈ runtimeFns, ∃ k, Placed f.2 k := placed_of hP (B := ofRuntime) rfl fun f h ↦ by
  list_mem ofRuntime h

theorem stdFns_of : ∀ f ∈ stdFns, ∃ k, Placed f.2 k := placed_of hP (B := ofStd) rfl fun f h ↦ by
  list_mem ofStd h

theorem transcriptFns_of : ∀ f ∈ transcriptFns, ∃ k, Placed f.2 k := placed_of hP (B := ofTranscript) rfl fun f h ↦ by
  list_mem ofTranscript h

theorem verifierFns_of : ∀ f ∈ verifierFns, ∃ k, Placed f.2 k := placed_of hP (B := ofVerifier) rfl fun f h ↦ by
  list_mem ofVerifier h

theorem whirFns_of : ∀ f ∈ whirFns, ∃ k, Placed f.2 k := placed_of hP (B := ofWhir) rfl fun f h ↦ by
  list_mem ofWhir h

theorem witnessFns_of : ∀ f ∈ witnessFns, ∃ k, Placed f.2 k := placed_of hP (B := ofWitness) rfl fun f h ↦ by
  list_mem ofWitness h

/-- **Each function of the first list is in the program.** -/
theorem list_of : ListPlaced := fun f h ↦ by
  obtain ⟨l, hl, h⟩ := List.mem_flatten.1 h
  simp only [proverDirs, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact busFns_of hP f h
  · exact commitFns_of hP f h
  · exact executeFns_of hP f h
  · exact fieldFns_of hP f h
  · exact isaFns_of hP f h
  · exact keccakFns_of hP f h
  · exact keccakGkrFns_of hP f h
  · exact nttFns_of hP f h
  · exact poolFns_of hP f h
  · exact proveFns_of hP f h
  · exact runtimeFns_of hP f h
  · exact stdFns_of hP f h
  · exact transcriptFns_of hP f h
  · exact verifierFns_of hP f h
  · exact whirFns_of hP f h
  · exact witnessFns_of hP f h

/-- **Each function of the second list is in the program.** -/
theorem more_of : MorePlaced := by
  unfold MorePlaced proverFunctionsMain
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ h ↦ absurd h List.not_mem_nil⟩
  · exact hP Place.Verifier2.fMapBTreeMap (by unfold functions; simp [Place.Verifier2.fns])
  · exact hP Place.Verifier2.fPairDriftsortMain (by unfold functions; simp [Place.Verifier2.fns])
  · exact hP Place.Verifier2.fSortByClosure0 (by unfold functions; simp [Place.Verifier2.fns])
  · exact hP Place.Verifier2.fSortByClosure02 (by unfold functions; simp [Place.Verifier2.fns])
  · exact hP Place.Verifier2.fSortByClosure03 (by unfold functions; simp [Place.Verifier2.fns])
  · exact hP Place.Verifier2.fSortByClosure04 (by unfold functions; simp [Place.Verifier2.fns])
  · exact hP Place.Runtime1.fEnvVarInner (by unfold functions; simp [Place.Runtime1.fns])
  · exact hP Place.Runtime1.fStderrWriteStr (by unfold functions; simp [Place.Runtime1.fns])
  · exact hP Place.Runtime1.fStderrWriteAll (by unfold functions; simp [Place.Runtime1.fns])
  · exact hP Place.Runtime1.fLockContended (by unfold functions; simp [Place.Runtime1.fns])
  · exact hP Place.Runtime1.fFmtRefString (by unfold functions; simp [Place.Runtime1.fns])
  · exact hP Place.Runtime1.fFmtLowerHex (by unfold functions; simp [Place.Runtime1.fns])
  · exact hP Place.Runtime1.fThreadInitDrop (by unfold functions; simp [Place.Runtime1.fns])
  · exact hP Place.Runtime1.fThreadInnerDropSlow (by unfold functions; simp [Place.Runtime1.fns])
  · exact hP Place.Runtime1.fLazyKeyLazyInit (by unfold functions; simp [Place.Runtime1.fns])
  · exact hP Place.Runtime1.fDropBoxFnOnceSlice (by unfold functions; simp [Place.Runtime1.fns])
  · exact hP Place.Runtime1.fVecVecU8GrowOne (by unfold functions; simp [Place.Runtime1.fns])
  · exact hP Place.Runtime1.fSpanDrop (by unfold functions; simp [Place.Runtime1.fns])
  · exact hP Place.Runtime1.fEnteredSpanDrop (by unfold functions; simp [Place.Runtime1.fns])
  · exact hP Place.Runtime1.fThreadCellInitClosure (by unfold functions; simp [Place.Runtime1.fns])
  · exact hP Place.Runtime1.fAbortInternal (by unfold functions; simp [Place.Runtime1.fns])
  · exact hP Place.Verifier1.fKeccakOutputWordWindows (by unfold functions; simp [Place.Verifier1.fns])
  · exact hP Place.Verifier1.fKeccakInputWordWindows (by unfold functions; simp [Place.Verifier1.fns])

end

#guard_axioms list_of
#guard_axioms more_of

end ProverAsm.Witness.PlacedLists
