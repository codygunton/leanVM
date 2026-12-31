module

public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverAsm.Runtime.X64.EnvLookup.Env
public import ProverAsm.Witness.Place.Lists
public import ProverAsm.Witness.CallHost
public import ProverAsm.Witness.ColdLib
public import ProverAsm.Witness.Place.Entry
import ProverAsm.Runtime.LibcWitness.Pinned.Getenv
import ProverAsm.Witness.PlaceCells
import ProverAsm.Heavy

/-!
# The linked facts of the host whose library makes no thread (x86-64)

`host2` (`Witness/ColdLib.lean`) has the functions and the data windows of `Place.All`'s host, and another library after them. Here are the facts of it that the end
theorem and the state at the call ask for: each function of the statement's two lists is placed (`list2`, `more2`), the addresses (`hostFacts2`, `windows2`), each step
keeps the direction flag (`dfKept2`), and `getenv` returns null (`getenv2`). They are proved as for `Place.All`, whose checks of the functions are used again.
-/

namespace ProverAsm.Witness.ColdLib

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Statement.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Witness ProverAsm.Witness.CallHost ProverAsm.Witness.Place ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Entry
open ProverAsm.Witness.PlaceHost ProverAsm.Witness.LibHost ProverAsm.Witness.CallLabels ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.Lists (ofBus ofCommit ofExecute ofField ofIsa ofKeccak ofKeccakGkr ofNtt ofPool ofProve ofRuntime ofStd ofTranscript ofVerifier ofWhir ofWitness)

public section

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-! ## The placed functions -/

/-- The functions of a list are placed, if their code is that of functions of the host. -/
theorem placed_of2 {A : List (String × Program)} {B : List Fn} (h : A.map (·.2) = B.map (·.code)) (hB : ∀ f ∈ B, f ∈ functions) :
    ∀ f ∈ A, ∃ k, Placed f.2 k := fun f hf ↦ by
  have h1 : f.2 ∈ B.map (·.code) := h ▸ List.mem_map.2 ⟨f, hf, rfl⟩
  obtain ⟨g, hg, e⟩ := List.mem_map.1 h1
  rw [← e]
  exact placed2 (hB g hg)

/-- A function of a list of the host's functions, with some left out, is one of the host's. -/
local macro "list_mem " d:ident h:ident : tactic => `(tactic| (
  unfold $d at $h:ident
  repeat replace $h := List.mem_of_mem_eraseIdx $h
  try simp only [List.mem_append] at $h:ident
  unfold functions
  simp only [List.mem_append]
  tauto))

theorem busFns2 : ∀ f ∈ busFns, ∃ k, Placed f.2 k := placed_of2 (B := ofBus) rfl fun f h ↦ by
  list_mem ofBus h

theorem commitFns2 : ∀ f ∈ commitFns, ∃ k, Placed f.2 k := placed_of2 (B := ofCommit) rfl fun f h ↦ by
  list_mem ofCommit h

theorem executeFns2 : ∀ f ∈ executeFns, ∃ k, Placed f.2 k := placed_of2 (B := ofExecute) rfl fun f h ↦ by
  list_mem ofExecute h

theorem fieldFns2 : ∀ f ∈ fieldFns, ∃ k, Placed f.2 k := placed_of2 (B := ofField) rfl fun f h ↦ by
  list_mem ofField h

theorem isaFns2 : ∀ f ∈ isaFns, ∃ k, Placed f.2 k := placed_of2 (B := ofIsa) rfl fun f h ↦ by
  list_mem ofIsa h

theorem keccakFns2 : ∀ f ∈ keccakFns, ∃ k, Placed f.2 k := placed_of2 (B := ofKeccak) rfl fun f h ↦ by
  list_mem ofKeccak h

theorem keccakGkrFns2 : ∀ f ∈ keccakGkrFns, ∃ k, Placed f.2 k := placed_of2 (B := ofKeccakGkr) rfl fun f h ↦ by
  list_mem ofKeccakGkr h

theorem nttFns2 : ∀ f ∈ nttFns, ∃ k, Placed f.2 k := placed_of2 (B := ofNtt) rfl fun f h ↦ by
  list_mem ofNtt h

theorem poolFns2 : ∀ f ∈ poolFns, ∃ k, Placed f.2 k := placed_of2 (B := ofPool) rfl fun f h ↦ by
  list_mem ofPool h

theorem proveFns2 : ∀ f ∈ proveFns, ∃ k, Placed f.2 k := placed_of2 (B := ofProve) rfl fun f h ↦ by
  list_mem ofProve h

theorem runtimeFns2 : ∀ f ∈ runtimeFns, ∃ k, Placed f.2 k := placed_of2 (B := ofRuntime) rfl fun f h ↦ by
  list_mem ofRuntime h

theorem stdFns2 : ∀ f ∈ stdFns, ∃ k, Placed f.2 k := placed_of2 (B := ofStd) rfl fun f h ↦ by
  list_mem ofStd h

theorem transcriptFns2 : ∀ f ∈ transcriptFns, ∃ k, Placed f.2 k := placed_of2 (B := ofTranscript) rfl fun f h ↦ by
  list_mem ofTranscript h

theorem verifierFns2 : ∀ f ∈ verifierFns, ∃ k, Placed f.2 k := placed_of2 (B := ofVerifier) rfl fun f h ↦ by
  list_mem ofVerifier h

theorem whirFns2 : ∀ f ∈ whirFns, ∃ k, Placed f.2 k := placed_of2 (B := ofWhir) rfl fun f h ↦ by
  list_mem ofWhir h

theorem witnessFns2 : ∀ f ∈ witnessFns, ∃ k, Placed f.2 k := placed_of2 (B := ofWitness) rfl fun f h ↦ by
  list_mem ofWitness h

/-- **Each function of the first list is in the program.** -/
theorem list2 : ListPlaced := fun f h ↦ by
  obtain ⟨l, hl, h⟩ := List.mem_flatten.1 h
  simp only [proverDirs, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact busFns2 f h
  · exact commitFns2 f h
  · exact executeFns2 f h
  · exact fieldFns2 f h
  · exact isaFns2 f h
  · exact keccakFns2 f h
  · exact keccakGkrFns2 f h
  · exact nttFns2 f h
  · exact poolFns2 f h
  · exact proveFns2 f h
  · exact runtimeFns2 f h
  · exact stdFns2 f h
  · exact transcriptFns2 f h
  · exact verifierFns2 f h
  · exact whirFns2 f h
  · exact witnessFns2 f h

/-- **Each function of the second list is in the program.** -/
theorem more2 : MorePlaced := by
  unfold MorePlaced proverFunctionsMore
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h ↦ absurd h List.not_mem_nil⟩
  · exact placed2 (f := Place.Verifier2.fMapBTreeMap) (by unfold functions; simp [Place.Verifier2.fns])
  · exact placed2 (f := Place.Verifier2.fPairDriftsortMain) (by unfold functions; simp [Place.Verifier2.fns])
  · exact placed2 (f := Place.Verifier2.fSortByClosure0) (by unfold functions; simp [Place.Verifier2.fns])
  · exact placed2 (f := Place.Verifier2.fSortByClosure02) (by unfold functions; simp [Place.Verifier2.fns])
  · exact placed2 (f := Place.Verifier2.fSortByClosure03) (by unfold functions; simp [Place.Verifier2.fns])
  · exact placed2 (f := Place.Verifier2.fSortByClosure04) (by unfold functions; simp [Place.Verifier2.fns])
  · exact placed2 (f := Place.Runtime1.fEnvVarInner) (by unfold functions; simp [Place.Runtime1.fns])
  · exact placed2 (f := Place.Runtime1.fStderrWriteStr) (by unfold functions; simp [Place.Runtime1.fns])
  · exact placed2 (f := Place.Runtime1.fStderrWriteAll) (by unfold functions; simp [Place.Runtime1.fns])
  · exact placed2 (f := Place.Runtime1.fLockContended) (by unfold functions; simp [Place.Runtime1.fns])
  · exact placed2 (f := Place.Runtime1.fFmtRefString) (by unfold functions; simp [Place.Runtime1.fns])
  · exact placed2 (f := Place.Runtime1.fFmtLowerHex) (by unfold functions; simp [Place.Runtime1.fns])
  · exact placed2 (f := Place.Runtime1.fThreadInitDrop) (by unfold functions; simp [Place.Runtime1.fns])
  · exact placed2 (f := Place.Runtime1.fThreadInnerDropSlow) (by unfold functions; simp [Place.Runtime1.fns])

theorem prove2 : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k :=
  proveFns2 (ProverX64V3Clmul.Prove.LeanvmProverProve.entryLabel, _) (List.mem_of_getElem? (i := 10) rfl)

theorem execution2 : ∃ k, Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k :=
  proveFns2 (ProverX64V3Clmul.Prove.CpuProveExecution.entryLabel, _) (List.mem_of_getElem? (i := 1) rfl)

/-! ## The addresses -/

/-- **Each label of the image has its window.** -/
theorem windows2 : CallWindows := fun _ hl ↦ lib_data _ _ _ labels2 hl

/-- The labels of the thread-locals' offsets and of the GOT slots have their addresses. -/
theorem cells2 {l : Label} {k : Nat} (h : (l, k) ∈ cellsAt) : addrOf l = BitVec.ofNat 64 k :=
  lib_cell (cells := Place.Cells.fns) (rest := functions) _ _ _ labels2 (by decide +kernel) h

/-- The targets with no code are labels of this library too. -/
theorem stubs2_in : ∀ l ∈ stubLabels, l ∈ progLabels lib2 := by decide +kernel

theorem near2 {l : Label} (h : l ∈ progLabels (joined functions) ∨ l ∈ progLabels lib2) : (addrOf l).toNat < 2 ^ 31 := by
  refine lib_near _ _ _ labels2 labels_len ?_
  rw [progLabels_append]
  refine h.elim (fun h ↦ List.mem_append_left _ (labels_code ?_)) fun h ↦ List.mem_append_right _ h
  unfold codes
  rw [joined_append, progLabels_append]
  exact List.mem_append_right _ h

theorem cxa2_in : "__cxa_thread_atexit_impl" ∈ progLabels lib2 := by decide +kernel

/-- **The host has all addresses that the entry needs.** -/
theorem hostFacts2 : EntryProve.HostFacts slotOf (startOf cellsAt) where
  data l hl := (windows2 l (prove_mem hl)).trans (congrArg _ (idx_prove hl))
  few := prove_few
  slot l hl := ⟨cells2 (slots_in l hl).1, (slots_in l hl).2⟩
  slots := slots_total
  cell c hc := ⟨cells2 (locals_in.1 c hc), locals_low c hc⟩
  cells := locals_in.2
  near j hj l hl := by
    obtain ⟨l', hl', e⟩ := List.mem_map.mp (targets_all j hj l hl)
    obtain rfl := labelKey_inj e
    exact near2 ((List.mem_append.mp hl').imp (targets_in l') (stubs2_in l'))
  cxa h := by
    have h1 := lib_after (Nat.le_trans (joined_bytes codes) size_ok) few_ok lib2_size labels2 cxa2_in
    rw [show addrOf "__cxa_thread_atexit_impl" = 0 from h] at h1
    exact absurd h1 (by decide)

/-! ## The library -/

theorem lib2_noDf : lib2.all noDf = true := by decide +kernel

/-- **Each step of the host keeps the direction flag.** -/
theorem dfKept2 : DfKept :=
  dfKept_of_noDf host2 (show (placeProg codes callLabels ++ lib2).all noDf = true from place_noDf codes_noDf lib2_noDf)

/-- **`getenv` returns null.** -/
theorem getenv2 (rt : Runtime) (S : Nat) : GetenvDbgProfSpec rt S :=
  let ⟨_, h⟩ := getenv_in
  getenv_anyHost h rt S

end

#guard_axioms list2
#guard_axioms more2
#guard_axioms hostFacts2
#guard_axioms dfKept2
#guard_axioms getenv2

end ProverAsm.Witness.ColdLib
