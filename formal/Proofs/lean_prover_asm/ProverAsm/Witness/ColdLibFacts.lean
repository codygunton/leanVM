module

public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverAsm.Runtime.X64.EnvLookup.Env
public import ProverAsm.Witness.PlacedLists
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

public section

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-! ## The placed functions -/

/-- **Each function of the first list is in the program.** -/
theorem list2 : ListPlaced := PlacedLists.list_of fun _ h ↦ placed2 h

/-- **Each function of the second list is in the program.** -/
theorem more2 : MorePlaced := PlacedLists.more_of fun _ h ↦ placed2 h

theorem prove2 : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k :=
  PlacedLists.proveFns_of (fun _ h ↦ placed2 h) (ProverX64V3Clmul.Prove.LeanvmProverProve.entryLabel, _) (List.mem_of_getElem? (i := 10) rfl)

theorem execution2 : ∃ k, Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k :=
  PlacedLists.proveFns_of (fun _ h ↦ placed2 h) (ProverX64V3Clmul.Prove.CpuProveExecution.entryLabel, _) (List.mem_of_getElem? (i := 1) rfl)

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
  dfKept_of_noDf host2 (fun _ h ↦ h) (show (placeProg codes callLabels ++ lib2).all noDf = true from place_noDf codes_noDf lib2_noDf)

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
