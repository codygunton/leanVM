module

public import ProverAsm.Contract.Prove.ImageProject
public import ProverAsm.Contract.Commit.Standard
public import ProverAsm.Witness.ImageWindows
public import Bridge.Elf.ElfWitness
import ProverAsm.Heavy
public meta import ProverAsm.Contract.Prove.ImageListsAll
public meta import ProverAsm.Witness.ImageWindows
public meta import Bridge.Elf.ElfWitness
public meta import ProverAsm.Contract.Commit.Standard
public meta import ProverAsm.Contract.Prove.ImageProject

/-!
# The combined witness, part 1: Prove's image has linked addresses

`prove_fits`: the lists of `proveImageAll` meet `Fits` for the windows of `idxAddr`. So `LinkOk proveImageAll` holds
under any labels at these addresses (`prove_linkOk`), and it holds at a host as soon as the host has them.

The checks run in the kernel, one for each list. Labels are compared by their numbers (`labelKey`). `FROBENIUS`'s table
has a length lemma, so no check evaluates its bytes.
-/

namespace ProverAsm.Witness.ImageWindows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open NativeRustc.ElfWitness (labelKey)
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- The labels of Prove's image. -/
def proveLabels : List Label := labels proveImageAll

/-- Each table of `ts` has at most `0x4000` bytes. -/
def Small (ts : List (Label × List UInt8)) : Prop := ∀ t ∈ ts, t.2.length ≤ 0x4000

theorem Small.append {ts ts' : List (Label × List UInt8)} (h : Small ts) (h' : Small ts') : Small (ts ++ ts') :=
  fun t ht => (List.mem_append.mp ht).elim (h t) (h' t)

theorem small_frobenius : Small Commit.X64.frobeniusTables := fun t ht => by
  obtain rfl := List.mem_singleton.mp ht
  show Commit.X64.frobeniusBytes.length ≤ 0x4000
  rw [ProverAsm.Contract.Commit.Standard.length_frobeniusBytes]
  decide

theorem small_start : Small startImage.tables := by unfold Small; decide +kernel

theorem small_run : Small runImageAll.tables := by
  refine ((small_frobenius.append ?_).append ?_).append ?_ <;> (unfold Small; decide +kernel)

theorem small_fill : Small Build.X64.tableFillTables := by
  refine Small.append (Small.append ?_ small_frobenius) ?_ <;> (unfold Small; decide +kernel)

theorem small_standard : Small Commit.X64.standardTables := by
  refine Small.append ?_ small_frobenius
  unfold Small
  decide +kernel

theorem small_table : Small Bus.tableRodata := by
  refine Small.append ?_ small_frobenius
  unfold Small
  decide +kernel

theorem small_callee : Small Whir.X64.calleeTables := by
  refine Small.append ?_ small_frobenius
  unfold Small
  decide +kernel

theorem small_only : Small proveOnlyAll.tables := by
  unfold proveOnlyAll
  iterate 23 refine Small.append ?_ ?_
  all_goals first
    | exact small_fill
    | exact small_standard
    | exact small_table
    | exact small_callee
    | (unfold Small; decide +kernel)

theorem small_prove : Small proveImageAll.tables :=
  ((small_start.append fun _ h => absurd h List.not_mem_nil).append small_run).append small_only

/-- Two lists of labels with no number in common have no label in common. -/
theorem not_mem_of_keys {L L' : List Label} (h : ∀ k ∈ L.map labelKey, k ∉ L'.map labelKey) {l : Label} (hl : l ∈ L) :
    l ∉ L' := fun hl' => h _ (List.mem_map.mpr ⟨l, hl, rfl⟩) (List.mem_map.mpr ⟨l, hl', rfl⟩)

/-- No writable static has the label of a read-only object. -/
theorem prove_off : ∀ k ∈ (proveImageAll.statics.map (·.1)).map labelKey,
    k ∉ (fixedLabels proveImageAll).map labelKey := by
  heavy_decide

/-- No `tls_index` has the label of a read-only object. -/
theorem prove_tlsOff : ∀ k ∈ proveImageAll.tls.map labelKey, k ∉ (readOnlyLabels proveImageAll).map labelKey := by
  heavy_decide

/-- Prove's image has two groups: the Merkle sink's, and `stack_offsets`' constant pools. -/
theorem mem_groups {g : List (Label × List UInt8) × List (Label × Nat)} (hg : g ∈ proveImageAll.groups) :
    g = sinkGroup ∨ g = (stackPools, []) := by
  rcases List.mem_cons.mp (show g ∈ [sinkGroup, (stackPools, [])] from hg) with h | h
  · exact .inl h
  · exact .inr (List.mem_singleton.mp h)

/-- **Prove's lists fit the windows.** -/
theorem prove_fits : Fits proveImageAll (idxAddr proveLabels) (fun _ ↦ 0x4000) where
  tables := small_prove
  parts := by decide +kernel
  slots := by decide +kernel
  jumps := by decide +kernel
  reads := by decide +kernel
  tls _ _ := show 16 ≤ 0x4000 by decide
  tlsOff _ hl := not_mem_of_keys prove_tlsOff hl
  statics := by decide +kernel
  off _ hs := not_mem_of_keys prove_off (List.mem_map.mpr ⟨_, hs, rfl⟩)
  once := by decide +kernel
  align a ha := idxAddr_align _ _ ((show ∀ a ∈ proveImageAll.aligns, a.2 ∣ 0x4000 by decide +kernel) a ha)
  groupTables g hg := by
    rcases mem_groups hg with rfl | rfl
    · exact ⟨fun _ ht => (List.mem_append.mp ht).elim absorb_mem transform_mem, by decide +kernel⟩
    · exact ⟨fun _ ht => layout_sub_proveAll.tables (layoutImage_rodata.2.2.2.2.2.2.2 ht), by decide +kernel⟩
  groupSlots g hg := by
    rcases mem_groups hg with rfl | rfl
    · exact ⟨fun _ hs => by
        rcases List.mem_cons.mp hs with rfl | hs
        · exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
            (List.mem_map.mpr ⟨_, claim_mem, rfl⟩))), by decide +kernel⟩
        · obtain rfl := List.mem_singleton.mp hs
          obtain ⟨_, hf⟩ := sinkVt_mem
          exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
            (List.mem_map.mpr ⟨_, hf, rfl⟩))), by decide +kernel⟩, by decide +kernel⟩
    · exact ⟨fun _ hs => absurd hs List.not_mem_nil, List.Pairwise.nil⟩
  groupApart g hg := by
    rcases mem_groups hg with rfl | rfl <;> decide +kernel

/-- **`LinkOk` holds for Prove's whole image** under labels that put its objects at `idxAddr proveLabels`, the listed
GOT slots at `G`, and these and the runtime's in `[lo, hi)` below 16 MiB. -/
theorem prove_linkOk [Kraken.Labels] {G : Label → Nat} {lo hi : Nat} (hhi : hi ≤ 0x1000000)
    (haddr : ∀ l ∈ proveLabels, addrOf l = BitVec.ofNat 64 (idxAddr proveLabels l))
    (hslot : ∀ l ∈ (proveImageAll.got ++ proveImageAll.weak) ++ runtimeSyms,
      gotAddr l = BitVec.ofNat 64 (G l) ∧ lo ≤ G l ∧ G l + 8 ≤ hi)
    (hslots : ∀ a ∈ proveImageAll.got ++ proveImageAll.weak, ∀ b ∈ runtimeSyms, G a + 8 ≤ G b ∨ G b + 8 ≤ G a) :
    LinkOk proveImageAll :=
  linkOk (idxWindows (by decide +kernel) hhi haddr hslot hslots) prove_fits

end

#guard_axioms prove_fits
#guard_axioms prove_linkOk

end ProverAsm.Witness.ImageWindows
