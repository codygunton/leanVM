module

public import ProverAsm.Runtime.X64.Hrk.WitnessHost
import all ProverAsm.Runtime.X64.Hrk.WitnessHost
import all Bridge.Elf.X64.BinaryBridge

/-!
# The witness host's addresses

`lab_eq`: the value of each label that the entry state names, from its place in the program. `got_eq`: the slots.
-/

namespace ProverAsm.Runtime.Hrk.Witness

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime

public section

attribute [local instance] host

/-- The labels' addresses. -/
@[expose] def addrs : List (Label × Nat) :=
  (spec.rodataSecs.map (·.1)).zip lay.rodataAddrs ++
    [("__errno_location", 0x100000), ("getrandom", 0x200000), ("syscall", 0x300000), ("read", 0x400000),
      ("open64", 0x500000), (hashmapRandomKeysLabel, 0x600000), (hrkDeviceClosure, 0x800000),
      (hrkIsInterrupted, 0xA00000), (".LLinuxHashmapRandomKeys_26", 6291824), (".LLinuxHashmapRandomKeys_12", 6291632),
      (".LLinuxHashmapRandomKeys_24", 6291844), (".LLinuxHashmapRandomKeys_8", 6291620),
      (".LLinuxHashmapRandomKeys_10", 6292044), (".LLinuxHashmapRandomKeys_16", 6291648),
      (".LLinuxHashmapRandomKeys_19", 6291744)]

/-- Their places in the program. -/
@[expose] def places : List Nat :=
  [36, 39, 42, 45, 48, 51, 54, 57, 60, 63, 0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 117, 121, 125, 129, 133, 137, 394, 635,
    239, 185, 246, 181, 305, 191, 216]

theorem addrs_at : (addrs.zip places).all (fun q ↦ decide (host.prog[q.2]? = some (.label q.1.1)) &&
    decide (Host.addrOf q.2 = Int64.ofNat q.1.2)) = true := by decide +kernel

theorem places_len : addrs.length = places.length := by decide +kernel

theorem prog_nodup : (NativeRustc.ElfWitness.progLabels host.prog).Nodup := by
  have h := lay_structuralOk
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true] at h
  exact NativeRustc.ElfWitness.nodup_of_labelKeys (NativeRustc.ElfWitness.allDistinct_sound h.2)

/-- **The labels' values.** -/
theorem lab_eq {l : Label} {a : Nat} (h : (l, a) ∈ addrs) : (Kraken.label! l).toBitVec = BitVec.ofNat 64 a := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  have hi' : i < places.length := places_len ▸ hi
  have h1 := List.all_eq_true.mp addrs_at ((l, a), places[i]) (List.mem_iff_getElem.mpr
    ⟨i, by rw [List.length_zip]; omega, by rw [List.getElem_zip, he]⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨hk, hv⟩ := List.getElem?_eq_some_iff.mp h1.1
  exact congrArg Int64.toBitVec ((label_eq_addrOf
    (NativeRustc.ElfWitness.findIdx?_label_of_nodup host.prog prog_nodup hk hv)).trans h1.2)

/-- **The slots' addresses.** -/
theorem got_eq {l : Label} (h : l ∈ slotSyms) : gotAddr l = BitVec.ofNat 64 (0xA000 + 8 * slotSyms.idxOf l) := by
  have hc : ∀ l ∈ slotSyms, lay.lookupGot l = some (0xA000 + 8 * slotSyms.idxOf l) := by decide +kernel
  exact congrArg Int64.toBitVec ((X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.2 l _ (hc l h))

end

end ProverAsm.Runtime.Hrk.Witness
