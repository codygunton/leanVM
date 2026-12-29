module

public import ProverAsm.Contract.Prove.LayoutFormat
public import ProverAsm.Witness.EntryProve
import ProverAsm.Heavy

/-!
# `LayoutLinked`, from the loaded image or on a host

`tables_spec`'s last step to `TablesImageSpec` has the premise `LayoutLinked`: the addresses of three read-only objects.
`layoutLinked_of_secs` (`Contract/Prove/LayoutPlaced.lean`) gives it from a checked layout of the linked file. Here it
comes from each of two other sources:

- `layoutLinked_of_mapped`: the loaded image. Each object is data memory. The premises are that the first and the last
  byte of the address space are not. `WarmBase.layoutLinked` has them at a warm call.
- `layoutLinked_host`: a host with the image's labels in windows (`HostFacts`). It has no other premise.

`LinkOk` and `FileAt` alone do not give it: no clause of the two excludes an object at the address `0`, or one that ends
at `2 ^ 64`.
-/

namespace ProverAsm.Witness.LayoutLinked

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Statement.Bus (keccakHeadLabel)
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverAsm.Bus.X64.LayoutTables (LayoutLinked inPrefixLabel)

public section

/-! ## From the loaded image -/

/-- **An object in data memory**, where the first and the last byte of the address space are none: it is not at the
address `0`, and it ends strictly below `2 ^ 64`. -/
theorem mapped_inside {d : DataMem} {a : BitVec 64} {n : Nat} (hm : Mapped d a n) (hn : 0 < n)
    (h0 : (d.get? 0#64).isNone) (h1 : (d.get? (BitVec.allOnes 64)).isNone) : a ≠ 0 ∧ a.toNat + n < 2 ^ 64 := by
  have no : ∀ {p : BitVec 64}, (d.get? p).isNone → (d.get? p).isSome → False := fun h h' ↦ by
    rw [Option.isNone_iff_eq_none.mp h] at h'
    cases h'
  refine ⟨fun ha ↦ no h0 ?_, Nat.lt_of_not_le fun hx ↦ no h1 ?_⟩
  · have := hm 0 hn
    rwa [ha] at this
  · have hlt := a.isLt
    have := hm (2 ^ 64 - 1 - a.toNat) (by omega)
    rwa [show a + BitVec.ofNat 64 (2 ^ 64 - 1 - a.toNat) = BitVec.allOnes 64 from by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_allOnes]
      omega] at this

section
variable [Kraken.Labels] {d : DataMem}

/-- The first 32 bytes of `String`'s `fmt::Write` table are the pieces of `formatImage`. -/
theorem vt_mapped (hf : ∀ r ∈ formatImage.fixed, Mapped d r.1 r.2) : Mapped d (addrOf strWriteVtLabel) 32 := by
  have s0 := hf _ (mem_fixed_slot (I := formatImage) (s := (strWriteVtLabel, 0, stringDropLabel)) List.mem_cons_self)
  have s8 := hf _ (mem_fixed_part (I := formatImage) List.mem_cons_self)
  have s24 := hf _ (mem_fixed_slot (I := formatImage) (s := (strWriteVtLabel, 24, writeStrLabel))
    (List.mem_cons_of_mem _ List.mem_cons_self))
  have key : ∀ o j : Nat, addrOf strWriteVtLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 j =
      addrOf strWriteVtLabel + BitVec.ofNat 64 (o + j) := fun o j ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  intro i hi
  by_cases h8 : i < 8
  · have := s0 i h8
    rwa [key, Nat.zero_add] at this
  by_cases h24 : i < 24
  · have := s8 (i - 8) (show i - 8 < 16 by omega)
    rwa [key, show 8 + (i - 8) = i by omega] at this
  · have := s24 (i - 24) (show i - 24 < 8 by omega)
    rwa [key, show 24 + (i - 24) = i by omega] at this

/-- **`LayoutLinked` from the loaded image**: the objects of `layoutImage` and `formatImage` are data memory. Open
premises: the first and the last byte of the address space are no data memory. -/
theorem layoutLinked_of_mapped (hl : ∀ r ∈ layoutImage.fixed, Mapped d r.1 r.2)
    (hf : ∀ r ∈ formatImage.fixed, Mapped d r.1 r.2) (h0 : (d.get? 0#64).isNone)
    (h1 : (d.get? (BitVec.allOnes 64)).isNone) : LayoutLinked := by
  have m1 : (inPrefixLabel, [0x69, 0x6e]) ∈ formatImage.tables := by decide +kernel
  have m2 : (keccakHeadLabel, 288) ∈ layoutImage.reads := by decide +kernel
  have e1 := mapped_inside (hf _ (mem_fixed_table m1)) (by decide : 0 < 2) h0 h1
  have e2 := mapped_inside (hl _ (mem_fixed_read m2)) (by decide : 0 < 288) h0 h1
  have e3 := mapped_inside (vt_mapped hf) (by decide) h0 h1
  exact ⟨e1.1, e2.1, e2.2, Nat.le_of_lt e3.2⟩

end

/-- **`LayoutLinked` at a warm call.** Open premises: the first and the last byte of the address space are no data
memory at Prove's entry. -/
theorem WarmBase.layoutLinked [Host] {σ₀ : RtState} {m₀ : MachineData} {R : BitVec 64 → Prop}
    {tb cell pool wp buf : BitVec 64} {off n unit cap T : Nat} {sc : Scratches}
    (W : WarmBase σ₀ m₀ tb off n unit R buf cap T pool wp cell sc) (h0 : (m₀.dmem.get? 0#64).isNone)
    (h1 : (m₀.dmem.get? (BitVec.allOnes 64)).isNone) : LayoutLinked :=
  layoutLinked_of_mapped
    (fun r hr _ hi ↦ fixedByte_isSome W.image ⟨r, layout_sub_proveAll.fixed hr, inRange_base hi⟩)
    (fun r hr _ hi ↦ fixedByte_isSome W.image ⟨r, format_sub_proveAll.fixed hr, inRange_base hi⟩) h0 h1

/-! ## On a host with windows -/

/-- **`LayoutLinked` on a host with the image's labels in windows.** -/
theorem layoutLinked_host [Kraken.Labels] {G C : Label → Nat} (hF : HostFacts G C) : LayoutLinked := by
  have key : ∀ l ∈ proveLabels, 0x1000000 ≤ (addrOf l).toNat ∧ (addrOf l).toNat + 288 < 2 ^ 64 := fun l hl ↦ by
    have hi : proveLabels.idxOf l < proveLabels.length := List.idxOf_lt_length_of_mem hl
    have hn := hF.few
    rw [hF.data l hl, BitVec.toNat_ofNat]
    unfold idxAddr
    omega
  have h1 := key inPrefixLabel (by decide +kernel)
  have h2 := key keccakHeadLabel (by decide +kernel)
  have h3 := key strWriteVtLabel (by decide +kernel)
  have ne : ∀ {a : BitVec 64}, 0x1000000 ≤ a.toNat → a ≠ 0 := fun h he ↦ by
    rw [he] at h
    exact absurd h (by decide)
  exact ⟨ne h1.1, ne h2.1, h2.2, show _ ≤ _ by omega⟩

end

#guard_axioms layoutLinked_of_mapped
#guard_axioms WarmBase.layoutLinked
#guard_axioms layoutLinked_host

end ProverAsm.Witness.LayoutLinked
