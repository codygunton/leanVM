module

public import ProverAsm.Contract.Prove.LayoutFormat
public import ProverAsm.Witness.EntryProve
import ProverAsm.Heavy

/-!
# `LayoutLinked`, from the linked file or from the loaded image

`tables_spec`'s last step to `TablesImageSpec` has the premise `LayoutLinked`: the addresses of three read-only objects.
Here it comes from each of three sources:

- `layoutLinked_of_secs`: a checked layout of the linked file (`flatSecsOk`). The check gives that each section ends
  strictly below `2 ^ 64`. That two sections are not at the address `0` is a premise.
- `layoutLinked_of_mapped`: the loaded image. Each object is data memory. The premises are that the first and the last
  byte of the address space are not. `WarmBase.layoutLinked` has them at a warm call.
- `layoutLinked_host`: a host with the image's labels in windows (`HostFacts`). It has no other premise.

`LinkOk` and `FileAt` alone do not give it: no clause of the two excludes an object at the address `0`, or one that ends
at `2 ^ 64`.
-/

namespace ProverAsm.Witness.LayoutLinked

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Statement.Bus (keccakHeadLabel)
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverAsm.Bus.X64.LayoutTables (LayoutLinked inPrefixLabel)

public section

/-! ## From a checked layout -/

/-- **Each section of a checked layout ends strictly below `2 ^ 64`.** -/
theorem flatSecsOk_lt {Instr Const : Type} {l : Sizes} : ∀ {secs : List (FlatSec Instr Const)} {k : Nat},
    flatSecsOk l secs k = true → ∀ s ∈ secs, s.vaddr + s.byteLen < 2 ^ 64
  | [], _, _, _, hs => absurd hs List.not_mem_nil
  | [s], _, h, s', hs => by
    obtain rfl := List.mem_singleton.mp hs
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  | s1 :: s2 :: rest, _, h, s', hs => by
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · have := flatSecsOk_lt h.2 s2 List.mem_cons_self
      omega
    · exact flatSecsOk_lt h.2 s' hs

/-- **`LayoutLinked` from a checked layout**: `p`, `q` and `v` are the sections of the prefix `"in"`, of `KECCAK_HEAD`
and of `String`'s `fmt::Write` table. Open premises: the labels are at the sections, `p` and `q` are not at the address
`0`, and `q` and `v` have their bytes. -/
theorem layoutLinked_of_secs [Kraken.Labels] {Instr Const : Type} {l : Sizes} {secs : List (FlatSec Instr Const)}
    {k : Nat} (h : flatSecsOk l secs k = true) {p q v : FlatSec Instr Const} (hp : p ∈ secs) (hq : q ∈ secs)
    (hv : v ∈ secs) (ep : Kraken.label! inPrefixLabel = Int64.ofNat p.vaddr)
    (eq : Kraken.label! keccakHeadLabel = Int64.ofNat q.vaddr)
    (ev : Kraken.label! strWriteVtLabel = Int64.ofNat v.vaddr) (p0 : 0 < p.vaddr) (q0 : 0 < q.vaddr)
    (qn : 288 ≤ q.byteLen) (vn : 32 ≤ v.byteLen) : LayoutLinked := by
  have h1 := flatSecsOk_lt h p hp
  have h2 := flatSecsOk_lt h q hq
  have h3 := flatSecsOk_lt h v hv
  have key : ∀ {x : Nat}, x < 2 ^ 64 → (Int64.ofNat x).toBitVec.toNat = x := fun {x} hx ↦ by
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hx
  have ne : ∀ {x : Nat}, 0 < x → x < 2 ^ 64 → (Int64.ofNat x).toBitVec ≠ 0 := fun h0 hx he ↦ by
    have := key hx
    rw [he] at this
    exact absurd this (Nat.ne_of_lt h0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ep]
    exact ne p0 (by omega)
  · rw [eq]
    exact ne q0 (by omega)
  · rw [eq, key (by omega)]
    omega
  · unfold NoWrap addrOf
    rw [ev, key (by omega)]
    omega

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

#guard_axioms layoutLinked_of_secs
#guard_axioms layoutLinked_of_mapped
#guard_axioms WarmBase.layoutLinked
#guard_axioms layoutLinked_host

end ProverAsm.Witness.LayoutLinked
