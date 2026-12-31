import ProverAsm.Runtime.X64.Spawn.TlsLdImage
import ProverAsm.Runtime.LibcWitness.AnyHost
import ProverAsm.Contract.Prove.ColdTopology
import ProverAsm.Witness.ColdHost
import ProverAsm.Witness.StopLibFacts
import ProverAsm.Witness.ColdFill
import ProverX64V3Clmul.Runtime.Join
import ProverAsm.Heavy

/-!
# C12.06: the conditions of `tlsLdRuntimeImageAt` hold together

`tlsLdRuntimeImageAt_example`: on `StopLib.hostS`, the state of Prove's entry with the number `1` in the first word of each `tls_index` has the loader's words (`LoaderAt`) and all that the loaded instance supplies (`TlsLdFacts`), for the thread that calls.

**What is not shown**: that a loader gives these words. The number `1` is written here by hand.
-/

namespace ProverX64V3Clmul.Runtime.Witness.C12

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Witness ProverAsm.Witness.EntryProve ProverAsm.Witness.ImageWindows

attribute [local instance high] instLabelsOfHost

section
variable [Kraken.Labels] {G C : Label → Nat}

/-- The memory `d` with the byte `1` at each label of `L`. -/
def ones (L : List Label) (d : DataMem) : DataMem := L.foldr (fun l d ↦ d.insert (addrOf l) 1) d

theorem ones_get (L : List Label) (d : DataMem) (q : BitVec 64) : (ones L d).get? q = if q ∈ L.map addrOf then some 1 else d.get? q := by
  induction L with
  | nil => simp [ones]
  | cons l L ih =>
    show ((ones L d).insert (addrOf l) 1).get? q = _
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, ← Std.ExtHashMap.get?_eq_getElem?, ih]
    by_cases h : addrOf l = q
    · simp [h]
    · simp [h, Ne.symm h]

/-- The entry's memory with the module's number `1`. -/
def dT (G C : Label → Nat) : DataMem := ones proveImageAll.tls (dP G C)

/-- The entry's state with that memory. -/
def mT (G C : Label → Nat) : MachineData := { mP G C with dmem := dT G C }

theorem rspT : rspOf (mT G C) = 0x40000008#64 := rfl

theorem rspP : rspOf (mP G C) = 0x40000008#64 := rfl

/-- The stack is as before. -/
theorem dT_stack {S : Nat} {q : BitVec 64} (h : scratchRet (mT G C) S q) : scratchRet (mP G C) S q := by
  unfold scratchRet at h ⊢
  rw [rspT] at h
  rw [rspP]
  exact h

/-- A `tls_index` is at the start of its window. -/
theorem tls_at (hF : HostFacts G C) {q : BitVec 64} (h : q ∈ proveImageAll.tls.map addrOf) : 0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000 ∧ q.toNat % 0x4000 = 0 := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
  have hp := zero_labels l (List.mem_append_left _ hl)
  have hn := hF.few
  have hx : proveLabels.idxOf l < proveLabels.length := List.idxOf_lt_length_of_mem hp
  rw [hF.data l hp]
  unfold idxAddr
  rw [BitVec.toNat_ofNat]
  omega

theorem dT_off (hF : HostFacts G C) {q : BitVec 64} (h : q.toNat < 0x1000000 ∨ 0x5000000 ≤ q.toNat ∨ q.toNat % 0x4000 ≠ 0) : (dT G C).get? q = (dP G C).get? q := by
  rw [dT, ones_get, ite_eq_right fun hq ↦ by have := tls_at hF hq; omega]

theorem dT_some {q : BitVec 64} (h : ((dP G C).get? q).isSome) : ((dT G C).get? q).isSome := by
  rw [dT, ones_get]
  split
  · rfl
  · exact h

/-- A GOT slot is as before. -/
theorem dT_slot (hF : HostFacts G C) {l : Label} (hl : l ∈ slotLabels) {v : Nat} (h : WordAt (dP G C) (gotAddr l) 8 v) : WordAt (dT G C) (gotAddr l) 8 v :=
  h.of_agree fun i hi ↦ dT_off hF <| .inl <| by
    obtain ⟨e, h1, h2⟩ := hF.slot l hl
    rw [e, EntryLoaded.nat_add (by omega)]
    omega

theorem dT_tls (hF : HostFacts G C) {l : Label} (hl : l ∈ proveImageAll.tls) : WordAt (dT G C) (addrOf l) 8 1 ∧ WordAt (dT G C) (addrOf l + 8#64) 8 0 := by
  have hz := List.mem_append_left [globalPanicCountLabel, envLockLabel, minStackDlsymLabel, spawnMinLabel, hrkAvail, hrkInsecure, hrkDevice] hl
  have hm : addrOf l ∈ proveImageAll.tls.map addrOf := List.mem_map_of_mem hl
  have ha := tls_at hF hm
  have h0 := ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp (zero_at0 hF hz (n := 8) (by decide))
  refine ⟨wordAt_of_digits (by decide) fun i hi ↦ ?_, (zero_at hF hz (o := 8) (n := 8) (by decide)).of_agree fun i hi ↦ dT_off hF ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [show addrOf l + BitVec.ofNat 64 0 = addrOf l from BitVec.add_zero _, dT, ones_get, ite_eq_left hm]
      rfl
    · rw [dT_off hF (.inr (.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))), h0 i hi, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 256) (Nat.le_self_pow (by omega) _))]
      rfl
  · refine .inr (.inr ?_)
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

end

attribute [local instance high] StopLib.hostS

/-- **C12.06: all premises of `tlsLdRuntimeImageAt` hold together**, for the thread that calls, a stack of `64` bytes and the module's number `1`. -/
theorem tlsLdRuntimeImageAt_example : ∃ (σ : RtState) (off : Nat) (m : MachineData), LoaderAt proveImageAll off m ∧ TlsLdFacts proveImageAll σ 0 off 1 64 m := by
  have hF : HostFacts Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) := StopLib.hostFactsS
  obtain ⟨h, hl, hs⟩ := EntryProve.cold_premises hF (S := 64) (by decide)
  have hw := (EntryProve.loaded hF).first.once (topologyLabel, 16) (by decide +kernel)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, he, -⟩ := topologyPre_of_cold h hl hs ColdFill.setup_all (.inl hw)
  obtain ⟨hS, hlive, -, hown, htls, -⟩ := h.scratch 0 (by decide)
  have hL := loader_at hF
  obtain ⟨g1, g2, g3⟩ := (EntryProve.rtPre hF).2.2.2.2.1
  obtain ⟨_, h1⟩ := StopLib.libc_in
  obtain ⟨_, h2⟩ := StopLib.memcpy_in
  obtain ⟨_, h3⟩ := StopLib.memset_in
  -- the thread's scratch cell is in its block
  have hcell : ∀ i < scratchCellBytes, (scratchCell tbP (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) + BitVec.ofNat 64 i).toNat ≥ 0x5000000 := fun i hi ↦ by
    obtain ⟨-, hc⟩ := hF.cell _ proveImageAll_statics.scratch
    have h0 : tlsBase = 0x30000000 := rfl
    have h1 : scratchCellBytes = 40 := rfl
    unfold scratchCell
    dsimp only at hc
    rw [show tbP = BitVec.ofNat 64 0x30000000 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
    omega
  have hsame : ∀ i < scratchCellBytes, (dT Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).get? (scratchCell tbP (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) + BitVec.ofNat 64 i) =
      (dP Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).get? (scratchCell tbP (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) + BitVec.ofNat 64 i) :=
    fun i hi ↦ dT_off hF (.inr (.inl (hcell i hi)))
  have hat : ∀ {o n v : Nat}, o + n ≤ scratchCellBytes → WordAt (dP Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) (scratchCell tbP (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) + BitVec.ofNat 64 o) n v →
      WordAt (dT Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) (scratchCell tbP (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) + BitVec.ofNat 64 o) n v := fun ho h ↦
    h.of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hsame _ (by omega)
  obtain ⟨s1, s2, s3, ⟨len, s4, s4'⟩, ⟨s, s5, s5'⟩, s6, s7, s8, s9, s10⟩ := hS
  refine ⟨σ0, PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel, mT Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt), ?_, ?_⟩
  · exact {
      got := fun l hl ↦ dT_slot hF (List.mem_append_left _ (List.mem_append_left _ hl)) (hL.got l hl)
      weak := fun l hl ↦ .inl (dT_slot hF (List.mem_append_left _ (List.mem_append_right _ hl)) (slot_word hF (List.mem_append_left _ (List.mem_append_right _ hl))))
      tls := fun l hl ↦ (dT_tls hF hl).2
      scratch := hL.scratch
      cxa := hL.cxa }
  · exact {
      module := by decide
      moduleWord := fun l hl ↦ (dT_tls hF hl).1
      block := by
        rw [htls]
        show BitVec.ofNat 64 tlsBase ≠ 0
        decide
      got := ⟨fun l hl ↦ ⟨dT_slot hF (List.mem_append_right _ hl) (g1 l hl).1, (g1 l hl).2⟩, g2, g3⟩
      plt := (cContracts (B := 64) (S := 64) h1 Place.All.lib_flags h2 h3).plt
      errno := ⟨fun i hi ↦ dT_some (he.1 i hi), he.2.1, fun i hi hs ↦ he.2.2 i hi (dT_stack hs)⟩
      scratch := by
        rw [htls]
        refine ⟨_, ⟨?_, hat (o := 8) (by decide) s2, hat (o := 16) (by decide) s3, ⟨len, hat (o := 24) (by decide) s4, s4'⟩, ⟨s, hat (o := 32) (by decide) s5, s5'⟩, s6, s7,
          fun i hi ↦ dT_some (s8 i hi), fun i hi ↦ dT_some (s9 i hi), s10⟩, hlive, fun q hq ↦ hq.elim (fun hq ↦ (hown q hq).1) fun hq ↦ absurd hq (by simp [InRange, lineBlock, scratchEmpty])⟩
        exact s1.of_agree fun i hi ↦ hsame i (Nat.lt_of_lt_of_le hi (by decide))
      hole := fun q hq ↦ by
        have h1 : 2 ^ 62 ≤ q.toNat := hq.1
        show ((dT Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).get? q).isNone = true
        rw [dT_off hF (.inr (.inl (by omega)))]
        exact h.hole q hq }

#guard_axioms tlsLdRuntimeImageAt_example

end ProverX64V3Clmul.Runtime.Witness.C12
