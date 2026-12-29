module

public import ProverAsm.Runtime.X64.Hrk.Main
public import ProverAsm.Runtime.X64.Hrk.WitnessLib
public import ProverAsm.Runtime.X64.Hrk.WitnessAddrs
import all ProverAsm.Runtime.X64.Hrk.WitnessHost

/-!
# `hashmap_random_keys` returns: a witness

`leaf_returns`: on the witness host, a state meets `LeafPre` and has the path constant's bytes, the library meets `HrkLibc`
with no failure (`libc_ok`), and the pinned function reaches the return clause `LeafPost`. So neither the premises nor the
return clause of `hashmap_random_keys_spec` is empty. The host's library is made up: it supplies no premise of the prover.
-/

namespace ProverAsm.Runtime.Hrk.Witness

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le

attribute [local instance] host

@[expose] public section

/-- The runtime's state: `errno` its only memory, nothing live, no thread named. -/
def σW : RtState := ⟨fun p ↦ InRange eW 4 p, [], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- A label's address. -/
def valOf (l : Label) : Nat := (addrs.lookup l).getD 0

/-- The entries of the jump table at `t`, `o` bytes from the memory's start. -/
def jumpWords (o : Nat) (tg : Nat → Label) : List (Nat × Nat × Nat) :=
  (List.range 38).map fun i ↦ (o + 4 * i, 4, valOf (tg i) - (0x8000 + o))

/-- **The memory's words**: offset from `0x8000`, bytes, value. The statics as the image has them, the word of std's error
table, the vtable's, the path's constant, the slots and the two jump tables; every other byte is zero. -/
def words : List (Nat × Nat × Nat) :=
  [(0, 4, 3), (0x10, 1, 1), (0x18, 1, 1), (0x50, 8, valOf hrkIsInterrupted), (0xA0, 8, valOf hrkDeviceClosure),
    (0x308, 8, 0x0003000200010000)] ++ (slotSyms.map fun l ↦ (0x2000 + 8 * slotSyms.idxOf l, 8, valOf l)) ++
    jumpWords 0x100 hrkJump ++ jumpWords 0x200 hrkJumpSys

def byteW (k : Nat) : UInt8 := match words.find? fun w ↦ decide (w.1 ≤ k ∧ k < w.1 + w.2.1) with
  | some w => UInt8.ofNat (w.2.2 / 256 ^ (k - w.1))
  | none => 0

/-- The memory, `0x4000` bytes from `0x8000`: the statics, `errno` at `0x9000`, the slots, the stack at the end. -/
def dW : DataMem := writeBytes ∅ 0x8000#64 byteW 0x4000

/-- **The entry**, RSP at `0xBFF8`. -/
def mW : MachineData where
  regs := { rsp := 0xBFF8 }
  dmem := dW

/-- `hrkWrites` and `hrkReads` on this host. -/
def wrW : List (BitVec 64 × Nat) := [(0x8000#64, 8), (0x8010#64, 1), (0x8018#64, 1), (0x8020#64, 8)]
def rdW : List (BitVec 64 × Nat) := [(0x80A0#64, 8), (0x8040#64, 24), (0xA068#64, 8), (0xA070#64, 8), (0xA078#64, 8),
  (0xA080#64, 8), (0x8100#64, 152), (0x8200#64, 152), (0x8300#64, 16)]

end

public section

theorem get_W {p : BitVec 64} (h1 : 0x8000 ≤ p.toNat) (h2 : p.toNat < 0xC000) :
    dW.get? p = some (byteW (p.toNat - 0x8000)) := by
  have h : (p - 0x8000#64).toNat = p.toNat - 0x8000 := by bv_omega
  rw [dW, get?_writeBytes _ _ _ _ _ (by decide), h, ite_eq_left (by omega)]

theorem off_W {a i : Nat} (h : a + i < 0xC000) : (BitVec.ofNat 64 a + BitVec.ofNat 64 i).toNat = a + i := by
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat]
  omega

theorem map_W {a n : Nat} (h1 : 0x8000 ≤ a) (h2 : a + n ≤ 0xC000) : Mapped dW (BitVec.ofNat 64 a) n := fun i hi ↦ by
  have h := off_W (a := a) (i := i) (by omega)
  rw [get_W (by omega) (by omega)]
  rfl

theorem words_ok : ∀ w ∈ words, w.2.2 < 256 ^ w.2.1 ∧ w.1 + w.2.1 ≤ 0x4000 ∧
    ∀ i < w.2.1, byteW (w.1 + i) = UInt8.ofNat (w.2.2 / 256 ^ i) := by decide +kernel

/-- **A word of the memory.** -/
theorem word_W {o n v : Nat} (h : (o, n, v) ∈ words) : WordAt dW (BitVec.ofNat 64 (0x8000 + o)) n v := by
  obtain ⟨h1, h2, h3⟩ := words_ok _ h
  simp only at h1 h2 h3
  refine wordAt_of_digits h1 fun i hi ↦ ?_
  have h := off_W (a := 0x8000 + o) (i := i) (by omega)
  rw [get_W (by omega) (by omega), h, show 0x8000 + o + i - 0x8000 = o + i by omega, h3 i hi]

/-- **The slots.** -/
theorem slot_W : ∀ l ∈ slotSyms, SlotBound mW l := by
  have hc : ∀ l ∈ slotSyms, (l, valOf l) ∈ addrs ∧ valOf l < 2 ^ 64 ∧
      (0x2000 + 8 * slotSyms.idxOf l, 8, valOf l) ∈ words := by decide +kernel
  intro l hl
  obtain ⟨h1, h2, h3⟩ := hc l hl
  have hw := word_W h3
  unfold SlotBound
  rw [lab_eq h1, got_eq hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2,
    show 0xA000 + 8 * slotSyms.idxOf l = 0x8000 + (0x2000 + 8 * slotSyms.idxOf l) by omega]
  exact hw

theorem run_slot {l : Label} (h : l ∈ runtimeSyms) : l ∈ slotSyms := List.mem_append_left _ h

/-- **A jump table.** -/
theorem jump_W {o : Nat} {t : Label} {tg : Nat → Label} (ht : (t, 0x8000 + o) ∈ addrs)
    (h1 : ∀ i < 38, (tg i, valOf (tg i)) ∈ addrs)
    (h2 : ∀ i < 38, (o + 4 * i, 4, valOf (tg i) - (0x8000 + o)) ∈ words)
    (h3 : ∀ i < 38, (BitVec.ofNat 32 (valOf (tg i) - (0x8000 + o))).toNat = valOf (tg i) - (0x8000 + o))
    (h4 : ∀ i < 38, BitVec.ofNat 64 (0x8000 + o) + (BitVec.ofNat 32 (valOf (tg i) - (0x8000 + o))).signExtend 64 =
      BitVec.ofNat 64 (valOf (tg i))) : JumpAt dW t tg := fun i hi ↦ by
  refine ⟨BitVec.ofNat 32 (valOf (tg i) - (0x8000 + o)), ?_, ?_⟩
  · rw [lab_eq ht, h3 i hi, ← BitVec.ofNat_add, Nat.add_assoc]
    exact word_W (h2 i hi)
  · rw [lab_eq ht, lab_eq (h1 i hi)]
    exact h4 i hi

theorem writes_W : hrkWrites = wrW := by
  show [((Kraken.label! hrkDevice).toBitVec, 8), ((Kraken.label! hrkAvail).toBitVec, 1),
    ((Kraken.label! hrkInsecure).toBitVec, 1), ((Kraken.label! hrkOsFunctions).toBitVec, 8)] = _
  rw [lab_eq (l := hrkDevice) (a := 0x8000) (by decide +kernel), lab_eq (l := hrkAvail) (a := 0x8010) (by decide +kernel),
    lab_eq (l := hrkInsecure) (a := 0x8018) (by decide +kernel), lab_eq (l := hrkOsFunctions) (a := 0x8020) (by decide +kernel)]
  rfl

theorem reads_W : hrkReads = rdW := by
  show [((Kraken.label! hrkDeviceVtable).toBitVec + 32#64, 8), ((Kraken.label! hrkOsTable).toBitVec, 24),
    (gotAddr "__errno_location", 8), (gotAddr "read", 8), (gotAddr "getrandom", 8), (gotAddr "open64", 8),
    ((Kraken.label! ".LJTI1119_0").toBitVec, 152), ((Kraken.label! ".LJTI1119_1").toBitVec, 152),
    ((Kraken.label! ".LCPI1124_0").toBitVec, 16)] = _
  rw [lab_eq (l := hrkDeviceVtable) (a := 0x8080) (by decide +kernel), lab_eq (l := hrkOsTable) (a := 0x8040) (by decide +kernel),
    lab_eq (l := ".LJTI1119_0") (a := 0x8100) (by decide +kernel), lab_eq (l := ".LJTI1119_1") (a := 0x8200) (by decide +kernel),
    lab_eq (l := ".LCPI1124_0") (a := 0x8300) (by decide +kernel), got_eq (by decide +kernel), got_eq (by decide +kernel),
    got_eq (by decide +kernel), got_eq (by decide +kernel)]
  decide +kernel

/-- The bytes the function writes and reads are off the stack and `errno`. -/
theorem off_all : ∀ r ∈ wrW ++ rdW, r.1.toNat + r.2 ≤ 2 ^ 64 ∧ ∀ i < r.2,
    ¬ (r.1 + BitVec.ofNat 64 i - (0xBFF8#64 - 832#64)).toNat < 840 ∧
      ¬ (r.1 + BitVec.ofNat 64 i - eW).toNat < 4 := by decide +kernel

theorem got_off : ∀ l ∈ slotSyms, ∀ i < 8,
    ¬ (BitVec.ofNat 64 (0xA000 + 8 * slotSyms.idxOf l) + BitVec.ofNat 64 i - (0xBFF8#64 - 832#64)).toNat < 840 ∧
      ¬ (BitVec.ofNat 64 (0xA000 + 8 * slotSyms.idxOf l) + BitVec.ofNat 64 i - eW).toNat < 4 ∧
      ∀ w ∈ wrW, ¬ (BitVec.ofNat 64 (0xA000 + 8 * slotSyms.idxOf l) + BitVec.ofNat 64 i - w.1).toNat < w.2 := by
  decide +kernel

/-- **The entry's runtime precondition**, with 832 bytes of stack. -/
theorem rt_W : RtPre rtW 832 σW mW := by
  refine ⟨⟨by decide, by decide, map_W (a := 0xBCB8) (n := 840) (by decide) (by decide)⟩,
    ⟨fun _ ↦ Iff.rfl, map_W (a := 0x9000) (n := 4) (by decide) (by decide), rfl, fun _ ↦ rfl⟩,
    ⟨fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil, fun _ h ↦ absurd h List.not_mem_nil⟩, fun p hp ho ↦ ?_,
    ⟨fun l hl ↦ ⟨slot_W l (run_slot hl), ?_, fun i hi ho ↦ ?_⟩, fun _ h ↦ absurd h List.not_mem_nil, ?_⟩, fun l hl i hi hs ↦ ?_⟩
  · have h1 : (p - (0xBFF8#64 - 832#64)).toNat < 840 := hp
    have h2 : (p - 0x9000#64).toNat < 4 := ho
    bv_omega
  · have hc : ∀ l ∈ slotSyms, (BitVec.ofNat 64 (0xA000 + 8 * slotSyms.idxOf l)).toNat + 8 ≤ 2 ^ 64 := by decide +kernel
    rw [got_eq (run_slot hl)]
    exact hc l (run_slot hl)
  · rw [got_eq (run_slot hl)] at ho
    exact (got_off l (run_slot hl) i hi).2.1 ho
  · have hc : runtimeSyms.Pairwise fun l l' ↦
        (BitVec.ofNat 64 (0xA000 + 8 * slotSyms.idxOf l)).toNat + 8 ≤ (BitVec.ofNat 64 (0xA000 + 8 * slotSyms.idxOf l')).toNat := by
      decide +kernel
    refine hc.imp_of_mem fun hl hl' h ↦ ?_
    rw [got_eq (run_slot hl), got_eq (run_slot hl')]
    exact .inl h
  · rw [got_eq (run_slot hl)] at hs
    exact (got_off l (run_slot hl) i hi).1 hs

/-- **The entry meets the function's precondition**, and has the image's bytes of the path's constant. -/
theorem pre_W : LeafPre rtW 832 σW mW ∧ PathMaskAt mW.dmem := by
  have w0 := word_W (o := 0) (n := 4) (v := 3) (by decide +kernel)
  have w1 := word_W (o := 0x10) (n := 1) (v := 1) (by decide +kernel)
  have w2 := word_W (o := 0x18) (n := 1) (v := 1) (by decide +kernel)
  have hi : (hrkIsInterrupted, 0xA00000) ∈ addrs := by decide +kernel
  have hc : (hrkDeviceClosure, 0x800000) ∈ addrs := by decide +kernel
  refine ⟨⟨rt_W, rfl, ⟨⟨⟨1, Nat.le_refl _, ?_⟩, ⟨1, Nat.le_refl _, ?_⟩, .inl ?_⟩, ?_, ?_,
    ⟨fun l hl ↦ slot_W l ?_, .inl (slot_W _ (by decide +kernel))⟩, ?_, ?_, ?_, by decide, ?_, slot_W _ (by decide +kernel),
    jump_W (o := 0x100) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), 
    jump_W (o := 0x200) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    ?_, ?_, ?_⟩, ?_⟩, fun i hi ↦ ?_⟩
  · rw [lab_eq (l := hrkAvail) (a := 0x8010) (by decide +kernel)]
    exact w1
  · rw [lab_eq (l := hrkInsecure) (a := 0x8018) (by decide +kernel)]
    exact w2
  · rw [lab_eq (l := hrkDevice) (a := 0x8000) (by decide +kernel)]
    exact w0
  · rw [lab_eq (l := hrkDeviceVtable) (a := 0x8080) (by decide +kernel), lab_eq hc]
    exact word_W (o := 0xA0) (n := 8) (v := 0x800000) (by decide +kernel)
  · rw [lab_eq (l := hrkOsTable) (a := 0x8040) (by decide +kernel), lab_eq hi]
    exact word_W (o := 0x50) (n := 8) (v := 0xA00000) (by decide +kernel)
  · exact List.mem_append_right _ (List.mem_append_left ["getrandom", "open64"] hl)
  · rw [writes_W]
    unfold Apart
    decide +kernel
  · rw [writes_W, reads_W]
    unfold Apart
    decide +kernel
  · unfold hrkRegions
    rw [writes_W, reads_W]
    exact fun r hr ↦ off_all r hr
  · rw [writes_W]
    intro w hw l hl i hi hin
    rw [got_eq (run_slot hl)] at hin
    exact (got_off l (run_slot hl) i hi).2.2 w hw hin
  · rw [lab_eq (l := ".LCPI1124_0") (a := 0x8300) (by decide +kernel)]
    exact map_W (by decide) (by decide)
  · rw [lab_eq (l := hrkOsTable) (a := 0x8040) (by decide +kernel)]
    exact map_W (by decide) (by decide)
  · rw [lab_eq (l := hrkPathError) (a := 0x8030) (by decide +kernel)]
    decide
  · rw [writes_W]
    intro r hr
    simp only [wrW, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact map_W (by decide) (by decide)
  · have hi : i < 16 := hi
    have hb : ∀ i (h : i < 16), byteW (0x300 + i) = pathMask[i]'h := by decide +kernel
    have h := off_W (a := 0x8300) (i := i) (by omega)
    rw [lab_eq (l := ".LCPI1124_0") (a := 0x8300) (by decide +kernel)]
    show dW.get? _ = _
    rw [get_W (by omega) (by omega), h, show 0x8300 + i - 0x8000 = 0x300 + i by omega, hb i hi]
    rfl

/-- **The pinned `hashmap_random_keys` returns** on a host whose library does not fail, from an entry state that meets its
precondition: its return clause holds of a state that the run reaches. -/
theorem leaf_returns : (LeafPre rtW 832 σW mW ∧ PathMaskAt mW.dmem) ∧ HrkLibc againW 0 eW seenW ∧
    ¬ Refused seenW eW ∧ ¬ NoDevice seenW eW mW ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf mW ∧ rspOf st.data = rspOf mW + 8#64 ∧
      LeafPost rtW 832 σW mW st.data) ⟨mW, Kraken.label! hashmapRandomKeysLabel⟩ := by
  have hl := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1
  obtain ⟨k0, h0⟩ : ∃ k, NativeRustcX64.Placed errnoFn k := hl 0 (by decide)
  obtain ⟨k1, h1⟩ : ∃ k, NativeRustcX64.Placed getrandomFn k := hl 1 (by decide)
  obtain ⟨k2, h2⟩ : ∃ k, NativeRustcX64.Placed syscallFn k := hl 2 (by decide)
  obtain ⟨k3, h3⟩ : ∃ k, NativeRustcX64.Placed readFn k := hl 3 (by decide)
  obtain ⟨k4, h4⟩ : ∃ k, NativeRustcX64.Placed openFn k := hl 4 (by decide)
  obtain ⟨k5, h5⟩ : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k := hl 5 (by decide)
  obtain ⟨k6, h6⟩ : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code k := hl 6 (by decide)
  obtain ⟨k7, h7⟩ : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code k := hl 7 (by decide)
  obtain ⟨k8, h8⟩ : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code k := hl 8 (by decide)
  obtain ⟨k9, h9⟩ : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code k := hl 9 (by decide)
  obtain ⟨k10, h10⟩ : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k := hl 10 (by decide)
  have hL := libc_ok h0 h1 h2 h3 h4
  exact ⟨pre_W, hL, no_refused, no_device,
    hashmap_random_keys_returns (S0 := 0) (by decide) h5 h6 h7 h8 h9 h10 hL no_refused σW mW pre_W.1 pre_W.2 no_device⟩

#guard_axioms leaf_returns

end

end ProverAsm.Runtime.Hrk.Witness
