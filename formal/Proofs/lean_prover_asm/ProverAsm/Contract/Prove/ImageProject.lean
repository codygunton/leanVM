module

public import ProverAsm.Contract.Prove.ImageLists
public import ProverAsm.Commit.X64.Keep.ImageSource
import ProverAsm.Heavy

/-!
# The commitment's image facts from the condition at the entry

`LoadedImage.imageAt`: the linked part that the commitment asks (`ImageAt`, `Keep/ImageSource.lean`), at the entry
state, from the loaded image of Prove. `ImageAt.of_same` then moves it along memory that keeps the image's bytes. The
run's part (`ImageKept`) is a fact of a later state, so it does not follow here.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions claimOnceSlot claimOnceVtableLabel vtableCallMut claimOnceClosureLabel)
open ProverAsm.Contract.Commit.Merkle (absorbTables)
open ProverAsm.Commit.X64.Keep (ImageAt LinkOff dispatchStatics threadStatics runClosureJt)

@[expose] public section

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem absorb_mem {t : Label × List UInt8} (ht : t ∈ absorbTables) : t ∈ proveImage.tables := by
  refine List.mem_append_right _ ?_
  show t ∈ proveOnly.tables
  unfold proveOnly
  simp only [List.mem_append]
  simp only [ht, true_or]

/-- A table's region is one of the read-only bytes. -/
theorem table_fixed {I : Image} {t : Label × List UInt8} (ht : t ∈ I.tables) :
    ((Kraken.label! t.1).toBitVec, t.2.length) ∈ I.fixed :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))

/-- A relocated word is one of the read-only bytes. -/
theorem slot_fixed {I : Image} {s : Label × Nat × Label} (hs : s ∈ I.slots) :
    (addrOf s.1 + BitVec.ofNat 64 s.2.1, 8) ∈ I.fixed :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩)))

/-- A GOT slot is one of the read-only bytes. -/
theorem got_fixed {I : Image} {l : Label} (hl : l ∈ I.got) : (gotAddr l, 8) ∈ I.fixed :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, List.mem_append_left _ hl, rfl⟩))

/-- A `tls_index` is one of the read-only bytes. -/
theorem tls_fixed {I : Image} {l : Label} (hl : l ∈ I.tls) : (addrOf l, 16) ∈ I.fixed :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩))

/-- A jump table is one of the read-only bytes. -/
theorem jump_fixed {I : Image} {j : Label × List Label} (hj : j ∈ I.jumps) : (addrOf j.1, 4 * j.2.length) ∈ I.fixed :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map.mpr ⟨j, hj, rfl⟩))))

omit [Kraken.Labels] in
theorem claim_mem : (claimOnceVtableLabel, vtableCallMut, claimOnceClosureLabel) ∈ proveImage.slots := by
  refine List.mem_append_right _ ?_
  show _ ∈ proveOnly.slots
  unfold proveOnly
  simp only [List.mem_append, List.mem_singleton, eq_self, true_or]

omit [Kraken.Labels] in
theorem errno_mem : "__errno_location" ∈ proveImage.got := by decide +kernel

omit [Kraken.Labels] in
theorem scratch_mem : scratchTlsIndexLabel ∈ proveImage.tls := by decide +kernel

omit [Kraken.Labels] in
theorem runClosure_jump : (".LJTI627_0", runClosureJt) ∈ proveImage.jumps := by decide +kernel

/-- **The statics that a dispatch reads or a worker's start writes are among Prove's writable statics**, each inside
one of them. -/
theorem statics_in {s : BitVec 64 × Nat} (hs : s ∈ dispatchStatics ++ threadStatics) :
    ∃ w ∈ proveImage.writable, w.1 = s.1 ∧ s.2 ≤ w.2 := by
  have hw : ∀ l ∈ proveImage.statics, (addrOf l.1, l.2) ∈ proveImage.writable :=
    fun l hl => List.mem_map.mpr ⟨l, hl, rfl⟩
  rcases List.mem_append.mp hs with hs | hs
  · simp only [dispatchStatics, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨_, hw (topologyLabel, 24) (by decide +kernel), rfl, show topoBytes ≤ 24 by decide⟩
    · exact ⟨_, hw (poolLabel, 16) (by decide +kernel), rfl, show poolStaticBytes ≤ 16 by decide⟩
    · exact ⟨_, hw (globalPanicCountLabel, 8) (by decide +kernel), rfl, Nat.le_refl _⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
    have hall : ∀ l ∈ startStatics, l ∈ proveImage.statics := by decide +kernel
    exact ⟨_, hw l (hall l hl), rfl, Nat.le_refl _⟩

variable {σ : RtState} {tb : BitVec 64} {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
  {m : MachineData}

/-- **A read-only region of Prove's image is in its linked place** (`LinkOff`). -/
theorem LinkOk.linkOff (h : LinkOk proveImage) {r : BitVec 64 × Nat} (hr : r ∈ proveImage.fixed) : LinkOff r where
  got := h.got r (List.mem_append_left _ hr)
  statics := fun q hq ⟨s, hs, hin⟩ => by
    obtain ⟨w, hw, h1, h2⟩ := statics_in hs
    refine h.off r hr w hw q hq ?_
    rw [h1]
    unfold InRange at hin ⊢
    omega

/-- **What the commitment asks of the linked file**, from the loaded image of Prove. -/
theorem LoadedImage.imageAt (h : LoadedImage proveImage σ tb off n unit R buf cap m) (T : Nat) :
    ImageAt T m.dmem where
  tab t ht _ := ⟨h.file.table t (absorb_mem ht),
    h.link.noWrap _ (List.mem_append_left _ (table_fixed (absorb_mem ht))),
    h.link.linkOff (table_fixed (absorb_mem ht))⟩
  slot := h.link.linkOff (slot_fixed claim_mem)
  apart := h.link.groups (absorbTables, [(claimOnceVtableLabel, vtableCallMut)])
    (List.mem_append_right _ List.mem_cons_self)
  errnoWrap := h.link.noWrap _ (List.mem_append_left _ (got_fixed errno_mem))
  errnoStatics := fun q hq ⟨s, hs, hin⟩ =>
    (h.link.linkOff (got_fixed errno_mem)).statics q hq ⟨s, List.mem_append_left _ hs, hin⟩
  errnoOne _ := ⟨(h.held.held _ (List.mem_append_left _ (got_fixed errno_mem))).1,
    h.link.got _ (List.mem_append_left _ (got_fixed errno_mem))⟩
  index := ⟨(h.held.held _ (List.mem_append_left _ (tls_fixed scratch_mem))).1,
    h.link.noWrap _ (List.mem_append_left _ (tls_fixed scratch_mem)), h.loader.tls _ scratch_mem⟩
  indexOff := h.link.linkOff (tls_fixed scratch_mem)
  runJt := ⟨h.link.noWrap _ (List.mem_append_left _ (jump_fixed runClosure_jump)), fun i hi => by
    obtain ⟨v, hw, he⟩ := h.file.jump _ runClosure_jump i hi
    refine ⟨v.toNat, hw, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
    exact he⟩
  runJtOff := h.link.linkOff (jump_fixed runClosure_jump)
  cxa := h.loader.cxa

end

end

#guard_axioms LinkOk.linkOff
#guard_axioms LoadedImage.imageAt

end ProverAsm.Contract.Prove.EntryImage
