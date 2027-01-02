module

public import ProverAsm.Contract.Prove.ImageListsAll
public import ProverAsm.Commit.X64.Keep.ImageSource
public import ProverAsm.Contract.Prove.ImageProjectDef
import ProverAsm.Heavy

/-!
# The commitment's image facts from the condition at the entry

`LoadedImage.imageAt`: the linked part that the commitment asks (`ImageAt`, `Keep/ImageSource.lean`), at the entry
state, from the loaded image of Prove. `ImageAt.of_same` then moves it along memory that keeps the image's bytes. The
run's part (`ImageKept`) is a fact of a later state, so it does not follow here.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions claimOnceSlot claimOnceVtableLabel vtableCallMut claimOnceClosureLabel
  transformTables)
open ProverAsm.Contract.Commit.Merkle (absorbTables)
open ProverAsm.Commit.X64.Keep (ImageAt LinkOff dispatchStatics threadStatics runClosureJt sinkRo commitSinkSlot)

@[expose] public section

section
variable [Host]

omit [Host] in
theorem absorb_mem {t : Label × List UInt8} (ht : t ∈ absorbTables) : t ∈ proveImageAll.tables := by
  refine List.mem_append_right _ ?_
  show t ∈ proveOnlyAll.tables
  unfold proveOnlyAll
  simp only [List.mem_append]
  simp only [ht, true_or]

omit [Host] in
theorem claim_mem : (claimOnceVtableLabel, vtableCallMut, claimOnceClosureLabel) ∈ proveImageAll.slots := by
  refine List.mem_append_right _ ?_
  show _ ∈ proveOnlyAll.slots
  unfold proveOnlyAll
  simp only [List.mem_append, List.mem_singleton, eq_self, true_or]

omit [Host] in
theorem sinkVt_mem :
    ∃ f, (ProverAsm.Statement.Commit.X64.commitSinkVtableLabel, vtableCall, f) ∈ proveImageAll.slots := by
  have h : ∃ f, (ProverAsm.Statement.Commit.X64.commitSinkVtableLabel, vtableCall, f) ∈
      callSlots ProverAsm.Statement.Commit.X64.commitVtables := ⟨_, List.mem_cons_self⟩
  obtain ⟨f, h⟩ := h
  refine ⟨f, List.mem_append_right _ ?_⟩
  show _ ∈ proveOnlyAll.slots
  unfold proveOnlyAll
  simp only [List.mem_append]
  simp only [h, true_or, or_true]

omit [Host] in
theorem transform_mem {t : Label × List UInt8} (ht : t ∈ transformTables) :
    t ∈ proveImageAll.tables := by
  refine List.mem_append_right _ ?_
  show t ∈ proveOnlyAll.tables
  unfold proveOnlyAll
  simp only [List.mem_append]
  simp only [ht, true_or, or_true]

omit [Host] in
theorem errno_mem : "__errno_location" ∈ proveImageAll.got := by decide +kernel

omit [Host] in
theorem scratch_mem : scratchTlsIndexLabel ∈ proveImageAll.tls := by decide +kernel

omit [Host] in
theorem runClosure_jump : (".LJTI627_0", runClosureJt) ∈ proveImageAll.jumps := by decide +kernel

/-- **The statics that a dispatch reads or a worker's start writes are among Prove's writable statics**, each inside
one of them. -/
theorem statics_in {s : BitVec 64 × Nat} (hs : s ∈ dispatchStatics ++ threadStatics) :
    ∃ w ∈ proveImageAll.writable, w.1 = s.1 ∧ s.2 ≤ w.2 := by
  have hw : ∀ l ∈ proveImageAll.statics, (addrOf l.1, l.2) ∈ proveImageAll.writable :=
    fun l hl => List.mem_map.mpr ⟨l, hl, rfl⟩
  rcases List.mem_append.mp hs with hs | hs
  · simp only [dispatchStatics, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨_, hw (topologyLabel, 24) (by decide +kernel), rfl, show topoBytes ≤ 24 by decide⟩
    · exact ⟨_, hw (poolLabel, 16) (by decide +kernel), rfl, show poolStaticBytes ≤ 16 by decide⟩
    · exact ⟨_, hw (globalPanicCountLabel, 8) (by decide +kernel), rfl, Nat.le_refl _⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
    have hall : ∀ l ∈ startStatics, l ∈ proveImageAll.statics := by decide +kernel
    exact ⟨_, hw l (hall l hl), rfl, Nat.le_refl _⟩

/-- **What the sink's code only reads is fixed by the image.** -/
theorem sinkRo_fixed {r : BitVec 64 × Nat} (hr : r ∈ sinkRo) : r ∈ proveImageAll.fixed := by
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact table_fixed (I := proveImageAll) (absorb_mem ht)
  · rcases List.mem_cons.mp hr with h | hr
    · rw [h]
      exact slot_fixed (I := proveImageAll) (s := (claimOnceVtableLabel, vtableCallMut, claimOnceClosureLabel)) claim_mem
    · rw [List.mem_singleton.mp hr]
      exact got_fixed (I := proveImageAll) errno_mem

/-- The group of the sink's tables, `transform`'s tables and the sink's two words. -/
abbrev sinkGroup : List (Label × List UInt8) × List (Label × Nat) :=
  (absorbTables ++ transformTables, [(claimOnceVtableLabel, vtableCallMut),
    (ProverAsm.Statement.Commit.X64.commitSinkVtableLabel, vtableCall)])

omit [Host] in
theorem sinkGroup_mem : sinkGroup ∈ proveImageAll.groups := List.mem_append_right _ List.mem_cons_self

omit [Host] in
/-- No two of the sink's tables have the same bytes, so `GroupApart` asks that they are apart. -/
theorem absorb_bytes : absorbTables.Pairwise fun t t' ↦ t.2 ≠ t'.2 := by decide +kernel

omit [Host] in
/-- No table of the sink has the bytes of one of `transform`'s. Three of `transform`'s have the same bytes. -/
theorem absorb_transform_bytes : ∀ t ∈ absorbTables, ∀ t' ∈ transformTables, t.2 ≠ t'.2 := by decide +kernel

/-- **The sink's tables and its two words are pairwise apart.** -/
theorem LinkOk.sink_apart (h : LinkOk proveImageAll) :
    (ProverAsm.Statement.tableRegions absorbTables ++ sinkGroup.2.map fun s : Label × Nat ↦
      (addrOf s.1 + BitVec.ofNat 64 s.2, 8)).Pairwise fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2 :=
  (h.groups _ sinkGroup_mem).pairwise (List.sublist_append_left _ _) (List.Sublist.refl _) absorb_bytes

/-- **The `call` slot of the sink's vtable is in nothing that the sink's code only reads.** -/
theorem LinkOk.sinkVt_off (h : LinkOk proveImageAll) {q : BitVec 64} (hq : InRange commitSinkSlot.1 8 q) :
    ¬ InRegions sinkRo q := fun ⟨r, hr, hin⟩ => by
  obtain ⟨f, hf⟩ := sinkVt_mem
  have nw : ∀ {r : BitVec 64 × Nat}, r ∈ proveImageAll.fixed → NoWrap r.1 r.2 := fun hr =>
    h.noWrap _ (List.mem_append_left _ hr)
  have hs : NoWrap commitSinkSlot.1 8 := nw (slot_fixed (I := proveImageAll) (s := (ProverAsm.Statement.Commit.X64.commitSinkVtableLabel, vtableCall, f)) hf)
  have key : Apart r.1 r.2 commitSinkSlot.1 8 ∨ Apart commitSinkSlot.1 8 r.1 r.2 := by
    obtain ⟨-, h2, h3⟩ := List.pairwise_append.mp h.sink_apart
    rcases List.mem_append.mp hr with hr | hr
    · exact .inl (h3 r hr commitSinkSlot (List.mem_cons_of_mem _ List.mem_cons_self))
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl ((List.pairwise_cons.mp h2).1 commitSinkSlot List.mem_cons_self)
      · obtain rfl := List.mem_singleton.mp hr
        exact .inr (h.gotOff _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
          (List.mem_map.mpr ⟨_, hf, rfl⟩)))) _ (List.mem_append_left _ errno_mem))
  rcases key with hk | hk
  · exact Fragment.not_apart (nw (sinkRo_fixed hr)) hs hin hq hk
  · exact Fragment.not_apart hs (nw (sinkRo_fixed hr)) hq hin hk

/-- A region of `transform`'s tables is fixed and apart from a region that the sink's code only reads. -/
theorem LinkOk.tables_key_tr (h : LinkOk proveImageAll) {r r' : BitVec 64 × Nat}
    (hr : r ∈ ProverAsm.Statement.tableRegions transformTables)
    (hr' : r' ∈ sinkRo) : r ∈ proveImageAll.fixed ∧ (Apart r.1 r.2 r'.1 r'.2 ∨ Apart r'.1 r'.2 r.1 r.2) := by
  have htab : ∀ {t}, t ∈ proveImageAll.tables → (addrOf t.1, t.2.length) ∈ proveImageAll.readOnly := fun ht =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, ht, rfl⟩))
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  refine ⟨table_fixed (I := proveImageAll) (transform_mem ht), ?_⟩
  obtain ⟨h1, -, h3⟩ := h.groups _ sinkGroup_mem
  rcases List.mem_append.mp hr' with hr' | hr'
  · obtain ⟨-, -, h4⟩ := List.pairwise_append.mp h1
    obtain ⟨t', ht', h0⟩ := List.mem_map.mp hr'
    rw [← h0]
    exact .inr (h4 t' ht' t ht (absorb_transform_bytes t' ht' t ht))
  · rcases List.mem_cons.mp hr' with h0 | hr'
    · rw [h0]
      exact .inl (h3 t (List.mem_append_right _ ht) (claimOnceVtableLabel, vtableCallMut) List.mem_cons_self)
    · rw [List.mem_singleton.mp hr']
      exact .inl (h.gotOff _ (List.mem_append_left _ (htab (transform_mem ht))) _
        (List.mem_append_left _ errno_mem))

/-- `SCRATCH`'s `tls_index` is fixed and apart from a region that the sink's code only reads. -/
theorem LinkOk.tables_key_tls (h : LinkOk proveImageAll) {r' : BitVec 64 × Nat} (hr' : r' ∈ sinkRo) :
    (addrOf scratchTlsIndexLabel, 16) ∈ proveImageAll.fixed ∧
      (Apart (addrOf scratchTlsIndexLabel) 16 r'.1 r'.2 ∨ Apart r'.1 r'.2 (addrOf scratchTlsIndexLabel) 16) := by
  have hslot : claimOnceSlot ∈ proveImageAll.readOnly := List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨_, claim_mem, rfl⟩))
  have htab : ∀ {t}, t ∈ proveImageAll.tables → (addrOf t.1, t.2.length) ∈ proveImageAll.readOnly := fun ht =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, ht, rfl⟩))
  refine ⟨tls_fixed (I := proveImageAll) scratch_mem, .inl ?_⟩
  rcases List.mem_append.mp hr' with hr' | hr'
  · obtain ⟨t, ht, h0⟩ := List.mem_map.mp hr'
    rw [← h0]
    exact h.tlsOff _ scratch_mem _ (htab (absorb_mem ht))
  · rcases List.mem_cons.mp hr' with h0 | hr'
    · rw [h0]
      exact h.tlsOff _ scratch_mem _ hslot
    · rw [List.mem_singleton.mp hr']
      exact h.gotOff _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, scratch_mem, rfl⟩)) _
        (List.mem_append_left _ errno_mem)

/-- A region of `transform`'s tables or `SCRATCH`'s `tls_index` is fixed and apart from a region that the sink's code
only reads. -/
theorem LinkOk.tables_key (h : LinkOk proveImageAll) {r r' : BitVec 64 × Nat}
    (hr : r ∈ ProverAsm.Statement.tableRegions transformTables ++ [(addrOf scratchTlsIndexLabel, 16)])
    (hr' : r' ∈ sinkRo) : r ∈ proveImageAll.fixed ∧ (Apart r.1 r.2 r'.1 r'.2 ∨ Apart r'.1 r'.2 r.1 r.2) := by
  rcases List.mem_append.mp hr with hr | hr
  · exact h.tables_key_tr hr hr'
  · rw [List.mem_singleton.mp hr]
    exact h.tables_key_tls hr'

/-- **`transform`'s tables and `SCRATCH`'s `tls_index` share no byte with what the sink's code only reads.** -/
theorem LinkOk.tables_off (h : LinkOk proveImageAll) {r : BitVec 64 × Nat}
    (hr : r ∈ ProverAsm.Statement.tableRegions transformTables ++ [(addrOf scratchTlsIndexLabel, 16)]) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : ¬ InRegions sinkRo q := fun ⟨r', hr', hin⟩ => by
  have nw : ∀ {r : BitVec 64 × Nat}, r ∈ proveImageAll.fixed → NoWrap r.1 r.2 := fun hr =>
    h.noWrap _ (List.mem_append_left _ hr)
  have key := h.tables_key hr hr'
  rcases key.2 with hk | hk
  · exact Fragment.not_apart (nw key.1) (nw (sinkRo_fixed hr')) hq hin hk
  · exact Fragment.not_apart (nw (sinkRo_fixed hr')) (nw key.1) hin hq hk

variable {σ : RtState} {tb : BitVec 64} {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
  {m : MachineData}

/-- **A read-only region of Prove's image is in its linked place** (`LinkOff`). -/
theorem LinkOk.linkOff (h : LinkOk proveImageAll) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) : LinkOff r where
  got := h.got r (List.mem_append_left _ hr)
  statics := fun q hq ⟨s, hs, hin⟩ => by
    obtain ⟨w, hw, h1, h2⟩ := statics_in hs
    refine h.off r hr w hw q hq ?_
    rw [h1]
    unfold InRange at hin ⊢
    omega

/-- **What the commitment asks of the linked file**, from the four parts of Prove's image that hold at each call, cold
or not. -/
theorem imageAt_of (hl : LinkOk proveImageAll) (hf : FileAt proveImageAll m.dmem) (ho : LoaderAt proveImageAll off m)
    (hh : HeldApart proveImageAll σ tb n unit R buf cap m) (T : Nat) :
    ImageAt T m.dmem where
  tab t ht _ := ⟨hf.table t (absorb_mem ht),
    hl.noWrap _ (List.mem_append_left _ (table_fixed (I := proveImageAll) (absorb_mem ht))),
    hl.linkOff (table_fixed (I := proveImageAll) (absorb_mem ht))⟩
  slot := hl.linkOff (slot_fixed (I := proveImageAll) (s := (claimOnceVtableLabel, vtableCallMut, claimOnceClosureLabel)) claim_mem)
  apart := hl.sink_apart.sublist ((List.Sublist.refl _).append (.cons_cons _ (List.nil_sublist _)))
  sinkVt _ hq := hl.sinkVt_off hq
  inputs := fun _ hr _ hq => hl.tables_off hr hq
  errnoWrap := hl.noWrap _ (List.mem_append_left _ (got_fixed (I := proveImageAll) errno_mem))
  errnoStatics := fun q hq ⟨s, hs, hin⟩ =>
    (hl.linkOff (got_fixed (I := proveImageAll) errno_mem)).statics q hq ⟨s, List.mem_append_left _ hs, hin⟩
  errnoOne _ := ⟨(hh.held _ (List.mem_append_left _ (got_fixed (I := proveImageAll) errno_mem))).1,
    hl.got _ (List.mem_append_left _ (got_fixed (I := proveImageAll) errno_mem))⟩
  index := ⟨(hh.held _ (List.mem_append_left _ (tls_fixed (I := proveImageAll) scratch_mem))).1,
    hl.noWrap _ (List.mem_append_left _ (tls_fixed (I := proveImageAll) scratch_mem)), ho.tls _ scratch_mem⟩
  indexOff := hl.linkOff (tls_fixed (I := proveImageAll) scratch_mem)
  runJt := ⟨hl.noWrap _ (List.mem_append_left _ (jump_fixed (I := proveImageAll) runClosure_jump)), fun i hi => by
    obtain ⟨v, hw, he⟩ := hf.jump _ runClosure_jump i hi
    refine ⟨v.toNat, hw, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
    exact he⟩
  runJtOff := hl.linkOff (jump_fixed (I := proveImageAll) runClosure_jump)
  cxa := ho.cxa

/-- `imageAt_of` at a first call. -/
theorem LoadedImage.imageAt (h : LoadedImage proveImageAll σ tb off n unit R buf cap m) (T : Nat) :
    ImageAt T m.dmem := imageAt_of h.link h.file h.loader h.held T

end

end

#guard_axioms LinkOk.linkOff
#guard_axioms LinkOk.sinkVt_off
#guard_axioms LinkOk.tables_off
#guard_axioms imageAt_of
#guard_axioms LoadedImage.imageAt

end ProverAsm.Contract.Prove.EntryImage
