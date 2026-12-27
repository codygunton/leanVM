module

public import ProverAsm.Contract.Prove.ImageReturn
import ProverAsm.Heavy

/-!
# `transform`'s facts on the image, from the condition at the entry

- `HeldApart.inTaskImage`: `IN_TASK`'s byte of the dispatching thread is off the vtables' `call` slots and off
  `transform`'s tables (`InTaskImage`). `HeldApart.inTask_index`, `HeldApart.inTask_runJt`: it is off `SCRATCH`'s
  `tls_index` and off the jump table `.LJTI627_0`. They speak of addresses only, so they hold in each later state whose
  dispatcher has its block at the same `tb`.
- `FileAt.relJt`: a relative jump table of the image in the form that a walk reads (`RelJtAt`). `RelJtAt.of_same` moves
  it along memory that keeps its bytes.
- `runClosure_jt`: the case of `.LJTI627_0`, 16 bytes, which `RunClosure0` reads.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Commit.X64.Keep (InTaskImage LinkOff runClosureJt)
open ProverX64V3Clmul.Shim (RelJtAt)

@[expose] public section

/-! ## The lists -/

theorem transform_mem {t : Label × List UInt8} (ht : t ∈ ProverAsm.Statement.Commit.X64.transformTables) :
    t ∈ proveImage.tables := by
  refine List.mem_append_right _ ?_
  show t ∈ proveOnly.tables
  unfold proveOnly
  simp only [List.mem_append]
  simp only [ht, true_or, or_true]

theorem transform_slot {v : Label × Label} (hv : v ∈ ProverAsm.Statement.Commit.X64.transformVtables) :
    (v.1, vtableCall, v.2) ∈ proveImage.slots := by
  have h : (v.1, vtableCall, v.2) ∈ callSlots ProverAsm.Statement.Commit.X64.transformVtables :=
    List.mem_map.mpr ⟨v, hv, rfl⟩
  refine List.mem_append_right _ ?_
  show _ ∈ proveOnly.slots
  unfold proveOnly
  simp only [List.mem_append]
  simp only [h, true_or, or_true]

theorem transpose_vtable : ∃ f, (ProverAsm.Statement.Commit.X64.transposeLaneMajorVtableLabel, f) ∈
    ProverAsm.Statement.Commit.X64.transformVtables := ⟨_, List.mem_cons_self⟩

theorem gathered_vtable : ∃ f, (ProverAsm.Statement.Commit.X64.gatheredRunVtableLabel, f) ∈
    ProverAsm.Statement.Commit.X64.transformVtables :=
  ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

theorem inTask_local : (inTaskDtpoffLabel, 1) ∈ proveImage.locals := by decide +kernel

section
variable [Kraken.Labels] {I : Image} {σ : RtState} {tb : BitVec 64} {off n unit : Nat} {R : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {m : MachineData} {d d' : DataMem} {jt : Label} {ts : List Label}

/-! ## `IN_TASK` -/

/-- `IN_TASK`'s byte is in nothing that the program only reads. -/
theorem HeldApart.inTask_off (h : HeldApart proveImage σ tb n unit R buf cap m) {r : BitVec 64 × Nat}
    (hr : r ∈ proveImage.fixed) : ¬ InRange r.1 r.2 (tb + addrOf inTaskDtpoffLabel) := fun hq => by
  refine h.cellsOff r (List.mem_append_left _ hr) (tb + addrOf inTaskDtpoffLabel, 1)
    (List.mem_map.mpr ⟨_, inTask_local, rfl⟩) _ hq ?_
  show (tb + addrOf inTaskDtpoffLabel - (tb + addrOf inTaskDtpoffLabel)).toNat < 1
  rw [BitVec.sub_self]
  decide

/-- A `call` slot of a vtable that `transform` uses is one of the image's fixed regions. -/
theorem vtable_fixed {l f : Label} (hv : (l, f) ∈ ProverAsm.Statement.Commit.X64.transformVtables) :
    (addrOf l + BitVec.ofNat 64 vtableCall, 8) ∈ proveImage.fixed :=
  slot_fixed (I := proveImage) (s := (l, vtableCall, f)) (transform_slot (v := (l, f)) hv)

theorem gathered_fixed : (addrOf ProverAsm.Statement.Commit.X64.gatheredRunVtableLabel +
    BitVec.ofNat 64 vtableCall, 8) ∈ proveImage.fixed :=
  gathered_vtable.elim fun _ hv => vtable_fixed hv

theorem transpose_fixed : (addrOf ProverAsm.Statement.Commit.X64.transposeLaneMajorVtableLabel +
    BitVec.ofNat 64 vtableCall, 8) ∈ proveImage.fixed :=
  transpose_vtable.elim fun _ hv => vtable_fixed hv

theorem transformTable_fixed {t : Label × List UInt8} (ht : t ∈ ProverAsm.Statement.Commit.X64.transformTables) :
    (addrOf t.1, t.2.length) ∈ proveImage.fixed :=
  table_fixed (I := proveImage) (transform_mem ht)

/-- The parts of `InTaskImage` for one address, from a fact on each region that the image fixes. -/
theorem inTaskImage_of {q : BitVec 64} (T : Nat) (h : ∀ a n, (a, n) ∈ proveImage.fixed → ¬ InRange a n q) :
    InTaskImage T q :=
  ⟨fun _ => h _ _ gathered_fixed, fun _ => h _ _ transpose_fixed, fun _ ht => h _ _ (transformTable_fixed ht)⟩

/-- **`IN_TASK`'s byte is off the vtables' `call` slots and off `transform`'s tables**, for each number of threads. -/
theorem HeldApart.inTaskImage (h : HeldApart proveImage σ tb n unit R buf cap m) (T : Nat) :
    InTaskImage T (tb + addrOf inTaskDtpoffLabel) :=
  inTaskImage_of T fun _ _ hr => h.inTask_off hr

theorem HeldApart.inTask_index (h : HeldApart proveImage σ tb n unit R buf cap m) :
    ¬ InRange (addrOf scratchTlsIndexLabel) 16 (tb + addrOf inTaskDtpoffLabel) :=
  h.inTask_off (tls_fixed scratch_mem)

theorem HeldApart.inTask_runJt (h : HeldApart proveImage σ tb n unit R buf cap m) :
    ¬ InRange (addrOf ".LJTI627_0") 16 (tb + addrOf inTaskDtpoffLabel) :=
  h.inTask_off (jump_fixed runClosure_jump)

/-! ## The jump tables -/

omit [Kraken.Labels] in
theorem ofNat_mod (x : Nat) : UInt8.ofNat x = UInt8.ofNat (x % 256) := by
  apply UInt8.toNat_inj.mp
  simp

/-- **A jump table of the image as a walk reads it.** -/
theorem FileAt.relJt (h : FileAt I d) (hl : LinkOk I) (hj : (jt, ts) ∈ I.jumps) : RelJtAt d jt ts := by
  refine ⟨fun k hk => ?_, hl.noWrap _ (List.mem_append_left _ (jump_fixed hj)), fun i hi => ?_⟩
  · obtain ⟨v, hw, -⟩ := h.jump _ hj (k / 4) (show k / 4 < ts.length by omega)
    have hb := hw.1 (k % 4) (Nat.mod_lt _ (by decide))
    rw [ProverAsm.Runtime.add_ofNat_add, Nat.div_add_mod] at hb
    exact hb
  · obtain ⟨v, hw, he⟩ := h.jump _ hj i hi
    refine ⟨v, fun k hk => ?_, he⟩
    have hk' : k < 4 := by simpa only [List.length_map, List.length_range] using hk
    refine (hw.byte hk').trans ?_
    rw [List.getElem_map, List.getElem_range]
    exact congrArg some (ofNat_mod _)

/-- **The table along memory that keeps its bytes.** -/
theorem RelJtAt.of_same (h : RelJtAt d jt ts)
    (hs : ∀ q, InRange (addrOf jt) (4 * ts.length) q → d'.get? q = d.get? q) : RelJtAt d' jt ts := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi => (congrArg Option.isSome (hs _ (ProverAsm.Runtime.inRange_add hi))).trans (h1 i hi), h2,
    fun j hj => ?_⟩
  obtain ⟨v, hb, he⟩ := h3 j hj
  refine ⟨v, fun i hi => ?_, he⟩
  have hi' : i < 4 := by simpa only [List.length_map, List.length_range] using hi
  refine (hs _ ?_).trans (hb i hi)
  have hr : InRange (addrOf jt) (4 * ts.length) (addrOf jt + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 i) := by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact ProverAsm.Runtime.inRange_add (by omega)
  exact hr

/-- **`.LJTI627_0` at a call**, cold or not: its entries, its linked place, and that it is off the runtime's memory, the
live heap blocks and the call's objects. -/
theorem runClosure_jt (h : CallImage proveImage σ tb off n unit R buf cap m) :
    RelJtAt m.dmem ".LJTI627_0" runClosureJt ∧ LinkOff (addrOf ".LJTI627_0", 16) ∧
      ∀ q, InRange (addrOf ".LJTI627_0") 16 q → OffRun σ n unit R buf cap m q :=
  ⟨h.file.relJt h.link runClosure_jump, h.link.linkOff (jump_fixed runClosure_jump),
    (h.held.held _ (List.mem_append_left _ (jump_fixed runClosure_jump))).2⟩

end

end

#guard_axioms HeldApart.inTaskImage
#guard_axioms HeldApart.inTask_index
#guard_axioms HeldApart.inTask_runJt
#guard_axioms FileAt.relJt
#guard_axioms RelJtAt.of_same
#guard_axioms runClosure_jt

end ProverAsm.Contract.Prove.EntryImage
