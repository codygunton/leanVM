module

public import ProverX64V3Clmul.Execute.ExecOnce.ExecLoadedOf
import ProverAsm.Heavy

/-!
# `ExecLoaded` from the image that the C entry has (x86-64)

The C entry's relation is for `proveImage`. The executor reads `execImage`: that image and the objects of `execOnly`.

- `CallImage.add`: the relation for two images together, where the second lists read-only objects only (`ObjectsOnly`);
- `ExecOnlyAt`: what is missing, exactly: the bytes, the alignment and the places of the objects of `execOnly`;
- `CallImage.exec`: the entry's relation and `ExecOnlyAt` give the relation for `execImage`;
- `ExecLink.of_null`: the two facts on the address `0` follow, if no data memory is there. The alignment of `TABLE` stays a premise;
- **`ExecLoaded.first_of_prove`**, **`ExecLoaded.later_of_prove`**: `ExecLoaded` at the first call of the process, and at a later one.

`HoleUnmapped` says nothing of the address `0`, and no clause of `LoadedImage` or `CallImage` does. No image list has the alignment of `TABLE`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- **The read-only objects of `J` at the entry `m`**, beside the image `I`:

- `file`, `align`: their bytes and relocated words, and the alignment;
- `noWrap`, `got`: they do not wrap around and are off the runtime's GOT slots;
- `held`: they are data memory, off the runtime, the heap and the call's objects;
- `off`: they are off the statics and the dispatcher's thread-locals of `I`;
- `gotOff`, `tlsOff`: they are apart from its other GOT slots and its `tls_index`es. -/
structure ObjectsAt [Kraken.Labels] (I J : Image) (σ : RtState) (tb : BitVec 64) (n unit : Nat) (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (m : MachineData) : Prop where
  file : FileAt J m.dmem
  align : ∀ a ∈ J.aligns, (addrOf a.1).toNat % a.2 = 0
  noWrap : ∀ r ∈ J.readOnly, NoWrap r.1 r.2
  got : ∀ r ∈ J.readOnly, GotApart r.1 r.2
  held : ∀ r ∈ J.readOnly, Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ n unit R buf cap m q
  off : ∀ r ∈ J.readOnly, ∀ w ∈ I.writable ++ I.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange w.1 w.2 q
  gotOff : ∀ r ∈ J.readOnly, ∀ l ∈ I.got ++ I.weak, Apart r.1 r.2 (gotAddr l) 8
  tlsOff : ∀ l ∈ I.tls, ∀ r ∈ J.readOnly, Apart (addrOf l) 16 r.1 r.2

/-- **What the C entry's relation lacks of the executor's image**: the objects of `execOnly`. -/
abbrev ExecOnlyAt [Kraken.Labels] := ObjectsAt proveImage execOnly

/-- The image lists read-only objects only, no word of the loader and no static. -/
structure ObjectsOnly (J : Image) : Prop where
  got : J.got = []
  weak : J.weak = []
  tls : J.tls = []
  statics : J.statics = []
  locals : J.locals = []
  groups : J.groups = []

end

public section

section
variable [Kraken.Labels]

/-! ## Two images together -/

variable {I J : Image} {M R : BitVec 64 → Prop} {σ : RtState} {tb buf : BitVec 64} {off n unit cap : Nat} {m : MachineData}

private theorem add_readOnly {r : BitVec 64 × Nat} (h : r ∈ (I.add J).readOnly) : r ∈ I.readOnly ∨ r ∈ J.readOnly := by
  simp only [Image.readOnly, Image.add, ProverAsm.Statement.tableRegions, List.map_append, List.mem_append] at h ⊢
  tauto

omit [Kraken.Labels] in
private theorem add_nil (hJ : ObjectsOnly J) : (I.add J).got = I.got ∧ (I.add J).weak = I.weak ∧ (I.add J).tls = I.tls ∧ (I.add J).statics = I.statics ∧
    (I.add J).locals = I.locals ∧ (I.add J).groups = I.groups := by
  simp only [Image.add, hJ.got, hJ.weak, hJ.tls, hJ.statics, hJ.locals, hJ.groups, List.append_nil, and_self]

/-- A region that both images fix is one of `I`'s or an object of `J`. -/
private theorem add_fixed (hJ : ObjectsOnly J) {r : BitVec 64 × Nat} (h : r ∈ (I.add J).fixed) : r ∈ I.fixed ∨ r ∈ J.readOnly := by
  obtain ⟨e1, e2, e3, -⟩ := add_nil (I := I) hJ
  rcases List.mem_append.1 h with h | h
  · exact (add_readOnly h).imp_left (List.mem_append_left _)
  · unfold Image.loaderWords at h
    rw [e1, e2, e3] at h
    exact .inl (List.mem_append_right _ h)

private theorem add_writable (hJ : ObjectsOnly J) : (I.add J).writable = I.writable := by
  unfold Image.writable
  rw [(add_nil hJ).2.2.2.1]

private theorem add_cells (hJ : ObjectsOnly J) (tb : BitVec 64) : (I.add J).cells tb = I.cells tb := by
  unfold Image.cells
  rw [(add_nil hJ).2.2.2.2.1]

private theorem add_all (hJ : ObjectsOnly J) {r : BitVec 64 × Nat} (h : r ∈ (I.add J).fixed ++ (I.add J).writable) : r ∈ I.fixed ++ I.writable ∨ r ∈ J.readOnly := by
  rw [add_writable hJ] at h
  exact (List.mem_append.1 h).elim (fun h ↦ (add_fixed hJ h).imp_left (List.mem_append_left _)) fun h ↦ .inl (List.mem_append_right _ h)

/-- **The relation for two images together.** -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.CallImage.add (h : CallImage I σ tb off n unit R buf cap m) (hJ : ObjectsOnly J)
    (hx : ObjectsAt I J σ tb n unit R buf cap m) : CallImage (I.add J) σ tb off n unit R buf cap m := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := add_nil (I := I) hJ
  have ew := add_writable (I := I) hJ
  have ec := add_cells (I := I) hJ tb
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun r hr ↦ (add_all hJ hr).elim (h.link.noWrap r) (hx.noWrap r), fun r hr ↦ (add_all hJ hr).elim (h.link.got r) (hx.got r), fun r hr w hw ↦ ?_,
      fun a ha ↦ (List.mem_append.1 ha).elim (h.link.align a) (hx.align a), ?_, fun r hr l hl ↦ ?_, fun l hl r hr ↦ ?_, ?_⟩
    · rw [ew] at hw
      exact (add_fixed hJ hr).elim (fun hr ↦ h.link.off r hr w hw) fun hr ↦ hx.off r hr w (List.mem_append_left _ hw)
    · rw [e4]
      exact h.link.apart
    · rw [e1, e2] at hl
      rw [e3] at hr
      rcases List.mem_append.1 hr with hr | hr
      · exact (add_readOnly hr).elim (fun hr ↦ h.link.gotOff r (List.mem_append_left _ hr) l hl) fun hr ↦ hx.gotOff r hr l hl
      · exact h.link.gotOff r (List.mem_append_right _ hr) l hl
    · rw [e3] at hl
      exact (add_readOnly hr).elim (h.link.tlsOff l hl r) (hx.tlsOff l hl r)
    · rw [e6]
      exact h.link.groups
  · exact ⟨fun t ht ↦ (List.mem_append.1 ht).elim (h.file.table t) (hx.file.table t), fun p hp ↦ (List.mem_append.1 hp).elim (h.file.part p) (hx.file.part p),
      fun s hs ↦ (List.mem_append.1 hs).elim (h.file.slot s) (hx.file.slot s), fun j hj ↦ (List.mem_append.1 hj).elim (h.file.jump j) (hx.file.jump j)⟩
  · refine ⟨?_, ?_, ?_, h.loader.scratch, h.loader.cxa⟩
    · rw [e1]
      exact h.loader.got
    · rw [e2]
      exact h.loader.weak
    · rw [e3]
      exact h.loader.tls
  · refine ⟨fun r hr ↦ (add_all hJ hr).elim (h.held.held r) (hx.held r), ?_, ?_, ?_, fun r hr c hc ↦ ?_, ?_⟩
    · rw [ec]
      exact h.held.cells
    · rw [ec]
      exact h.held.cellsNoWrap
    · rw [ec]
      exact h.held.cellsGot
    · rw [ec] at hc
      exact (add_all hJ hr).elim (fun hr ↦ h.held.cellsOff r hr c hc) fun hr ↦ hx.off r hr c (List.mem_append_right _ hc)
    · rw [e5]
      exact h.held.cellsApart

omit [Kraken.Labels] in
/-- `execOnly` lists read-only objects only. -/
theorem execOnly_objects : ObjectsOnly execOnly := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The entry's image relation for the executor's image.** -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.CallImage.exec (h : CallImage proveImage σ tb off n unit R buf cap m) (hx : ExecOnlyAt σ tb n unit R buf cap m) :
    CallImage execImage σ tb off n unit R buf cap m := h.add execOnly_objects hx

/-! ## The address `0` -/

omit [Kraken.Labels] in
/-- **A mapped object is not at `0`** where no data memory is there. -/
theorem addr_ne_zero {d : DataMem} {a : BitVec 64} {k : Nat} (h : Mapped d a k) (hk : 0 < k) (h0 : d.get? 0 = none) : a ≠ 0 := by
  rintro rfl
  have := h 0 hk
  rw [show (0 : BitVec 64) + BitVec.ofNat 64 0 = 0 from rfl, h0] at this
  cases this

/-- **`ExecLink` from the entry's relation**, where no data memory is at the address `0` and `TABLE` is aligned. -/
theorem ExecLink.of_null (h : CallImage proveImage σ tb off n unit R buf cap m) (h0 : m.dmem.get? 0 = none) (hal : (addrOf Hints.tableLabel).toNat % 8 = 0) :
    ExecLink where
  path := by
    have hm : (hrkPathError, 24) ∈ proveImage.reads := by decide +kernel
    exact addr_ne_zero (h.held.held _ (List.mem_append_left _ (reads_fixed hm))).1 (Nat.succ_pos 23) h0
  tableAt := hal
  tablePos := by
    have hm : (dlogTableLabel, 664) ∈ proveImage.statics := by decide +kernel
    have := addr_ne_zero (h.held.held _ (List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩))).1 (Nat.succ_pos 663) h0
    exact Nat.pos_of_ne_zero fun e ↦ this (BitVec.eq_of_toNat_eq e)

end

section
variable [Host] {M R : BitVec 64 → Prop} {σ : RtState} {tb buf : BitVec 64} {off n unit cap : Nat} {m : MachineData}

/-- The pool's memory is off the objects of `execOnly` too. -/
private theorem memSafe_exec (hM : MemSafe proveImage σ M) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) : MemSafe execImage σ M := fun q hq ↦
  ⟨(hM q hq).1, (hM q hq).2.1, fun ⟨r, hr, hin⟩ ↦ (add_all execOnly_objects hr).elim (fun hr ↦ (hM q hq).2.2 ⟨r, hr, hin⟩) fun hr ↦ hMx q hq ⟨r, hr, hin⟩⟩

/-- **At the first call of the process.** -/
theorem ExecLoaded.first_of_prove (h : LoadedImage proveImage σ tb off n unit R buf cap m) (hx : ExecOnlyAt σ tb n unit R buf cap m) (hh : HoleUnmapped m.dmem)
    (hl : ExecLink) (hp : ExtraPlaced) : ExecLoaded (EntryMine tb n unit R buf cap m fun _ ↦ False) σ m tb off :=
  .of_callImage (h.callImage.exec hx) (fun _ ↦ entryMine_off (h.callImage.exec hx) fun _ h ↦ h.elim) hh hl hp

/-- **At a later call**, with the memory `M` that the pool of an earlier call keeps. `hMx`: `M` has no byte of the objects of `execOnly`. -/
theorem ExecLoaded.later_of_prove (h : CallImage proveImage σ tb off n unit R buf cap m) (hx : ExecOnlyAt σ tb n unit R buf cap m) (hM : MemSafe proveImage σ M)
    (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hh : HoleUnmapped m.dmem) (hl : ExecLink) (hp : ExtraPlaced) :
    ExecLoaded (EntryMine tb n unit R buf cap m M) σ m tb off := .of_later (h.exec hx) (memSafe_exec hM hMx) hh hl hp

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverAsm.Contract.Prove.EntryImage.CallImage.exec
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.ExecLink.of_null
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.ExecLoaded.first_of_prove
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.ExecLoaded.later_of_prove
