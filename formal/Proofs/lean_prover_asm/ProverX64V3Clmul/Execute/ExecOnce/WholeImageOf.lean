module

public import ProverX64V3Clmul.Execute.ExecOnce.ExecOnlyAt
import ProverAsm.Heavy

/-!
# `proveImageAll` from the image that the C entry has (x86-64)

The C entry's relation is for `proveImage`. The run from there to `cpu::prove`, and the stages after it, ask `proveImageAll`. That image has more read-only objects
and nothing else: no GOT slot, `tls_index`, static, thread-local, jump table or group.

- `proveRest`: these objects; `proveAll_sameRest`: there is nothing else;
- `WholeAt`: what is missing of the entry's relation, exactly: the bytes, the alignment and the places of the objects of `proveRest`;
- **`CallImage.whole`**, **`LoadedImage.whole`**: the relation for `proveImageAll` from the entry's and `WholeAt`;
- **`MemSafe.whole`**: the memory `M` that an earlier call keeps is off `proveImageAll` too, if it is off these objects.

**Open**: `WholeAt`, at each call. It is a fact of the linked program and of its loader, as `ExecOnlyAt` is. For `MemSafe.whole`, that `M` has no byte of these objects.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- The elements of `l` that `l'` does not have. -/
def restOf {α : Type _} [DecidableEq α] (l l' : List α) : List α := l.filter fun t ↦ t ∉ l'

/-- The read-only objects of `J` that `I` does not list. -/
def _root_.ProverAsm.Contract.Prove.EntryImage.Image.beyond (J I : Image) : Image where
  tables := restOf J.tables I.tables
  parts := restOf J.parts I.parts
  reads := restOf J.reads I.reads
  aligns := restOf J.aligns I.aligns
  slots := restOf J.slots I.slots

/-- `J` lists nothing beyond `I` but tables, parts, reads, alignments and slots. -/
structure _root_.ProverAsm.Contract.Prove.EntryImage.Image.SameRest (J I : Image) : Prop where
  jumps : ∀ t ∈ J.jumps, t ∈ I.jumps
  got : ∀ t ∈ J.got, t ∈ I.got
  weak : ∀ t ∈ J.weak, t ∈ I.weak
  tls : ∀ t ∈ J.tls, t ∈ I.tls
  statics : ∀ t ∈ J.statics, t ∈ I.statics
  onces : ∀ t ∈ J.onces, t ∈ I.onces
  locals : ∀ t ∈ J.locals, t ∈ I.locals
  groups : ∀ t ∈ J.groups, t ∈ I.groups

/-- **What `proveImageAll` lists and `proveImage` does not.** -/
def proveRest : Image := proveImageAll.beyond proveImage

/-- **What the C entry's relation lacks of `proveImageAll`**: the objects of `proveRest`. -/
abbrev WholeAt [Kraken.Labels] := ObjectsAt proveImage proveRest

end

public section

private theorem sub_rest {α : Type _} [DecidableEq α] (l l' : List α) : l ⊆ l' ++ restOf l l' := fun t ht ↦ by
  by_cases h : t ∈ l'
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_filter.2 ⟨ht, by simpa using h⟩)

theorem beyond_objects (I J : Image) : ObjectsOnly (J.beyond I) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`J` has no object beside `I` and those beyond it.** -/
theorem sub_beyond {I J : Image} (h : J.SameRest I) : J.Sub (I.add (J.beyond I)) where
  tables := sub_rest _ _
  parts := sub_rest _ _
  reads := sub_rest _ _
  aligns := sub_rest _ _
  slots := sub_rest _ _
  jumps := fun _ hx ↦ List.mem_append_left _ (h.jumps _ hx)
  got := fun _ hx ↦ List.mem_append_left _ (h.got _ hx)
  weak := fun _ hx ↦ List.mem_append_left _ (h.weak _ hx)
  tls := fun _ hx ↦ List.mem_append_left _ (h.tls _ hx)
  statics := fun _ hx ↦ List.mem_append_left _ (h.statics _ hx)
  onces := fun _ hx ↦ List.mem_append_left _ (h.onces _ hx)
  locals := fun _ hx ↦ List.mem_append_left _ (h.locals _ hx)
  groups := fun _ hx ↦ List.mem_append_left _ (h.groups _ hx)

/-- **`proveImageAll` has more read-only objects than `proveImage`, and nothing else.** -/
theorem proveAll_sameRest : proveImageAll.SameRest proveImage where
  jumps := by decide +kernel
  got := by decide +kernel
  weak := by decide +kernel
  tls := by decide +kernel
  statics := by decide +kernel
  onces := by decide +kernel
  locals := by decide +kernel
  groups := by decide +kernel

section
variable [Kraken.Labels] {I J : Image} {M R : BitVec 64 → Prop} {σ : RtState} {tb buf : BitVec 64} {off n unit cap : Nat} {m : MachineData}

/-- **The relation for fewer objects.** -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.CallImage.of_sub (h : CallImage J σ tb off n unit R buf cap m) (hs : I.Sub J) :
    CallImage I σ tb off n unit R buf cap m where
  link := h.link.of_sub hs
  file := h.file.of_sub hs
  loader := {
    got := fun l hx ↦ h.loader.got l (hs.got hx)
    weak := fun l hx ↦ h.loader.weak l (hs.weak hx)
    tls := fun l hx ↦ h.loader.tls l (hs.tls hx)
    scratch := h.loader.scratch
    cxa := h.loader.cxa }
  held := {
    held := fun r hr ↦ h.held.held r (hs.all hr)
    cells := fun r hr ↦ h.held.cells r (hs.cells tb hr)
    cellsNoWrap := fun r hr ↦ h.held.cellsNoWrap r (hs.cells tb hr)
    cellsGot := fun r hr ↦ h.held.cellsGot r (hs.cells tb hr)
    cellsOff := fun r hr c hc ↦ h.held.cellsOff r (hs.all hr) c (hs.cells tb hc)
    cellsApart := fun a ha b hb ↦ h.held.cellsApart a (hs.locals ha) b (hs.locals hb) }

private theorem mem_beyond (h : J.SameRest I) {r : BitVec 64 × Nat} (hr : r ∈ J.fixed ++ J.writable) :
    r ∈ I.fixed ++ I.writable ∨ r ∈ (J.beyond I).readOnly := by
  have h0 := (sub_beyond h).all hr
  simp only [Image.fixed, Image.readOnly, Image.loaderWords, Image.writable, Image.add, Image.beyond, ProverAsm.Statement.tableRegions, List.map_append,
    List.mem_append, List.append_nil] at h0 ⊢
  tauto

/-- **The relation for more read-only objects.** -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.CallImage.widen (h : CallImage I σ tb off n unit R buf cap m) (hs : J.SameRest I)
    (hx : ObjectsAt I (J.beyond I) σ tb n unit R buf cap m) : CallImage J σ tb off n unit R buf cap m :=
  (h.add (beyond_objects I J) hx).of_sub (sub_beyond hs)

/-- **With the statics' values too.** -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.LoadedImage.widen (h : LoadedImage I σ tb off n unit R buf cap m) (hs : J.SameRest I)
    (hx : ObjectsAt I (J.beyond I) σ tb n unit R buf cap m) : LoadedImage J σ tb off n unit R buf cap m :=
  let c := h.callImage.widen hs hx
  { link := c.link
    file := c.file
    loader := c.loader
    held := c.held
    first := {
      once := fun o ho ↦ h.first.once o (hs.onces o ho)
      panic := h.first.panic
      std := h.first.std
      random := h.first.random
      inTask := h.first.inTask
      worker := h.first.worker } }

/-- **The memory that an earlier call keeps, for more read-only objects.** -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.MemSafe.widen (h : MemSafe I σ M) (hs : J.SameRest I)
    (hMx : ∀ q, M q → ¬ InRegions (J.beyond I).readOnly q) : MemSafe J σ M := fun q hq ↦
  ⟨(h q hq).1, (h q hq).2.1, fun ⟨r, hr, hin⟩ ↦ (mem_beyond hs hr).elim (fun hr ↦ (h q hq).2.2 ⟨r, hr, hin⟩) fun hr ↦ hMx q hq ⟨r, hr, hin⟩⟩

/-- **The entry's image relation for `proveImageAll`.** -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.CallImage.whole (h : CallImage proveImage σ tb off n unit R buf cap m)
    (hx : WholeAt σ tb n unit R buf cap m) : CallImage proveImageAll σ tb off n unit R buf cap m := h.widen proveAll_sameRest hx

/-- **At the first call of the process**, with the statics' values. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.LoadedImage.whole (h : LoadedImage proveImage σ tb off n unit R buf cap m)
    (hx : WholeAt σ tb n unit R buf cap m) : LoadedImage proveImageAll σ tb off n unit R buf cap m := h.widen proveAll_sameRest hx

/-- **The memory that an earlier call keeps, for `proveImageAll`.** `hMx`: it has no byte of the objects of `proveRest`. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.MemSafe.whole (h : MemSafe proveImage σ M) (hMx : ∀ q, M q → ¬ InRegions proveRest.readOnly q) :
    MemSafe proveImageAll σ M := h.widen proveAll_sameRest hMx

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.proveAll_sameRest
#guard_axioms ProverAsm.Contract.Prove.EntryImage.CallImage.whole
#guard_axioms ProverAsm.Contract.Prove.EntryImage.LoadedImage.whole
#guard_axioms ProverAsm.Contract.Prove.EntryImage.MemSafe.whole
