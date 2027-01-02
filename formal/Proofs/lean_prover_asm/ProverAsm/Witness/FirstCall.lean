module

public import ProverX64V3Clmul.Execute.ExecOnce.ProveFirst
public import ProverAsm.Witness.EntryProve
public import ProverAsm.Witness.LibHost
import ProverX64V3Clmul.Shim.Main
import ProverAsm.Heavy
public meta import ProverAsm.Witness.EntryProve
public meta import ProverAsm.Witness.ImageProveFits
public meta import ProverAsm.Witness.PlaceCells
public meta import ProverAsm.Witness.PlaceHost
public meta import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom

/-!
# A state at the first call of Prove

`firstCall_witness`: a host and a state on it with the premises of `prove_published_first` on the entry's state (`LoadedImage entryImage`, `ProcessStart`, `ProveInput`), `ExecLink`,
and the two bounds of `ProveLibraryDf` on Prove's stack. The theorem has no premise. So these premises do not exclude each other. **It shows consistency only. It says nothing of a real process.**

- The state is that of `EntryProve`, with the executor's own objects (`execOnly`) in the image and `0x20000` bytes of stack, more than `ProveLibraryDf` asks for the runtime's `64`.
- The host has labels and no code: the thread-locals' offsets and the GOT slots at small addresses, then a window of `0x4000` bytes for each label of the image and for each target
  of a jump table. So no function is placed there, and no contract of the library is stated.
- The input is one instruction, the output's buffer is empty at the address `0`, and the heap has no live block.

`loadedX`, `startX` and `inputX` are for each host with these addresses (`HostFacts`, and the windows of `entryLabels`).
-/

namespace ProverAsm.Witness.FirstCall

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.EntryLoaded (dm argR wInput nat_ofNat nat_add no_buf not_own dm_get)

@[expose] public section

/-! ## The labels -/

/-- **The labels with a window**: those of Prove's image first, as `HostFacts` asks, then the executor's, the targets of the jump tables and the destructors' registration. -/
def entryLabels : List Label :=
  proveLabels ++ (labels execOnly ++ (proveImageAll.jumps.flatMap (·.2) ++ ["__cxa_thread_atexit_impl"]))

theorem few_labels : entryLabels.length ≤ 0x3C00 := by heavy_decide

private theorem mem_nil {α : Type} {l : List α} {x : α} (h : x ∈ l ++ []) : x ∈ l := (List.append_nil l) ▸ h

private theorem fixed_add {I J : Image} {l : Label} : l ∈ fixedLabels (I.add J) ↔ l ∈ fixedLabels I ∨ l ∈ fixedLabels J := by
  simp only [fixedLabels, readOnlyLabels, Image.add, List.map_append, List.mem_append]
  tauto

private theorem labels_add {I J : Image} {l : Label} (h : l ∈ labels (I.add J)) : l ∈ labels I ∨ l ∈ labels J := by
  simp only [labels, fixedLabels, readOnlyLabels, Image.add, List.map_append, List.mem_append] at h ⊢
  tauto

theorem entry_labels {l : Label} (h : l ∈ labels entryImage) : l ∈ entryLabels :=
  (labels_add h).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_left _ h)

/-- A label of Prove's image has the same window in both lists. -/
theorem idxAddr_prove {l : Label} (h : l ∈ proveLabels) : idxAddr entryLabels l = idxAddr proveLabels l := by
  unfold idxAddr entryLabels
  rw [List.idxOf_append_of_mem h]

/-! ## The lists of the larger image -/

private theorem exec_small : (∀ p ∈ execOnly.parts, p.2.1 + p.2.2.length ≤ 0x4000) ∧ (∀ s ∈ execOnly.slots, s.2.1 + 8 ≤ 0x4000) ∧
    (∀ r ∈ execOnly.reads, r.2 ≤ 0x4000) ∧ ∀ a ∈ execOnly.aligns, a.2 ∣ 0x4000 := by heavy_decide

private theorem prove_aligns : ∀ a ∈ proveImageAll.aligns, a.2 ∣ 0x4000 := by heavy_decide

/-- No `tls_index` and no static of Prove's image has the label of an object of `execOnly`. -/
private theorem exec_off : ∀ k ∈ (proveImageAll.tls ++ proveImageAll.statics.map (·.1)).map labelKey, k ∉ (fixedLabels execOnly).map labelKey := by
  heavy_decide

/-- **The lists fit the windows.** -/
theorem entry_fits : Fits entryImage (idxAddr entryLabels) (fun _ ↦ 0x4000) where
  tables t ht := prove_fits.tables t (mem_nil ht)
  parts p hp := (List.mem_append.1 hp).elim (prove_fits.parts p) (exec_small.1 p)
  slots s hs := (List.mem_append.1 hs).elim (prove_fits.slots s) (exec_small.2.1 s)
  jumps j hj := prove_fits.jumps j (mem_nil hj)
  reads r hr := (List.mem_append.1 hr).elim (prove_fits.reads r) (exec_small.2.2.1 r)
  tls _ _ := show 16 ≤ 0x4000 by decide
  tlsOff l hl h := by
    have hl : l ∈ proveImageAll.tls := mem_nil hl
    have h' : l ∈ readOnlyLabels proveImageAll ∨ l ∈ readOnlyLabels execOnly := by
      simp only [readOnlyLabels, entryImage, Image.add, List.map_append, List.mem_append] at h ⊢
      tauto
    exact h'.elim (prove_fits.tlsOff l hl) fun h ↦ not_mem_of_keys exec_off (List.mem_append_left _ hl) (List.mem_append_left _ h)
  statics s hs := prove_fits.statics s (mem_nil hs)
  off s hs h := by
    have hs : s ∈ proveImageAll.statics := mem_nil hs
    exact (fixed_add.1 h).elim (prove_fits.off s hs) (not_mem_of_keys exec_off (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩)))
  once a ha b hb := prove_fits.once a (mem_nil ha) b (mem_nil hb)
  align a ha := idxAddr_align _ _ ((List.mem_append.1 ha).elim (prove_aligns a) (exec_small.2.2.2 a))
  groupTables g hg := ⟨fun t ht ↦ List.mem_append_left _ ((prove_fits.groupTables g (mem_nil hg)).1 t ht), (prove_fits.groupTables g (mem_nil hg)).2⟩
  groupSlots g hg :=
    let ⟨h1, h2⟩ := prove_fits.groupSlots g (mem_nil hg)
    ⟨fun s hs ↦ ⟨fixed_add.2 (.inl (h1 s hs).1), (h1 s hs).2⟩, h2⟩
  groupApart g hg := prove_fits.groupApart g (mem_nil hg)

private theorem piece_add {p : Piece} (h : p ∈ ImageWindows.pieces entryImage) : p ∈ ImageWindows.pieces proveImageAll ∨ p ∈ ImageWindows.pieces execOnly := by
  simp only [ImageWindows.pieces, entryImage, Image.add, List.map_append, List.mem_append] at h ⊢
  tauto

/-- The numbers of the labels of the executor's own pieces. -/
def execKeys : List Nat := (ImageWindows.pieces execOnly).map fun p ↦ labelKey p.label

private theorem exec_self : checkPairs (ImageWindows.pieces execOnly) = true := by heavy_decide

/-- **The kernel's check**: a piece of Prove's image with the label of one of the executor's has the same bytes where they overlap. -/
private theorem exec_check : (((ImageWindows.pieces proveImageAll).filter fun q ↦ execKeys.any (Nat.beq (labelKey q.label))).all fun q ↦
    (ImageWindows.pieces execOnly).all fun p ↦ agree p q) = true := by heavy_decide

/-- **All that the image lists agrees.** -/
theorem entry_consistent [Host] : Consistent (ImageWindows.pieces entryImage) := by
  have mixed : ∀ p ∈ ImageWindows.pieces execOnly, ∀ q ∈ ImageWindows.pieces proveImageAll, Agrees p q := fun p hp q hq ↦ by
    by_cases he : labelKey p.label = labelKey q.label
    · refine agree_sound (List.all_eq_true.1 (List.all_eq_true.1 exec_check q (List.mem_filter.2 ⟨hq, ?_⟩)) p hp)
      exact List.any_eq_true.2 ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, by rw [he]; exact Nat.beq_refl _⟩
    · exact agrees_of_key he
  intro p hp q hq
  rcases piece_add hp with hp | hp <;> rcases piece_add hq with hq | hq
  · exact prove_consistent p hp q hq
  · exact (mixed q hq p hp).symm
  · exact mixed p hp q hq
  · exact checkPairs_sound exec_self p hp q hq

private theorem zero_exec : ∀ k ∈ zeroLabels.map labelKey, k ∉ ((ImageWindows.pieces execOnly).map (·.label)).map labelKey := by heavy_decide

private theorem once_small : ∀ o ∈ proveImageAll.onces, o.1 ∈ proveImageAll.statics.map (·.1) ∧ o.2 + 4 ≤ 0x4000 := by heavy_decide

/-! ## The memory -/

section
variable [Host] {G C : Label → Nat}

omit [Host] in
/-- **The host has a window for each label.** -/
def InWindows [Kraken.Labels] : Prop := ∀ l ∈ entryLabels, addrOf l = BitVec.ofNat 64 (idxAddr entryLabels l)

/-- The memory's bytes: the image's in the windows, and those of `EntryProve` elsewhere. -/
def bytX (G C : Label → Nat) (i : Nat) : UInt8 :=
  if 0x1000000 ≤ i ∧ i < 0x1000000 + 0x4000 * entryLabels.length then imgByte entryLabels (ImageWindows.pieces entryImage) i else bytP G C i

/-- The entry's data memory: every byte below `0x40001000`. -/
def dX (G C : Label → Nat) : DataMem := writeBytes ∅ 0#64 (bytX G C) 0x40001000

/-- The entry's state. -/
def mX (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x28000000, rsi := 0x28000300 }
  dmem := dX G C
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- The stack of the call. -/
abbrev stackX : Nat := 0x20000

/-- The call: the runtime's budget is `64`, the buffer is empty. -/
def bX (G C : Label → Nat) : ProverX64V3Clmul.Shim.Ctx where
  k := 0
  m0 := mX G C
  rt := wrt 64
  S := 130160
  σ₀ := σ0
  buf := 0#64
  cap := 0

theorem dX_get (p : BitVec 64) : (dX G C).get? p = if p.toNat < 0x40001000 then some (bytX G C p.toNat) else none := by
  rw [dX, get?_writeBytes _ _ _ _ _ (by decide), BitVec.sub_zero, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]

theorem dX_mapped {A n : Nat} (h : A + n ≤ 0x40001000) : Mapped (dX G C) (BitVec.ofNat 64 A) n := fun i hi ↦ by
  rw [dX_get, ite_eq_left (by rw [nat_add (by omega)]; omega)]
  rfl

/-- Outside the windows the memory is `EntryProve`'s. -/
theorem dX_far {p : BitVec 64} (h : p.toNat < 0x1000000 ∨ 0x10000000 ≤ p.toNat) : (dX G C).get? p = (dP G C).get? p := by
  have hn := few_labels
  have e : bytX G C p.toNat = bytP G C p.toNat := by
    unfold bytX
    exact ite_eq_right (by omega)
  rw [dX_get, dP_get, e]

/-- A word outside the windows. -/
theorem far_word {a : BitVec 64} {n v : Nat} (h : ProverAsm.Runtime.WordAt (dP G C) a n v)
    (hf : ∀ i < n, (a + BitVec.ofNat 64 i).toNat < 0x1000000 ∨ 0x10000000 ≤ (a + BitVec.ofNat 64 i).toNat) : ProverAsm.Runtime.WordAt (dX G C) a n v :=
  h.of_agree fun i hi ↦ dX_far (hf i hi)

theorem holdsX : Holds entryLabels (ImageWindows.pieces entryImage) (dX G C) := fun a h1 h2 ↦ by
  have hn := few_labels
  rw [dX_get, nat_ofNat (by omega), ite_eq_left (by omega)]
  refine congrArg some ?_
  unfold bytX
  exact ite_eq_left ⟨h1, h2⟩

/-- The callees' stack and Prove's frame, as one number. -/
theorem stack_eq : ProverX64V3Clmul.Shim.frameSize + (bX G C).S = stackX := by
  have h1 : ProverX64V3Clmul.Shim.frameSize = 912 := rfl
  have h2 : (bX G C).S = 130160 := rfl
  have h3 : stackX = 131072 := rfl
  omega

/-- The stack is enough for `ProveLibraryDf`. -/
theorem stack_room : (bX G C).rt.budget + 128448 ≤ (bX G C).S ∧ 2 * (bX G C).rt.budget + 9936 ≤ (bX G C).S := by
  have h1 : (bX G C).rt.budget = 64 := rfl
  have h2 : (bX G C).S = 130160 := rfl
  omega

/-! ## The five parts of the image -/

theorem windowsX (hF : HostFacts G C) (hX : InWindows) :
    Windows (labels entryImage) (entryImage.got ++ entryImage.weak) (idxAddr entryLabels) (fun _ ↦ 0x4000) G 160 4744 := by
  have gs : ∀ {l}, l ∈ entryImage.got ++ entryImage.weak → l ∈ proveImageAll.got ++ proveImageAll.weak := fun h ↦
    (List.mem_append.1 h).elim (fun h ↦ List.mem_append_left _ (mem_nil h)) fun h ↦ List.mem_append_right _ (mem_nil h)
  have hn := few_labels
  have W : Windows entryLabels (entryImage.got ++ entryImage.weak) (idxAddr entryLabels) (fun _ ↦ 0x4000) G 160 4744 :=
    idxWindows (by omega) (by decide) hX
      (fun l hl ↦ hF.slot l ((List.mem_append.1 hl).elim (fun h ↦ List.mem_append_left _ (gs h)) (List.mem_append_right _)))
      fun a ha b hb ↦ (hF.slots a (List.mem_append_left _ (gs ha)) b (List.mem_append_right _ hb)).resolve_left fun he ↦ syms_got b hb (he ▸ gs ha)
  exact ⟨fun l hl ↦ W.addr l (entry_labels hl), fun l hl ↦ W.top l (entry_labels hl), fun l hl ↦ W.got l (entry_labels hl),
    fun a ha b hb ↦ W.apart a (entry_labels ha) b (entry_labels hb), W.slot, W.slots, W.slotTop⟩

/-- A word of a GOT slot. -/
theorem slotX (hF : HostFacts G C) {l : Label} (hl : l ∈ slotLabels) : ProverAsm.Runtime.WordAt (dX G C) (gotAddr l) 8 (addrOf l).toNat := by
  obtain ⟨e, h1, h2⟩ := hF.slot l hl
  refine far_word (slot_word hF hl) fun i hi ↦ .inl ?_
  rw [e, nat_add (by omega)]
  omega

/-- The bytes of the labels with no piece are `0`. -/
theorem zeroX (hX : InWindows) {l : Label} (hl : l ∈ zeroLabels) {o n : Nat} (hn : o + n ≤ 0x4000) :
    ProverAsm.Runtime.WordAt (dX G C) (addrOf l + BitVec.ofNat 64 o) n 0 := by
  have hm : l ∈ entryLabels := List.mem_append_left _ (zero_labels l hl)
  rw [hX l hm]
  refine zero_img holdsX hm (fun q hq e ↦ ?_) hn
  rcases piece_add hq with hq | hq
  · exact not_mem_of_keys zero_off hl (e ▸ piece_label hq)
  · exact not_mem_of_keys zero_exec hl (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩)

theorem zeroX0 (hX : InWindows) {l : Label} (hl : l ∈ zeroLabels) {n : Nat} (hn : n ≤ 0x4000) : ProverAsm.Runtime.WordAt (dX G C) (addrOf l) n 0 := by
  have h := zeroX (G := G) (C := C) hX hl (o := 0) (n := n) (by omega)
  rwa [show addrOf l + BitVec.ofNat 64 0 = addrOf l from BitVec.add_zero _] at h

/-- The thread's block is outside the windows. -/
theorem cell_far (hF : HostFacts G C) {c : Label × Nat} (hc : c ∈ proveImageAll.locals) {i : Nat} (hi : i < c.2) :
    0x10000000 ≤ (tbP + addrOf c.1 + BitVec.ofNat 64 i).toNat := by
  have h := (hF.cell c hc).2
  rw [cell_addr hF hc, nat_add (by omega)]
  omega

/-- A word of a thread-local, `k` bytes on. -/
theorem cell_word (hF : HostFacts G C) {c : Label × Nat} (hc : c ∈ proveImageAll.locals) {k n v : Nat} (hk : k + n ≤ c.2)
    (h : ProverAsm.Runtime.WordAt (dP G C) (tbP + addrOf c.1 + BitVec.ofNat 64 k) n v) :
    ProverAsm.Runtime.WordAt (dX G C) (tbP + addrOf c.1 + BitVec.ofNat 64 k) n v := far_word h fun i hi ↦ .inr (by
  rw [ProverAsm.Runtime.add_ofNat_add]
  exact cell_far hF hc (by omega))

theorem cell_word0 (hF : HostFacts G C) {c : Label × Nat} (hc : c ∈ proveImageAll.locals) {n v : Nat} (hk : n ≤ c.2)
    (h : ProverAsm.Runtime.WordAt (dP G C) (tbP + addrOf c.1) n v) : ProverAsm.Runtime.WordAt (dX G C) (tbP + addrOf c.1) n v :=
  far_word h fun i hi ↦ .inr (cell_far hF hc (by omega))

/-- A region of the image is below the heap. -/
theorem regionX (hF : HostFacts G C) (hX : InWindows) {r : BitVec 64 × Nat} (hr : r ∈ entryImage.fixed ++ entryImage.writable) :
    ∃ A, r.1 = BitVec.ofNat 64 A ∧ A + r.2 ≤ 0x10000000 := by
  have hn := few_labels
  have key : ∀ l ∈ labels entryImage, Inside (idxAddr entryLabels) (fun _ ↦ 0x4000) l r → ∃ A, r.1 = BitVec.ofNat 64 A ∧ A + r.2 ≤ 0x10000000 := fun l hl h ↦ by
    obtain ⟨B, e, -, h2⟩ := h
    have hx : entryLabels.idxOf l < entryLabels.length := List.idxOf_lt_length_of_mem (entry_labels hl)
    have h2 : B + r.2 ≤ idxAddr entryLabels l + 0x4000 := h2
    unfold idxAddr at h2
    exact ⟨B, e, by omega⟩
  have W := windowsX hF hX
  rcases List.mem_append.1 hr with hr | hr
  · rcases fixed_inside W entry_fits hr with ⟨l, hl, h⟩ | ⟨l, hl, rfl⟩
    · exact key l (fixed_labels hl) h
    · obtain ⟨e, -, h2⟩ := W.slot l (List.mem_append_left _ hl)
      exact ⟨G l, e, Nat.le_trans h2 (by decide)⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    exact key s.1 (static_labels hs) (static_inside W entry_fits hs)

/-! ## The call -/

/-- The stack below the return address is mapped. -/
theorem stack_okX : StackOk (mX G C) stackX :=
  ⟨show 0x20000 ≤ (0x40000008#64).toNat by decide, show (0x40000008#64).toNat + 8 ≤ 2 ^ 64 by decide,
    show Mapped (dX G C) (0x40000008#64 - BitVec.ofNat 64 0x20000) (0x20000 + 8) from
      (show 0x40000008#64 - BitVec.ofNat 64 0x20000 = BitVec.ofNat 64 0x3FFE0008 by decide) ▸ dX_mapped (by decide)⟩

theorem stack_atX {q : BitVec 64} (h : scratchRet (mX G C) stackX q) : 0x3FFE0008 ≤ q.toNat ∧ q.toNat < 0x40000010 := by
  have h : InRange (0x40000008#64 - BitVec.ofNat 64 0x20000) (0x20000 + 8) q := h
  rw [show 0x40000008#64 - BitVec.ofNat 64 0x20000 = BitVec.ofNat 64 0x3FFE0008 by decide] at h
  exact rgN h (by decide)

theorem out_atX {q : BitVec 64} (h : InRange (reg (mX G C) .rsi) 32 q) : 0x28000300 ≤ q.toNat ∧ q.toNat < 0x28000320 :=
  rgN (A := 0x28000300) (n := 32) h (by decide)

/-- A byte below the heap, or in the thread's block, is off the run. -/
theorem off_runX {q : BitVec 64} (h : q.toNat < 0x10000000 ∨ 0x30000000 ≤ q.toNat ∧ q.toNat < 0x31000000) :
    OffRun σ0 stackX 1 argR 0#64 0 (mX G C) q := by
  refine ⟨not_own (by omega), (fun _ hb ↦ nomatch hb), ?_⟩
  rintro (hq | hq | hq | hq)
  · unfold argR at hq
    omega
  · have := out_atX hq
    omega
  · exact no_buf hq
  · have := stack_atX hq
    omega

theorem heldX (hF : HostFacts G C) (hX : InWindows) : HeldApart entryImage σ0 tbP stackX 1 argR 0#64 0 (mX G C) := by
  have hc : ∀ {r}, r ∈ entryImage.cells tbP → r ∈ proveImageAll.cells tbP := fun h ↦ by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    exact List.mem_map.2 ⟨c, mem_nil hc, rfl⟩
  have hP := held_apart hF
  exact {
    held := fun r hr ↦ by
      obtain ⟨A, e, h⟩ := regionX hF hX hr
      rw [e]
      refine ⟨dX_mapped (by omega), fun q hq ↦ off_runX ?_⟩
      have := rgN hq (by omega)
      omega
    cells := fun r hr ↦ by
      obtain ⟨A, e, h1, h2⟩ := cell_at hF (hc hr)
      rw [e]
      refine ⟨dX_mapped (by omega), fun q hq ↦ off_runX ?_⟩
      have := rgN hq (by omega)
      omega
    cellsNoWrap := fun r hr ↦ hP.cellsNoWrap r (hc hr)
    cellsGot := fun r hr ↦ hP.cellsGot r (hc hr)
    cellsOff := fun r hr c hc' q hq hq' ↦ by
      obtain ⟨A, e, h⟩ := regionX hF hX hr
      obtain ⟨B, e', h3, h4⟩ := cell_at hF (hc hc')
      rw [e] at hq
      rw [e'] at hq'
      have := rgN hq (by omega)
      have := rgN hq' (by omega)
      omega
    cellsApart := fun a ha c hc ↦ hP.cellsApart a (mem_nil ha) c (mem_nil hc) }

theorem firstX (hF : HostFacts G C) (hX : InWindows) : FirstState entryImage tbP (dX G C) where
  once := onceAt holdsX entry_consistent
    (fun o ho ↦ ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (once_small o (mem_nil ho)).1)), (once_small o (mem_nil ho)).2⟩) hX
  panic := zeroX0 hX zero_mem.1.1 (n := 8) (by decide)
  std := by
    have hs := proveImageAll_statics.hooks
    have h := cell_word0 (n := 8) hF hs (by decide) (first_state hF).std.2.2.1
    have h' := cell_word (k := 8) (n := 1) hF hs (by decide) (cell_zero hF hs locals_ne.2.2 (o := 8) (n := 1) (by decide))
    exact ⟨zeroX0 hX zero_mem.1.2.1 (n := 4) (by decide), .inr (.inl (zeroX0 hX zero_mem.1.2.2 (n := 8) (by decide))), h, ⟨0, by decide, h'⟩,
      .inl (zeroX0 hX zero_mem.2.1 (n := 8) (by decide))⟩
  random := ⟨⟨0, by decide, zeroX0 hX zero_mem.2.2.1 (n := 1) (by decide)⟩, ⟨0, by decide, zeroX0 hX zero_mem.2.2.2.1 (n := 1) (by decide)⟩,
    .inr (zeroX0 hX zero_mem.2.2.2.2 (n := 4) (by decide))⟩
  inTask := cell_word0 hF proveImageAll_statics.inTask (Nat.le_refl _) (first_state hF).inTask
  worker := cell_word0 hF proveImageAll_statics.worker (Nat.le_refl _) (first_state hF).worker

/-- **The loaded image**, with the executor's objects. -/
theorem loadedX (hF : HostFacts G C) (hX : InWindows) :
    LoadedImage entryImage σ0 tbP (C scratchDtpoffLabel) stackX 1 argR 0#64 0 (mX G C) where
  link := linkOk (windowsX hF hX) entry_fits
  file := fileAt holdsX entry_consistent entry_fits (fun _ ↦ entry_labels) (Nat.le_trans few_labels (by decide)) hX fun j hj ↦ hF.near j (mem_nil hj)
  loader := {
    got := fun l hl ↦ slotX hF (List.mem_append_left _ (List.mem_append_left _ (mem_nil hl)))
    weak := fun l hl ↦ .inl (slotX hF (List.mem_append_left _ (List.mem_append_right _ (mem_nil hl))))
    tls := fun l hl ↦ zeroX hX (List.mem_append_left _ (mem_nil hl)) (o := 8) (n := 8) (by decide)
    scratch := (hF.cell _ proveImageAll_statics.scratch).1.symm
    cxa := hF.cxa }
  held := heldX hF hX
  first := firstX hF hX

theorem startX (hF : HostFacts G C) : ProcessStart σ0 tbP (C scratchDtpoffLabel) (dX G C) where
  main := (process_start hF).main
  workers := (process_start hF).workers
  scratch := by
    have hs := proveImageAll_statics.scratch
    have e : scratchCell tbP (C scratchDtpoffLabel) = tbP + addrOf scratchDtpoffLabel := by
      unfold scratchCell
      rw [(hF.cell _ hs).1]
    have hm : C scratchDtpoffLabel + 40 ≤ 160 := (hF.cell _ hs).2
    obtain ⟨w0, w1, w2, ⟨len, w3, hl⟩, ⟨s, w4, h4⟩, h5, h6, -, -, h9⟩ := (process_start hF).scratch
    rw [e] at w0 w1 w2 w3 w4 h9 ⊢
    refine ⟨(cell_word0 hF hs (by decide) w0 :), (cell_word (k := 8) hF hs (by decide) w1 :), (cell_word (k := 16) hF hs (by decide) w2 :),
      ⟨len, (cell_word (k := 24) hF hs (by decide) w3 :), hl⟩, ⟨s, (cell_word (k := 32) hF hs (by decide) w4 :), h4⟩, h5, h6,
      fun i hi ↦ absurd hi (Nat.not_lt_zero i), ?_, h9⟩
    have ha : tbP + addrOf scratchDtpoffLabel = BitVec.ofNat 64 (0x30000000 + C scratchDtpoffLabel) := (cell_addr hF hs :)
    rw [ha]
    exact dX_mapped (show 0x30000000 + C scratchDtpoffLabel + 40 ≤ 0x40001000 by omega)

theorem rtX (hF : HostFacts G C) : RtPre (wrt 64) stackX σ0 (mX G C) := by
  obtain ⟨-, hi, hl, -, hg, -⟩ := rtPre hF
  have hown : ∀ p, σ0.own p → 0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000 := fun p hp ↦ Classical.byContradiction fun h ↦ not_own (by omega) hp
  refine ⟨stack_okX, (wrt 64).inv_frame _ _ _ hi fun p hp ↦ dX_far (.inr (hown p hp).1), ⟨hl.1, hl.2.1, fun _ h ↦ nomatch h⟩, fun p hp ho ↦ ?_,
    ⟨fun l hl ↦ ⟨slotX hF (List.mem_append_right _ hl), (hg.1 l hl).2⟩, hg.2⟩, fun l hl i hi hs ↦ ?_⟩
  · have := hown p ho
    have := stack_atX hp
    omega
  · obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
    have h := stack_atX hs
    rw [e, nat_add (by omega)] at h
    omega

end

/-! ## The entry -/

section
variable [Host] {G C : Label → Nat}

/-- **The caller's part.** -/
theorem inputX (hF : HostFacts G C) : ProveInput (bX G C) wInput argR := by
  have far : ∀ {p : BitVec 64}, 0x10000000 ≤ p.toNat → p.toNat < 0x30000000 → (dX G C).get? p = dm.get? p := fun h h' ↦
    (dX_far (.inr h)).trans (dP_far h (.inl h'))
  exact {
    input := ProverX64V3Clmul.Shim.InputAt.congr (d := dm) EntryLoaded.input_at fun p hp ↦ by
      unfold argR at hp
      exact far (by omega) (by omega)
    output := ProverX64V3Clmul.Shim.OutputAt.congr (d := dm) EntryLoaded.output_at (fun p hp ↦ by
        rw [dm_get] at hp
        show ((dX G C).get? p).isSome = true
        rw [dX_get]
        split at hp
        · rename_i h
          rw [ite_eq_left h]
          rfl
        · cases hp) fun i hi ↦ by
      have e := nat_add (A := 0x28000300) (i := i) (by omega)
      exact far (p := BitVec.ofNat 64 0x28000300 + BitVec.ofNat 64 i) (by omega) (by omega)
    align := show (0x40000008#64).toNat % 16 = 8 by decide
    df := rfl
    rt := by
      rw [stack_eq]
      exact rtX hF
    hole := fun p hp ↦ by
      have hp : 2 ^ 62 ≤ p.toNat := hp.1
      show ((dX G C).get? p).isNone = true
      rw [dX_get, ite_eq_right (by omega)]
      rfl
    areas := fun p hp ↦ by
      unfold argR at hp
      rw [stack_eq]
      refine ⟨fun h ↦ ?_, fun h ↦ no_buf (unit := 1) h, fun h ↦ ?_, not_own (by omega)⟩
      · have := out_atX h
        omega
      · have := stack_atX h
        omega
    out := fun p hp ↦ by
      have hp := out_atX hp
      rw [stack_eq]
      refine ⟨fun h ↦ no_buf (unit := 1) h, fun h ↦ ?_, not_own (by omega)⟩
      have := stack_atX h
      omega
    buf := fun _ hp ↦ absurd hp fun h ↦ no_buf (unit := 1) h
    outWrap := show (0x28000300#64).toNat + 32 ≤ 2 ^ 64 by decide
    got := fun p hp l hl i hi hx ↦ by
      have hp : 0x28000000 ≤ p.toNat := by
        rcases hp with hp | hp | hp
        · exact hp.1
        · exact Nat.le_trans (by decide) (out_atX hp).1
        · exact absurd hp fun h ↦ no_buf (unit := 1) h
      obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
      have hlt := p.isLt
      unfold InRange at hx
      rw [e, BitVec.toNat_sub, nat_add (by omega)] at hx
      omega
    live := fun _ h ↦ nomatch h }

/-- **`ExecLink`** there. -/
theorem exec_link (hX : InWindows) : ExecLink := by
  have key : ∀ l ∈ entryLabels, (addrOf l).toNat = 0x1000000 + 0x4000 * entryLabels.idxOf l := fun l hl ↦ by
    have := List.idxOf_lt_length_of_mem hl
    have hn := few_labels
    rw [hX l hl]
    unfold idxAddr
    exact nat_ofNat (by omega)
  have h1 := key hrkPathError (List.mem_append_left _ (by decide +kernel))
  have h2 := key ProverX64V3Clmul.Hints.tableLabel (List.mem_append_left _ (by decide +kernel))
  refine ⟨fun h ↦ ?_, by rw [h2]; omega, by rw [h2]; omega⟩
  rw [h] at h1
  have h1 : 0 = 0x1000000 + 0x4000 * entryLabels.idxOf hrkPathError := h1
  omega

end

/-! ## A host -/

open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost
open ProverAsm.Witness.PlaceCells (startOf)
open ProverAsm.Witness.LibHost (pairwise_total)

/-- A label and its bytes, for each entry. -/
def cellProg : List (Label × Nat) → Program
  | [] => []
  | c :: cs => .label c.1 :: .nops c.2 :: cellProg cs

/-- The labels with their addresses, the first at `a`. -/
def cellStarts : Nat → List (Label × Nat) → List (Label × Nat)
  | _, [] => []
  | a, c :: cs => (c.1, a) :: cellStarts (a + c.2) cs

/-- A pad in front. The size is a variable, so no step evaluates it. -/
theorem bytes_pad (n : Nat) (p : Program) : bytes (.nops n :: p) = n + bytes p := rfl

theorem cell_labels : ∀ cs : List (Label × Nat), progLabels (cellProg cs) = cs.map (·.1)
  | [] => rfl
  | c :: cs => congrArg (c.1 :: ·) (cell_labels cs)

theorem cell_split : ∀ {a : Nat} {cs : List (Label × Nat)} {l : Label} {k : Nat}, (l, k) ∈ cellStarts a cs →
    ∃ Q R, cellProg cs = Q ++ .label l :: R ∧ k = a + bytes Q
  | _, [], _, _, h => absurd h List.not_mem_nil
  | a, c :: cs, l, k, h => by
    rcases List.mem_cons.1 h with e | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨[], .nops c.2 :: cellProg cs, rfl, rfl⟩
    · obtain ⟨Q, R, h1, h2⟩ := cell_split h
      refine ⟨.label c.1 :: .nops c.2 :: Q, R, by simp only [cellProg, h1, List.cons_append], ?_⟩
      have e : bytes (.label c.1 :: .nops c.2 :: Q) = 0 + (c.2 + bytes Q) := rfl
      omega

/-- **The labels with small addresses**: the thread-locals' offsets below `160`, then the GOT slots. -/
def cells : List (Label × Nat) :=
  proveImageAll.locals.map (fun c ↦ (c.1, max 8 c.2)) ++ (".LWitnessPad", 64) :: slotLabels.eraseDups.map fun l ↦ (gotLabel l, 8)

/-- Their addresses. -/
def cellsAt : List (Label × Nat) := cellStarts 0 cells

/-- The program: the cells, a pad and the windows. It has labels and no instruction. -/
def prog : Program := cellProg cells ++ (.nops (PlaceHost.dataAt - bytes (cellProg cells)) :: windows [] entryLabels)

theorem cells_size : bytes (cellProg cells) ≤ PlaceHost.dataAt := by heavy_decide

theorem prog_bytes : bytes prog = PlaceHost.dataAt + 0x4000 * entryLabels.length := by
  have h1 := cells_size
  unfold prog
  rw [bytes_append, bytes_pad, bytes_windows]
  omega

theorem prog_lt : bytes prog < 2 ^ 64 := by
  have h0 : PlaceHost.dataAt = 0x1000000 := rfl
  have hn := few_labels
  rw [prog_bytes]
  omega

/-- The host. -/
@[instance_reducible]
def hostX : Host := seqHost prog prog_lt

/-- **The kernel's check of the labels**: those of the cells are different, and none has a window. -/
theorem cells_check : Bits.scanOwn 4194301 (entryLabels.map labelKey) (cells.map fun c ↦ labelKey c.1) 0 = true := by decide +kernel

theorem prog_nodup : (progLabels prog).Nodup := by
  have h := Bits.scanOwn_sound cells_check
  have hw : progLabels (.nops (PlaceHost.dataAt - bytes (cellProg cells)) :: windows [] entryLabels) = progLabels (windows [] entryLabels) := rfl
  unfold prog
  rw [progLabels_append, hw, cell_labels]
  refine List.pairwise_append.2 ⟨nodup_of_labelKeys (by rw [List.map_map]; exact h.1), windows_nodup [] entryLabels, fun l hl l' hl' he ↦ ?_⟩
  subst he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
  exact (h.2.2 _ (List.mem_map.2 ⟨_, (windows_mem hl').1, rfl⟩)).1 (List.mem_map.2 ⟨c, hc, rfl⟩)

/-- A label is at the number of bytes before it. -/
theorem label_at {Q R : Program} {l : Label} (h : prog = Q ++ .label l :: R) : @addrOf (@instLabelsOfHost hostX) l = BitVec.ofNat 64 (bytes Q) := by
  have hk : prog[Q.length]? = some (.label l) := by
    rw [h]
    exact get_mid _ _ _
  have ht : prog.take Q.length = Q := by rw [h, List.take_left]
  exact congrArg (·.toBitVec) ((seq_label prog_nodup hk).trans (congrArg (fun p ↦ Int64.ofNat (bytes p)) ht))

theorem host_cell {l : Label} {k : Nat} (h : (l, k) ∈ cellsAt) : @addrOf (@instLabelsOfHost hostX) l = BitVec.ofNat 64 k := by
  obtain ⟨Q, R, h1, h2⟩ := cell_split h
  rw [h2, Nat.zero_add]
  refine label_at (R := R ++ (.nops (PlaceHost.dataAt - bytes (cellProg cells)) :: windows [] entryLabels)) ?_
  unfold prog
  rw [h1, List.append_assoc, List.cons_append]

theorem host_windows : @InWindows (@instLabelsOfHost hostX) := fun l hl ↦ by
  obtain ⟨Q, R, h1, h2⟩ := windows_split (seen := []) hl List.not_mem_nil
  have h := label_at (Q := cellProg cells ++ .nops (PlaceHost.dataAt - bytes (cellProg cells)) :: Q) (R := R) (l := l) (by
    unfold prog
    rw [h1, List.append_assoc, List.cons_append])
  refine h.trans (congrArg (BitVec.ofNat 64) ?_)
  have h1 := cells_size
  have h0 : PlaceHost.dataAt = 0x1000000 := rfl
  unfold idxAddr
  rw [bytes_append, bytes_pad, h2]
  omega

/-- The address of the GOT slot of `l`. -/
def slotOf (l : Label) : Nat := startOf cellsAt (gotLabel l)

theorem slots_in : ∀ l ∈ slotLabels, (gotLabel l, slotOf l) ∈ cellsAt ∧ 160 ≤ slotOf l ∧ slotOf l + 8 ≤ 4744 := by heavy_decide

theorem locals_in : (∀ c ∈ proveImageAll.locals, (c.1, startOf cellsAt c.1) ∈ cellsAt ∧ startOf cellsAt c.1 + c.2 ≤ 160) ∧
    ∀ a ∈ proveImageAll.locals, ∀ b ∈ proveImageAll.locals, a ≠ b →
      startOf cellsAt a.1 + a.2 ≤ startOf cellsAt b.1 ∨ startOf cellsAt b.1 + b.2 ≤ startOf cellsAt a.1 := by
  constructor <;> decide +kernel

theorem cells_order : cellsAt.Pairwise fun a b ↦ a.2 + 8 ≤ b.2 := by heavy_decide

/-- **The host has all addresses that the state needs.** -/
theorem host_facts : @HostFacts (@instLabelsOfHost hostX) slotOf (startOf cellsAt) := by
  let _ : Kraken.Labels := @instLabelsOfHost hostX
  have hn := few_labels
  have at_ : ∀ l ∈ entryLabels, (addrOf l).toNat = 0x1000000 + 0x4000 * entryLabels.idxOf l := fun l hl ↦ by
    have := List.idxOf_lt_length_of_mem hl
    rw [host_windows l hl]
    unfold idxAddr
    exact nat_ofNat (by omega)
  exact {
    data := fun l hl ↦ (host_windows l (List.mem_append_left _ hl)).trans (congrArg (BitVec.ofNat 64) (idxAddr_prove hl))
    few := by decide +kernel
    slot := fun l hl ↦ ⟨host_cell (slots_in l hl).1, (slots_in l hl).2⟩
    slots := fun a ha b hb ↦ (pairwise_total cells_order (slots_in a ha).1 (slots_in b hb).1).imp_left fun e ↦
      (String.append_left_inj "@GOTPCREL").mp (congrArg Prod.fst e)
    cell := fun c hc ↦ ⟨host_cell (locals_in.1 c hc).1, (locals_in.1 c hc).2⟩
    cells := locals_in.2
    near := fun j hj l hl ↦ by
      have hm : l ∈ entryLabels := List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, hj, hl⟩)))
      have := List.idxOf_lt_length_of_mem hm
      rw [at_ l hm]
      omega
    cxa := fun h ↦ by
      have h1 := at_ "__cxa_thread_atexit_impl" (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))))
      have h0 : (addrOf "__cxa_thread_atexit_impl").toNat = 0 := congrArg BitVec.toNat h
      omega }

/-- **The premises on the state of a first call hold together**, with `ExecLink` and the stack that `ProveLibraryDf` asks for. The theorem has no premise. -/
theorem firstCall_witness : ∃ (_ : Host) (b : ProverX64V3Clmul.Shim.Ctx) (x : ProverAsm.Statement.Input) (R : BitVec 64 → Prop) (tb : BitVec 64) (off : Nat),
    LoadedImage entryImage b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 ∧ ProcessStart b.σ₀ tb off b.m0.dmem ∧ ProveInput b x R ∧
      ExecLink ∧ b.rt.budget + 128448 ≤ b.S ∧ 2 * b.rt.budget + 9936 ≤ b.S := by
  let _ : Host := hostX
  refine ⟨hostX, bX slotOf (startOf cellsAt), wInput, argR, tbP, startOf cellsAt scratchDtpoffLabel, ?_, startX host_facts, inputX host_facts,
    exec_link host_windows, stack_room⟩
  rw [stack_eq]
  exact loadedX host_facts host_windows

end

#guard_axioms loadedX
#guard_axioms inputX
#guard_axioms host_facts
#guard_axioms firstCall_witness

end ProverAsm.Witness.FirstCall
