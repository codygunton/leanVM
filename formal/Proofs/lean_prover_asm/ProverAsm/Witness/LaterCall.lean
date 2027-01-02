module

public import ProverX64V3Clmul.Execute.ExecOnce.LaterCall
public import ProverAsm.Witness.FirstCall
public import ProverAsm.Witness.WarmProve
import ProverX64V3Clmul.Shim.Main
import ProverAsm.Heavy
-- the body of `InMem`
import all ProverAsm.Contract.Prove.FirstCall
public meta import ProverAsm.Witness.EntryProve
public meta import ProverAsm.Witness.FirstCall
public meta import ProverAsm.Witness.SeqHost
public meta import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom
public meta import ProverX64V3Clmul.Execute.ExecOnce.ProveFirst

/-!
# A state at a later call of Prove

`laterCall_witness`: a host and a state on it with all premises of `prove_published` on the state of a call after an earlier one: `LegalCall`, from `KeptState` and the caller's part
(`LegalCall.later`), `ExecOnlyAt`, the memory of the earlier call off the executor's objects, `ExecLink`, Prove's code placed, and the bound of `prove_published_of_execute` on the
stack. The theorem has no premise. So these premises do not exclude each other. **It shows consistency only. It says nothing of a real process**, and not that a run of Prove
leads to this state.

- The state is that of `WarmProve`, which a first call can leave: a pool of two threads that is set up, `TOPOLOGY` detected. The executor's objects are in the image as in
  `Witness/FirstCall.lean`, and the stack has its `0x20000` bytes.
- `TABLES` is built, its two buffers live, and they are in the kept memory with the pool's. `TABLE` is not built.
- The caller's input is in a live block of its own. This block and `TABLES`' buffers are the next three of the small host's allocator, after those of the pool's setup.
- The host has Prove's code and labels, and no other code. The thread-locals' offsets and the GOT slots are at small addresses, then there is a window of `0x4000` bytes for each
  label of the image and for each target of another function's jump table. No contract of the library is stated.
- The runtime is `wrt 64` of the small host, and worker `1` exists (`tls_oneL`).

`premisesL` is for each host with these addresses (`HostFacts`, `ThreadFacts`, `InWindows`: windows for the labels of the image only) that has Prove's code.
-/

namespace ProverAsm.Witness.LaterCall

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Witness.ImageWindows
open ProverAsm.Witness.EntryProve (HostFacts tbP slotLabels cell_at region_at)
open ProverAsm.Witness.EntryLoaded (argR wInput nat_ofNat nat_add no_buf)
open ProverAsm.Witness.WarmProve (ThreadFacts warmLocals dW dW_get dW_some memW scW cellW)
open ProverAsm.Witness.FirstCall (stackX dX entryLabels)
open ProverAsm.Runtime.LibcWitness.Two (End σ2 tbE pE wE own2 live2)
open ProverAsm.Statement.Commit.X64 (InRegions PoolReady)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)

@[expose] public section

/-! ## The labels -/

/-- The labels of the image that a call of Prove reads. -/
def windowLabels : List Label := proveLabels ++ labels execOnly

theorem window_labels {l : Label} (h : l ∈ labels entryImage) : l ∈ windowLabels := by
  have h : l ∈ labels proveImageAll ∨ l ∈ labels execOnly := by
    simp only [labels, fixedLabels, readOnlyLabels, entryImage, Image.add, List.map_append, List.mem_append] at h ⊢
    tauto
  exact h.elim (List.mem_append_left _) (List.mem_append_right _)

/-- The labels of `Witness/FirstCall.lean` start with these. -/
theorem entry_split : entryLabels = windowLabels ++ (proveImageAll.jumps.flatMap (·.2) ++ ["__cxa_thread_atexit_impl"]) := (List.append_assoc _ _ _).symm

theorem idx_split {L T : List Label} {l : Label} (h : l ∈ L) : idxAddr L l = idxAddr (L ++ T) l := by
  unfold idxAddr
  rw [List.idxOf_append_of_mem h]

/-- A label of the image has the same window as there. -/
theorem idx_entry {l : Label} (h : l ∈ windowLabels) : idxAddr windowLabels l = idxAddr entryLabels l := by
  rw [entry_split]
  exact idx_split h

/-- `Fits` for other addresses that are the same at the image's labels. -/
theorem fits_of_eq {I : Image} {A A' W : Label → Nat} (h : Fits I A W) (e : ∀ l ∈ labels I, A' l = A l) : Fits I A' W :=
  { h with align := fun a ha ↦ by rw [e _ (align_labels ha)]; exact h.align a ha }

theorem holds_split [Kraken.Labels] {L T : List Label} {P : List Piece} {d : DataMem} (h : Holds (L ++ T) P d) : Holds L P d := fun a h1 h2 ↦ by
  have hl : (a - 0x1000000) / 0x4000 < L.length := by omega
  refine (h a h1 (by rw [List.length_append]; omega)).trans (congrArg some ?_)
  unfold imgByte
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hl]

theorem few_windows : windowLabels.length ≤ entryLabels.length ∧ entryLabels.length ≤ 0x3C00 := by
  refine ⟨?_, FirstCall.few_labels⟩
  unfold windowLabels entryLabels
  simp only [List.length_append]
  omega

section
variable [Kraken.Labels] {G C : Label → Nat}

/-- **The host has a window for each label of the image.** -/
def InWindows : Prop := ∀ l ∈ windowLabels, addrOf l = BitVec.ofNat 64 (idxAddr windowLabels l)

/-! ## The image in the memory of the first call -/

omit [Kraken.Labels] in
theorem fitsL : Fits entryImage (idxAddr windowLabels) (fun _ ↦ 0x4000) := fits_of_eq FirstCall.entry_fits fun _ hl ↦ idx_entry (window_labels hl)

theorem windowsL (hF : HostFacts G C) (hX : InWindows) :
    Windows (labels entryImage) (entryImage.got ++ entryImage.weak) (idxAddr windowLabels) (fun _ ↦ 0x4000) G 160 4744 := by
  have gs : ∀ {l}, l ∈ entryImage.got ++ entryImage.weak → l ∈ proveImageAll.got ++ proveImageAll.weak := fun h ↦
    (List.mem_append.1 h).elim (fun h ↦ List.mem_append_left _ ((List.append_nil proveImageAll.got) ▸ h))
      fun h ↦ List.mem_append_right _ ((List.append_nil proveImageAll.weak) ▸ h)
  have hn := few_windows
  have W : Windows windowLabels (entryImage.got ++ entryImage.weak) (idxAddr windowLabels) (fun _ ↦ 0x4000) G 160 4744 :=
    idxWindows (by omega) (by decide) hX
      (fun l hl ↦ hF.slot l ((List.mem_append.1 hl).elim (fun h ↦ List.mem_append_left _ (gs h)) (List.mem_append_right _)))
      fun a ha b hb ↦ (hF.slots a (List.mem_append_left _ (gs ha)) b (List.mem_append_right _ hb)).resolve_left fun he ↦ EntryProve.syms_got b hb (he ▸ gs ha)
  exact ⟨fun l hl ↦ W.addr l (window_labels hl), fun l hl ↦ W.top l (window_labels hl), fun l hl ↦ W.got l (window_labels hl),
    fun a ha b hb ↦ W.apart a (window_labels ha) b (window_labels hb), W.slot, W.slots, W.slotTop⟩

theorem linkL (hF : HostFacts G C) (hX : InWindows) : LinkOk entryImage := linkOk (windowsL hF hX) fitsL

theorem holdsL : Holds windowLabels (ImageWindows.pieces entryImage) (dX G C) := by
  have h := FirstCall.holdsX (G := G) (C := C)
  rw [entry_split] at h
  exact holds_split h

theorem fileX (hF : HostFacts G C) (hX : InWindows) : FileAt entryImage (dX G C) := by
  have hn := few_windows
  refine fileAt holdsL FirstCall.entry_consistent fitsL (fun _ ↦ window_labels) (by omega) hX fun j hj ↦ hF.near j ?_
  exact (List.append_nil proveImageAll.jumps) ▸ hj

/-- A region of the image is below the heap. -/
theorem regionL (hF : HostFacts G C) (hX : InWindows) {r : BitVec 64 × Nat} (hr : r ∈ entryImage.fixed ++ entryImage.writable) :
    ∃ A, r.1 = BitVec.ofNat 64 A ∧ A + r.2 ≤ 0x10000000 := by
  have hn := few_windows
  have key : ∀ l ∈ labels entryImage, Inside (idxAddr windowLabels) (fun _ ↦ 0x4000) l r → ∃ A, r.1 = BitVec.ofNat 64 A ∧ A + r.2 ≤ 0x10000000 := fun l hl h ↦ by
    obtain ⟨B, e, -, h2⟩ := h
    have hx : windowLabels.idxOf l < windowLabels.length := List.idxOf_lt_length_of_mem (window_labels hl)
    have h2 : B + r.2 ≤ idxAddr windowLabels l + 0x4000 := h2
    unfold idxAddr at h2
    exact ⟨B, e, by omega⟩
  have W := windowsL hF hX
  rcases List.mem_append.1 hr with hr | hr
  · rcases fixed_inside W fitsL hr with ⟨l, hl, h⟩ | ⟨l, hl, rfl⟩
    · exact key l (fixed_labels hl) h
    · obtain ⟨e, -, h2⟩ := W.slot l (List.mem_append_left _ hl)
      exact ⟨G l, e, Nat.le_trans h2 (by decide)⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    exact key s.1 (static_labels hs) (static_inside W fitsL hs)

theorem region_lt (hF : HostFacts G C) (hX : InWindows) {r : BitVec 64 × Nat} (hr : r ∈ entryImage.fixed ++ entryImage.writable) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    q.toNat < 0x10000000 := by
  obtain ⟨A, e, h⟩ := regionL hF hX hr
  rw [e] at hq
  have := rgN hq (by omega)
  omega

/-! ## The memory -/

/-- The bytes of the `k`th buffer of `TABLES`. -/
@[irreducible] def tabBytes (k : Nat) : List UInt8 :=
  ((List.range (2 ^ 16)).map fun i ↦ LeanVM.Parameters.g ^ (2 ^ (16 * k) * i)).flatMap LeanVM.Parameters.K.toBytes

omit [Kraken.Labels] in
theorem tabBytes_length (k : Nat) : (tabBytes k).length = 0x80000 := by
  unfold tabBytes
  rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, List.length_map, List.length_range]
  decide

/-- The words of a built `TABLES`: each buffer's capacity, address and length, and the `Once` word `0`. -/
def hdrBytes : List UInt8 := ([0x10000, 0x100004D0, 0x10000, 0x10000, 0x100804E0, 0x10000, 0] : List UInt64).flatMap LeanVM.Protocol.KeccakHash.wordBytes

/-- `TABLES`' two buffers. -/
abbrev bufs : List (BitVec 64 × Nat) := [(0x100004D0#64, 0x80000), (0x100804E0#64, 0x80000)]

/-- The block of the caller's input. -/
abbrev inputBlock : BitVec 64 × Nat := (0x101004F0#64, 0x260)

/-- The input's areas. -/
def inputR (p : BitVec 64) : Prop := 0x101004F0 ≤ p.toNat ∧ p.toNat < 0x10100750

/-- The input's bytes: those of `EntryLoaded`, with the address of the instruction record here. -/
def inputByte (k : Nat) : UInt8 := if k < 8 then UInt8.ofNat (0x101006F0 / 256 ^ k) else EntryLoaded.argByte k

/-- **The heap's bytes at the bump value `bp`**, from the end of the pool's setup on: the bump word, and three blocks with the size of each before it. -/
def heapByte (bp p : Nat) : UInt8 :=
  if p < 0x10000008 then UInt8.ofNat (bp / 256 ^ (p - 0x10000000))
  else if p < 0x100004D0 then UInt8.ofNat (0x80000 / 256 ^ (p - 0x100004C8))
  else if p < 0x100804D0 then (tabBytes 0).getD (p - 0x100004D0) 0
  else if p < 0x100804D8 then 0
  else if p < 0x100804E0 then UInt8.ofNat (0x80000 / 256 ^ (p - 0x100804D8))
  else if p < 0x101004E0 then (tabBytes 1).getD (p - 0x100804E0) 0
  else if p < 0x101004E8 then 0
  else if p < 0x101004F0 then UInt8.ofNat (0x260 / 256 ^ (p - 0x101004E8))
  else inputByte (p - 0x101004F0)

variable [End]

open Classical in
/-- **The memory's byte at `p`**, the bump value `bp`: the heap's new blocks and `TABLES`' words; the statics, the rest of the heap, the threads' blocks and the output's struct as in
`WarmProve`; what the program only reads as in `Witness/FirstCall.lean`. -/
noncomputable def bytL (bp : Nat) (G C : Label → Nat) (p : BitVec 64) : UInt8 :=
  if (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008) ∨ (0x100004C8 ≤ p.toNat ∧ p.toNat < 0x10100750) then heapByte bp p.toNat
  else if InRange (addrOf gPowTablesLabel) 56 p then hdrBytes.getD (p - addrOf gPowTablesLabel).toNat 0
  else if 0x10000000 ≤ p.toNat ∨ ∃ s ∈ proveImageAll.statics, InRange (addrOf s.1) s.2 p then ((dW G C).get? p).getD 0
  else ((dX G C).get? p).getD 0

variable {bp : Nat}

/-- The data memory at the bump value `bp`: every byte below `0x40001000`. -/
noncomputable def dB (bp : Nat) (G C : Label → Nat) : DataMem := writeBytes ∅ 0#64 (fun i ↦ bytL bp G C (BitVec.ofNat 64 i)) 0x40001000

theorem dL_get (p : BitVec 64) : (dB bp G C).get? p = if p.toNat < 0x40001000 then some (bytL bp G C p) else none := by
  rw [dB, get?_writeBytes _ _ _ _ _ (by decide), BitVec.sub_zero, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem dL_some {p : BitVec 64} (h : p.toNat < 0x40001000) : ((dB bp G C).get? p).isSome := by
  rw [dL_get, ite_eq_left h]
  rfl

theorem dL_mapped {A n : Nat} (h : A + n ≤ 0x40001000) : Mapped (dB bp G C) (BitVec.ofNat 64 A) n := fun i hi ↦
  dL_some (by rw [nat_add (by omega)]; omega)

omit [Kraken.Labels] [End] in
private theorem some_getD {d : DataMem} {p : BitVec 64} (h : (d.get? p).isSome) : some ((d.get? p).getD 0) = d.get? p := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  rw [hx]
  rfl

omit [Kraken.Labels] [End] in
theorem gPow_static : ((gPowTablesLabel, 56) : Label × Nat) ∈ proveImageAll.statics := by heavy_decide

omit [End] in
/-- `TABLES` is below the heap. -/
theorem gPow_low (hF : HostFacts G C) {p : BitVec 64} (h : InRange (addrOf gPowTablesLabel) 56 p) : p.toNat < 0x5000000 := by
  have h1 := WarmProve.static_rg hF gPow_static h
  have h2 := WarmProve.static_at hF gPow_static
  dsimp only at h1 h2
  omega

/-- From the heap on, but for the bump word and the new blocks, the memory is `WarmProve`'s. -/
theorem dL_high (hF : HostFacts G C) {p : BitVec 64} (h : 0x10000008 ≤ p.toNat) (h0 : p.toNat < 0x100004C8 ∨ 0x10100750 ≤ p.toNat) :
    (dB bp G C).get? p = (dW G C).get? p := by
  rw [dL_get]
  by_cases hp : p.toNat < 0x40001000
  · rw [ite_eq_left hp, ← some_getD (dW_some (G := G) (C := C) hp)]
    refine congrArg some ?_
    unfold bytL
    rw [ite_eq_right (by omega), ite_eq_right fun hx ↦ (by have := gPow_low hF hx; omega : False), ite_eq_left (.inl (by omega))]
  · rw [ite_eq_right hp, dW_get, ite_eq_right hp]

/-- A static but `TABLES` is as in `WarmProve`. -/
theorem dL_static (hF : HostFacts G C) {s : Label × Nat} (hs : s ∈ proveImageAll.statics) (hne : s ≠ (gPowTablesLabel, 56)) {q : BitVec 64} (hq : InRange (addrOf s.1) s.2 q) :
    (dB bp G C).get? q = (dW G C).get? q := by
  have h1 := WarmProve.static_rg hF hs hq
  have h2 := WarmProve.static_at hF hs
  have hp : q.toNat < 0x40001000 := by omega
  rw [dL_get, ite_eq_left hp, ← some_getD (dW_some (G := G) (C := C) hp)]
  refine congrArg some ?_
  unfold bytL
  rw [ite_eq_right (by omega), ite_eq_right fun hx ↦ hne (WarmProve.static_one hF hs gPow_static hq hx), ite_eq_left (.inr ⟨s, hs, hq⟩)]

theorem stL (hF : HostFacts G C) {l : Label} {k o n v : Nat} (hs : (l, k) ∈ proveImageAll.statics) (hne : (l, k) ≠ (gPowTablesLabel, 56)) (hn : o + n ≤ k)
    (h : ProverAsm.Runtime.WordAt (dW G C) (addrOf l + BitVec.ofNat 64 o) n v) : ProverAsm.Runtime.WordAt (dB bp G C) (addrOf l + BitVec.ofNat 64 o) n v :=
  h.of_agree fun i hi ↦ by
    refine dL_static hF hs hne ?_
    show InRange (addrOf l) k _
    rw [ProverAsm.Runtime.add_ofNat_add]
    have h2 := (WarmProve.static_at hF hs).2.2.2
    exact ProverAsm.Runtime.inRange_add (by dsimp only at h2; omega)

theorem stL0 (hF : HostFacts G C) {l : Label} {k n v : Nat} (hs : (l, k) ∈ proveImageAll.statics) (hne : (l, k) ≠ (gPowTablesLabel, 56)) (hn : n ≤ k)
    (h : ProverAsm.Runtime.WordAt (dW G C) (addrOf l) n v) : ProverAsm.Runtime.WordAt (dB bp G C) (addrOf l) n v :=
  h.of_agree fun i hi ↦ dL_static hF hs hne (show InRange (addrOf l) k _ from ProverAsm.Runtime.inRange_add (by omega))

/-- What the program only reads is as in `Witness/FirstCall.lean`. -/
theorem dL_fixed (hF : HostFacts G C) (hX : InWindows) {r : BitVec 64 × Nat} (hr : r ∈ entryImage.fixed) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    (dB bp G C).get? q = (dX G C).get? q := by
  have hlt := region_lt hF hX (List.mem_append_left _ hr) hq
  have hoff : ∀ s ∈ proveImageAll.statics, ¬ InRange (addrOf s.1) s.2 q := fun s hs hx ↦
    (linkL hF hX).off r hr (addrOf s.1, s.2) (List.mem_map.2 ⟨s, List.mem_append_left _ hs, rfl⟩) q hq hx
  have hx : ((dX G C).get? q).isSome := by
    rw [FirstCall.dX_get, ite_eq_left (by omega)]
    rfl
  rw [dL_get, ite_eq_left (by omega), ← some_getD hx]
  refine congrArg some ?_
  unfold bytL
  rw [ite_eq_right (by omega), ite_eq_right (hoff _ gPow_static), ite_eq_right]
  rintro (h | ⟨s, hs, h⟩)
  · omega
  · exact hoff s hs h

/-! ## `TABLES` -/

theorem hdr_byte (hF : HostFacts G C) {o : Nat} (ho : o < 56) : (dB bp G C).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 o) = some (hdrBytes.getD o 0) := by
  have hq : InRange (addrOf gPowTablesLabel) 56 (addrOf gPowTablesLabel + BitVec.ofNat 64 o) := ProverAsm.Runtime.inRange_add ho
  have h1 := gPow_low hF hq
  rw [dL_get, ite_eq_left (by omega)]
  refine congrArg some ?_
  unfold bytL
  rw [ite_eq_right (by omega), ite_eq_left hq]
  refine congrArg (hdrBytes.getD · 0) ?_
  rw [BitVec.add_comm, BitVec.add_sub_cancel, nat_ofNat (by omega)]

omit [Kraken.Labels] [End] in
private theorem hdr_words : ∀ j < 7, ∀ i < 8, hdrBytes.getD (8 * j + i) 0 =
    (LeanVM.Protocol.KeccakHash.wordBytes (([0x10000, 0x100004D0, 0x10000, 0x10000, 0x100804E0, 0x10000, 0] : List Nat).getD j 0).toUInt64).getD i 0 := by heavy_decide

/-- The word `j` of `TABLES`. -/
theorem hdr_usize (hF : HostFacts G C) {j v : Nat} (hj : j < 7) (hv : ([0x10000, 0x100004D0, 0x10000, 0x10000, 0x100804E0, 0x10000, 0] : List Nat).getD j 0 = v) (hv' : v < 2 ^ 64) :
    ProverAsm.Statement.Commit.UsizeAt (dB bp G C) (addrOf gPowTablesLabel + BitVec.ofNat 64 (8 * j)) v := by
  refine ⟨hv', fun i hi ↦ ?_⟩
  have hi8 : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
  rw [ProverAsm.Runtime.add_ofNat_add, hdr_byte hF (by omega), hdr_words j hj i hi8, hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem buf_at {k : Nat} (hk : k < 2) : BytesAt (dB bp G C) (BitVec.ofNat 64 (0x100004D0 + 0x80010 * k)) (tabBytes k) := fun i hi ↦ by
  have hi8 := hi
  rw [tabBytes_length] at hi8
  have e := nat_add (A := 0x100004D0 + 0x80010 * k) (i := i) (by omega)
  rw [dL_get, ite_eq_left (by omega)]
  refine congrArg some ?_
  have hd : (tabBytes k).getD i 0 = (tabBytes k)[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [← hd]
  unfold bytL heapByte
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    exact congrArg ((tabBytes 0).getD · 0) (by omega)
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    exact congrArg ((tabBytes 1).getD · 0) (by omega)

/-- **The runtime's state**: after the pool's setup it has handed out `TABLES`' buffers and the caller's block. -/
def σL : RtState := grant (grant (grant σ2 (BitVec.ofNat 64 (0x100004C0 + 16)) 0x80000) (BitVec.ofNat 64 (0x100804D0 + 16)) 0x80000) (BitVec.ofNat 64 (0x101004E0 + 16)) 0x260

omit [Kraken.Labels] [End] in
/-- Its own bytes are some of those after the setup. -/
theorem own_sub {q : BitVec 64} (h : σL.own q) : σ2.own q := h.1.1.1

omit [Kraken.Labels] [End] in
/-- **Worker `1` exists.** -/
theorem tls_oneL : σL.tls 1 ≠ 0 := by decide

omit [Kraken.Labels] [End] in
theorem live_eqL : σL.live = [inputBlock, (0x100804E0#64, 0x80000), (0x100004D0#64, 0x80000)] ++ σ2.live := by
  have h1 : BitVec.ofNat 64 (0x100004C0 + 16) = 0x100004D0#64 := by decide
  have h2 : BitVec.ofNat 64 (0x100804D0 + 16) = 0x100804E0#64 := by decide
  have h3 : BitVec.ofNat 64 (0x101004E0 + 16) = 0x101004F0#64 := by decide
  unfold σL grant
  rw [h1, h2, h3]
  rfl

omit [Kraken.Labels] [End] in
theorem live_oldL {b : BitVec 64 × Nat} (h : b ∈ σ2.live) : b ∈ σL.live := by
  rw [live_eqL]
  exact List.mem_append_right _ h

omit [Kraken.Labels] [End] in
theorem live_newL {b : BitVec 64 × Nat} (h : b ∈ inputBlock :: bufs) : b ∈ σL.live := by
  rw [live_eqL]
  refine List.mem_append_left _ ?_
  simp only [bufs, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  tauto

omit [Kraken.Labels] [End] in
theorem live_atL {b : BitVec 64 × Nat} (hb : b ∈ σL.live) {q : BitVec 64} (h : InRange b.1 b.2 q) :
    ((0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000380) ∧ b ∈ σ2.live) ∨ ((0x100004D0 ≤ q.toNat ∧ q.toNat < 0x101004E0) ∧ b ∈ bufs) ∨
      ((0x101004F0 ≤ q.toNat ∧ q.toNat < 0x10100750) ∧ b = inputBlock) := by
  rw [live_eqL] at hb
  rcases List.mem_append.1 hb with hb | hb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · have := rgN (A := 0x101004F0) (n := 0x260) h (by decide)
      exact .inr (.inr ⟨by omega, rfl⟩)
    · have := rgN (A := 0x100804E0) (n := 0x80000) h (by decide)
      exact .inr (.inl ⟨by omega, by simp [bufs]⟩)
    · have := rgN (A := 0x100004D0) (n := 0x80000) h (by decide)
      exact .inr (.inl ⟨by omega, by simp [bufs]⟩)
  · have := live2 hb h
    exact .inl ⟨by omega, hb⟩

theorem gPow_once (hF : HostFacts G C) : ProverAsm.Runtime.WordAt (dB bp G C) (addrOf gPowTablesLabel + 48#64) 4 0 :=
  EntryProve.zero_word fun i hi ↦ by
    have hd : ∀ i < 4, hdrBytes.getD (48 + i) 0 = 0 := by decide +kernel
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add, hdr_byte hF (by omega), hd i hi]

theorem hdr_buf (hF : HostFacts G C) {k : Nat} (hk : k < 2) :
    ProverAsm.Statement.Commit.UsizeAt (dB bp G C) (ProverAsm.Statement.Commit.off (addrOf gPowTablesLabel) (24 * k)) 0x10000 ∧
    ProverAsm.Statement.Commit.UsizeAt (dB bp G C) (ProverAsm.Statement.Commit.off (addrOf gPowTablesLabel) (24 * k + 8)) (0x100004D0 + 0x80010 * k) ∧
    ProverAsm.Statement.Commit.UsizeAt (dB bp G C) (ProverAsm.Statement.Commit.off (addrOf gPowTablesLabel) (24 * k + 16)) 0x10000 := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact ⟨hdr_usize hF (j := 0) (by decide) rfl (by decide), hdr_usize hF (j := 1) (by decide) rfl (by decide), hdr_usize hF (j := 2) (by decide) rfl (by decide)⟩
  · exact ⟨hdr_usize hF (j := 3) (by decide) rfl (by decide), hdr_usize hF (j := 4) (by decide) rfl (by decide), hdr_usize hF (j := 5) (by decide) rfl (by decide)⟩

/-- `TABLES`' buffers, as the state's words name them. -/
theorem blocksL (hF : HostFacts G C) : gPowBlocks (dB bp G C) = bufs := by
  rw [gPowBlocks_built (gPow_once hF).2]
  have e : ∀ k < 2, ((BitVec.ofNat 64 (wordOf (dB bp G C) (ProverAsm.Statement.Commit.off (addrOf gPowTablesLabel) (24 * k + 8)) 8),
      8 * wordOf (dB bp G C) (ProverAsm.Statement.Commit.off (addrOf gPowTablesLabel) (24 * k)) 8) : BitVec 64 × Nat) = (BitVec.ofNat 64 (0x100004D0 + 0x80010 * k), 0x80000) := fun k hk ↦ by
    obtain ⟨h1, h2, -⟩ := hdr_buf (bp := bp) (G := G) (C := C) hF hk
    rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt h1).2, (ProverAsm.Bus.X64.wordAt_of_usizeAt h2).2]
  exact (List.map_congr_left fun k hk ↦ e k (List.mem_range.1 hk)).trans rfl

theorem tablesL (hF : HostFacts G C) : GPowTablesAt σL (dB bp G C) := by
  have hL := EntryProve.loaded hF
  obtain ⟨-, hnw, hown⟩ := static_at hL gPow_static
  refine ⟨fun i hi ho ↦ ?_, fun i hi ↦ dL_some ?_, hnw, align_at hL proveImageAll_statics.align, .inr ⟨gPow_once hF, fun k hk ↦ ?_⟩⟩
  · have h1 := (own2 (q := addrOf gPowTablesLabel + BitVec.ofNat 64 i) (own_sub ho)).1
    have h2 := gPow_low hF (ProverAsm.Runtime.inRange_add hi)
    omega
  · have h2 := gPow_low hF (ProverAsm.Runtime.inRange_add hi)
    omega
  obtain ⟨h1, h2, h3⟩ := hdr_buf (bp := bp) (G := G) (C := C) hF hk
  have e : (BitVec.ofNat 64 (0x100004D0 + 0x80010 * k)).toNat = 0x100004D0 + 0x80010 * k := nat_ofNat (by omega)
  refine ⟨BitVec.ofNat 64 (0x100004D0 + 0x80010 * k), 0x10000, h1, by rw [e]; exact h2, h3, Nat.le_refl _, ?_, ?_, ?_⟩
  · refine live_newL (List.mem_cons_of_mem _ ?_)
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  · unfold NoWrap
    rw [e, List.length_map, List.length_range]
    omega
  · have h := buf_at (bp := bp) (G := G) (C := C) hk
    unfold tabBytes at h
    exact h

/-! ## The runtime -/

/-- A word of the heap, from its bytes. -/
private theorem heap_wordL {A n w : Nat} (hw : w < 256 ^ n) (hA : A + n ≤ 0x10100750) (hr : (0x10000000 ≤ A ∧ A + n ≤ 0x10000008) ∨ 0x100004C8 ≤ A)
    (h : ∀ i < n, heapByte bp (A + i) = UInt8.ofNat (w / 256 ^ i)) : ProverAsm.Runtime.WordAt (dB bp G C) (BitVec.ofNat 64 A) n w :=
  wordAt_of_digits hw fun i hi ↦ by
    have e := nat_add (A := A) (i := i) (by omega)
    rw [dL_get, ite_eq_left (by omega)]
    refine congrArg some ?_
    unfold bytL
    rw [ite_eq_left (by omega), e, h i hi]

theorem bump_at (hv : bp < 2 ^ 64) : ProverAsm.Runtime.WordAt (dB bp G C) bumpW 8 bp :=
  heap_wordL (A := 0x10000000) hv (by decide) (by decide) fun i hi ↦ by
    unfold heapByte
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- The size of each new block is before it. -/
theorem size_at {h n : Nat} (hn : (h = 0x100004C0 ∧ n = 0x80000) ∨ (h = 0x100804D0 ∧ n = 0x80000) ∨ (h = 0x101004E0 ∧ n = 0x260)) :
    ProverAsm.Runtime.WordAt (dB bp G C) (BitVec.ofNat 64 (h + 8)) 8 n := by
  refine heap_wordL (by omega) (by omega) (by omega) fun i hi ↦ ?_
  unfold heapByte
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    exact congrArg (fun k ↦ UInt8.ofNat (0x80000 / 256 ^ k)) (by omega)
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    exact congrArg (fun k ↦ UInt8.ofNat (0x80000 / 256 ^ k)) (by omega)
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
    exact congrArg (fun k ↦ UInt8.ofNat (0x260 / 256 ^ k)) (by omega)

/-- The bump value is in the bump word only. -/
theorem same_bump {w : Nat} {p : BitVec 64} (h : ¬ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008)) : (dB bp G C).get? p = (dB w G C).get? p := by
  have e : bytL bp G C p = bytL w G C p := by
    unfold bytL heapByte
    by_cases h1 : (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008) ∨ (0x100004C8 ≤ p.toNat ∧ p.toNat < 0x10100750)
    · have hl : ¬ p.toNat < 0x10000008 := by omega
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right hl, ite_eq_right hl]
    · rw [ite_eq_right h1, ite_eq_right h1]
  rw [dL_get, dL_get, e]

omit [Kraken.Labels] [End] in
/-- **The heap's state does not read the bytes from the bump value on.** -/
theorem heapInv_above {σ : RtState} {d d' : DataMem} {h : Nat} (hi : HeapInv σ d h) (hb : ProverAsm.Runtime.WordAt d' bumpW 8 h)
    (he : ∀ p : BitVec 64, 0x10000008 ≤ p.toNat → p.toNat < h → d'.get? p = d.get? p) (hm : ∀ p : BitVec 64, h ≤ p.toNat → p.toNat < heapEnd → (d'.get? p).isSome) :
    HeapInv σ d' h where
  bump := hb
  lo := hi.lo
  hi := hi.hi
  al := hi.al
  ownBump := hi.ownBump
  free p h1 h2 := ⟨(hi.free p h1 h2).1, hm p h1 h2⟩
  live b hb := by
    obtain ⟨h1, h2, h3, h4⟩ := hi.live b hb
    have h5 : heapStart = 0x10000010 := rfl
    refine ⟨h1, h2, h3.of_agree fun i hi' ↦ ?_, h4⟩
    have e : (b.1 - 8#64 + BitVec.ofNat 64 i).toNat = b.1.toNat - 8 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have := b.1.isLt
      omega
    exact he _ (by omega) (by omega)
  owns := by
    obtain ⟨hs, xs, w, hw, hv, t, ho⟩ := hi.owns
    have h5 : heapStart = 0x10000010 := rfl
    have hE : h < 2 ^ 64 := Nat.lt_of_le_of_lt hi.hi (by decide)
    have hlo := hi.lo
    have hh : ∀ p, InHdr (xs ++ hs) p → d'.get? p = d.get? p := fun p hp ↦ by
      have := hp.addr (all_bounds hw t) hE
      exact he p (by omega) (by omega)
    refine ⟨hs, xs, w, hw.frame fun p hp ↦ hh p (InHdr.append.2 (.inr hp)), hv.of_agree fun i hi' ↦ ?_, t.frame hE hh, ho⟩
    have e : (thrW + BitVec.ofNat 64 i).toNat = 0x10000008 + i := nat_add (A := 0x10000008) (by omega)
    exact he _ (by omega) (by omega)

theorem slotL (hF : HostFacts G C) {l : Label} (hl : l ∈ slotLabels) : ProverAsm.Runtime.WordAt (dB bp G C) (gotAddr l) 8 (addrOf l).toNat := by
  obtain ⟨e, h1, h2⟩ := hF.slot l hl
  refine (FirstCall.slotX hF hl).of_agree fun i hi ↦ ?_
  have h : (gotAddr l + BitVec.ofNat 64 i).toNat = G l + i := by rw [e, nat_add (by omega)]
  have none_static : ∀ s ∈ proveImageAll.statics, ¬ InRange (addrOf s.1) s.2 (gotAddr l + BitVec.ofNat 64 i) := fun s hs hx ↦ by
    have h1 := WarmProve.static_rg hF hs hx
    have h2 := WarmProve.static_at hF hs
    omega
  have hx : ((dX G C).get? (gotAddr l + BitVec.ofNat 64 i)).isSome := by
    rw [FirstCall.dX_get, ite_eq_left (by omega)]
    rfl
  rw [dL_get, ite_eq_left (by omega), ← some_getD hx]
  refine congrArg some ?_
  unfold bytL
  rw [ite_eq_right (by omega), ite_eq_right (none_static _ gPow_static), ite_eq_right]
  rintro (h | ⟨s, hs, h⟩)
  · omega
  · exact none_static s hs h

/-- The runtime's facts at the bump value `bp`. -/
def HeapOk (G C : Label → Nat) (σ : RtState) (bp : Nat) : Prop := HeapInv σ (dB bp G C) bp ∧ LiveApart σ (dB bp G C) ∧ GotSlots σ (dB bp G C)

/-- **The heap after the pool's setup**, with this memory. -/
theorem heap0 (hF : HostFacts G C) : HeapOk G C σ2 0x100004C0 := by
  obtain ⟨⟨h, hi⟩, ⟨l1, l2, l3⟩, g1, g2, g3⟩ := WarmProve.rt_at (G := G) (C := C) hF
  have hb : ProverAsm.Runtime.WordAt (dW G C) bumpW 8 0x100004C0 := by
    have h := End.st.bu
    rw [show bumpW + BitVec.ofNat 64 0 = BitVec.ofNat 64 0x10000000 by decide, show (BitVec.ofNat 64 LibcWitness.Two.hE + 1104#64).toNat = 0x100004C0 by decide] at h
    exact WarmProve.heap_word h (by decide)
  obtain rfl : h = 0x100004C0 := hi.bump.2.symm.trans hb.2
  refine ⟨heapInv_above hi (bump_at (by decide)) (fun p h1 h2 ↦ dL_high hF h1 (.inl (by omega))) fun p _ h2 ↦ dL_some (by
      have h3 : heapEnd = 0x20000000 := rfl
      omega), ⟨l1, l2, fun b hb ↦ ⟨fun i hi ↦ dL_some ?_, (l3 b hb).2⟩⟩, fun l hl ↦ ⟨slotL hF (List.mem_append_right _ hl), (g1 l hl).2⟩, g2, g3⟩
  have := WarmProve.live_heap hb (ProverAsm.Runtime.inRange_add hi)
  omega

/-- **The next block of the allocator.** -/
theorem heap_next {σ : RtState} {h n h' : Nat} (H : HeapOk G C σ h) (hn : (h = 0x100004C0 ∧ n = 0x80000) ∨ (h = 0x100804D0 ∧ n = 0x80000) ∨ (h = 0x101004E0 ∧ n = 0x260))
    (hb : bumpNext h n = h') (h64 : h' < 2 ^ 64) : HeapOk G C (grant σ (BitVec.ofNat 64 (h + 16)) n) h' := by
  subst hb
  have A := HeapInv.alloc (m := { regs := {}, dmem := dB h G C }) (d := dB (bumpNext h n) G C) H.1 H.2.1 H.2.2 (by omega) (by omega) (bump_at h64) (size_at hn)
    (fun p h1 _ ↦ same_bump h1) fun p hp ↦ dL_some (by
      have hp : ((dB h G C).get? p).isSome := hp
      rw [dL_get] at hp
      by_contra hc
      rw [ite_eq_right hc] at hp
      cases hp)
  exact ⟨A.2, A.1.apart, A.1.got⟩

/-- The entry's data memory. -/
noncomputable abbrev dL (G C : Label → Nat) : DataMem := dB 0x10100750 G C

/-- **The runtime at the entry.** -/
theorem heapL (hF : HostFacts G C) : HeapOk G C σL 0x10100750 :=
  heap_next (heap_next (heap_next (heap0 hF) (.inl ⟨rfl, rfl⟩) (h' := 0x100804D0) (by decide) (by decide)) (.inr (.inl ⟨rfl, rfl⟩)) (h' := 0x101004E0) (by decide) (by decide))
    (.inr (.inr ⟨rfl, rfl⟩)) (by decide) (by decide)

theorem apartL (hF : HostFacts G C) : LiveApart σL (dL G C) := (heapL hF).2.1

/-- The state of the entry. -/
noncomputable def mL (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x101004F0, rsi := 0x28000300 }
  dmem := dL G C

theorem stack_okL : StackOk (mL G C) stackX := by
  refine ⟨show 0x20000 ≤ (0x40000008#64).toNat by decide, show (0x40000008#64).toNat + 8 ≤ 2 ^ 64 by decide, fun i hi ↦ dL_some ?_⟩
  have hi : i < 0x20000 + 8 := hi
  show (0x40000008#64 - BitVec.ofNat 64 0x20000 + BitVec.ofNat 64 i).toNat < 0x40001000
  rw [show 0x40000008#64 - BitVec.ofNat 64 0x20000 = BitVec.ofNat 64 0x3FFE0008 by decide, nat_add (by omega)]
  omega

theorem stack_atL {q : BitVec 64} (h : scratchRet (mL G C) stackX q) : 0x3FFE0008 ≤ q.toNat ∧ q.toNat < 0x40000010 := by
  have h : InRange (0x40000008#64 - BitVec.ofNat 64 0x20000) (0x20000 + 8) q := h
  rw [show 0x40000008#64 - BitVec.ofNat 64 0x20000 = BitVec.ofNat 64 0x3FFE0008 by decide] at h
  exact rgN h (by decide)

theorem out_atL {q : BitVec 64} (h : InRange (reg (mL G C) .rsi) 32 q) : 0x28000300 ≤ q.toNat ∧ q.toNat < 0x28000320 :=
  rgN (A := 0x28000300) (n := 32) h (by decide)

theorem rtL (hF : HostFacts G C) : RtPre (wrt 64) stackX σL (mL G C) := by
  obtain ⟨-, -, -, -, -, hgo⟩ := FirstCall.rtX hF
  refine ⟨stack_okL, ⟨_, (heapL hF).1⟩, apartL hF, fun p hp ho ↦ ?_, (heapL hF).2.2, hgo⟩
  have := (own2 (own_sub ho)).1
  have := stack_atL hp
  omega

end

section
variable [Host] {G C : Label → Nat} [End]

/-! ## The kept memory -/

/-- **The memory that the process keeps**: the pool's and the threads', and `TABLES`' buffers. -/
def memL (G C : Label → Nat) (p : BitVec 64) : Prop := memW G C p ∨ InRegions bufs p

omit [Host] [End] in
theorem bufs_at {p : BitVec 64} (h : InRegions bufs p) : 0x100004D0 ≤ p.toNat ∧ p.toNat < 0x101004E0 := by
  obtain ⟨r, hr, h⟩ := h
  simp only [bufs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · have := rgN (A := 0x100004D0) (n := 0x80000) h (by decide)
    omega
  · have := rgN (A := 0x100804E0) (n := 0x80000) h (by decide)
    omega

theorem mem_atL (hF : HostFacts G C) (hT : ThreadFacts C) {p : BitVec 64} (h : memL G C p) :
    (0x10000080 ≤ p.toNat ∧ p.toNat < 0x101004E0) ∨ (0x30000000 ≤ p.toNat ∧ p.toNat < 0x300000A0) := by
  rcases h with h | h
  · have := WarmProve.mem_at hF hT h
    omega
  · have := bufs_at h
    omega

theorem mem_safeL (hF : HostFacts G C) (hT : ThreadFacts C) : MemSafe proveImageAll σL (memL G C) := fun p hp ↦ by
  rcases hp with hp | hp
  · exact (WarmProve.mem_safe hF hT p hp).imp_left fun h ho ↦ h (own_sub ho)
  have h := bufs_at hp
  refine ⟨fun ho ↦ ?_, WarmProve.got_byte hF (by omega), ?_⟩
  · obtain ⟨b, hb, hq⟩ := hp
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact (apartL hF).1 b (live_newL (List.mem_cons_of_mem _ hb)) i hi ho
  · rintro ⟨r, hr, hq⟩
    obtain ⟨A, e, h1⟩ := region_at hF hr
    rw [e] at hq
    have := rgN hq (by omega)
    omega

/-- The pool, with `TABLES`' buffers live too. -/
theorem poolL (hF : HostFacts G C) (hT : ThreadFacts C) : PoolReady σL 2 pE wE cellW (scW C) (dL G C) := by
  have h30 : ∀ {q : BitVec 64}, (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) → (dL G C).get? q = (dW G C).get? q :=
    fun h ↦ dL_high hF (by omega) (by omega)
  have cell : ∀ {i q}, i < 2 → InRange (scratchCell ((scW C).tbs i) (scW C).off) scratchCellBytes q →
      (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) := fun {i q} hi hq ↦ by
    have hq : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q := hq
    rw [WarmProve.cell_eq hT i] at hq
    exact WarmProve.local_block hT hi WarmProve.scratch_mem hq
  have word : ∀ {i q}, i < 2 → ThreadWord (scW C).tbs i q → (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) := fun hi hq ↦
    let ⟨_, hl, _, h⟩ := WarmProve.word_local hq
    WarmProve.local_block hT hi hl h
  have stat : ∀ {l : Label × Nat}, l ∈ WarmProve.dispatchStatics → l ∈ proveImageAll.statics ∧ l ≠ (gPowTablesLabel, 56) := by decide +kernel
  refine PoolReady.of_agree_lines (WarmProve.pool_ready hF hT) ⟨rfl, rfl⟩ (apartL hF) (fun i hi q hq ↦ dL_some (by have := word hi hq; omega)) (fun q hq _ ↦ ?_)
    (fun _ _ _ hb ↦ live_oldL hb) (fun _ hb _ ↦ live_oldL hb) (fun _ _ ho ↦ .inl (own_sub ho)) (fun b hb ↦ ?_)
    fun q ⟨i, _, hi, hx⟩ ↦ h30 (word hi (.inl hx))
  · rcases hq with (h | h | h | h | h) | ⟨i, hi, h⟩
    · have := WarmProve.pool_mem h
      exact dL_high hF (by omega) (by omega)
    · obtain ⟨h1, h2⟩ := stat (l := (topologyLabel, 24)) List.mem_cons_self
      exact dL_static hF h1 h2 (Nat.lt_of_lt_of_le h (by decide))
    · obtain ⟨h1, h2⟩ := stat (l := (poolLabel, 16)) (List.mem_cons_of_mem _ List.mem_cons_self)
      exact dL_static hF h1 h2 (Nat.lt_of_lt_of_le h (by decide))
    · exact h30 (word (i := 0) (by decide) (.inl (by rw [show (scW C).tbs 0 = tbP from WarmProve.tb_eq.symm]; exact h)))
    · obtain ⟨h1, h2⟩ := stat (l := (globalPanicCountLabel, 8)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      exact dL_static hF h1 h2 h
    · exact h30 (cell hi h)
  · by_cases hb' : b ∈ σ2.live
    · exact .inl hb'
    · refine .inr fun i hi q hq hx ↦ ?_
      have h1 : (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) := hq.elim (cell hi) (word hi)
      rcases live_atL hb hx with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact hb' h
      · omega
      · omega

/-- **The statics are ready**: the pool between two dispatches with two threads, and `TABLES` built. -/
theorem readyL (hF : HostFacts G C) (hT : ThreadFacts C) : ReadyState σL tbP cellW (C scratchDtpoffLabel) (memL G C) (dL G C) := by
  have R := WarmProve.ready (G := G) (C := C) hF hT
  have hs : ∀ l ∈ [((topologyLabel, 24) : Label × Nat), (globalPanicCountLabel, 8), (envLockLabel, 12), (hrkDevice, 8), (hrkAvail, 1), (hrkInsecure, 1)],
      l ∈ proveImageAll.statics ∧ l ≠ (gPowTablesLabel, 56) := by decide +kernel
  have harr : ∀ q, InRange wE (workerBytes * 2) q → (dL G C).get? q = (dW G C).get? q := fun q hq ↦ by
    have := rgN (A := 0x10000310) (n := 48) (Nat.lt_of_lt_of_le hq (by decide)) (by decide)
    exact dL_high hF (by omega) (by omega)
  have pm : ∀ {q}, PoolMem pE wE 2 (dL G C) q → PoolMem pE wE 2 (dW G C) q := fun {q} ↦ (ProverX64V3Clmul.Runtime.poolMem_congr_of (fun _ ↦ harr) q).mp
  exact {
    topology := .inr ⟨2, by decide, ProverX64V3Clmul.Runtime.TopologyAt.of_agree (WarmProve.topology_at hF) fun i hi ↦
      dL_static hF (hs (topologyLabel, 24) (by simp)).1 (hs (topologyLabel, 24) (by simp)).2 (ProverAsm.Runtime.inRange_add (Nat.lt_of_lt_of_le hi (by decide)))⟩
    pool := .inr ⟨2, pE, wE, scW C, LibcWitness.Two.tb0, rfl, poolL hF hT, fun _ ↦ (WarmProve.pool_places hF hT).of_mem ⟨rfl, rfl⟩ fun _ ↦ pm, fun p hp ↦ by
      have hp : PoolMem pE wE 2 (dW G C) p ∨ InRegions ((scW C).regions 2) p ∨ (∃ i < 2, ThreadWord tbE i p) ∨ 2 ≤ 2 ∧ LateOwn σ2 2 tbE p := hp.imp_left pm
      have hm : memW G C p := by
        rcases hp with h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
      refine ⟨.inl hm, ?_⟩
      have hw : ¬ wordOf (dW G C) (addrOf gPowTablesLabel + 48#64) 4 = 0 := by
        obtain ⟨g1, g2, g3⟩ := WarmProve.ready_dispatch (gPowTablesLabel, 56) (by simp)
        have h := WarmProve.low_word hF g1 g2 g3 (o := 48) (n := 4) (by decide) (tables_word (EntryProve.loaded hF) proveImageAll_statics)
        rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, h.2]
        decide
      have hn := WarmProve.mem_still hF hT (p := p) (by
        rw [gPowBlocks_none hw]
        rintro ⟨r, hr, -⟩
        exact absurd hr List.not_mem_nil) hp
      rintro (hx | hx)
      · rw [blocksL hF] at hx
        have h1 := bufs_at hx
        have h2 := WarmProve.mem_at hF hT hm
        omega
      · exact hn (.inr hx)⟩
    starts := by
      have low : ∀ l ∈ startStatics, ∀ q, InRange (addrOf l.1) l.2 q → 0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000 := fun l hl q hq ↦ by
        have h1 := WarmProve.static_rg hF (WarmProve.start_statics l hl) hq
        have h2 := WarmProve.static_at hF (WarmProve.start_statics l hl)
        omega
      refine ⟨fun l hl i hi ↦ dL_some ?_, R.starts.noWrap, fun q hq ↦ ⟨fun ho ↦ (R.starts.off q hq).1 (own_sub ho), fun b hb hx ↦ ?_⟩⟩
      · have := low l hl _ (ProverAsm.Runtime.inRange_add hi)
        omega
      · obtain ⟨l, hl, hq⟩ := hq
        have h1 := low l hl q hq
        have h2 := live_atL hb hx
        omega
    tables := tablesL hF
    tablesMem := fun p hp ↦ .inr (by rwa [blocksL hF] at hp)
    panic := stL0 hF (hs (globalPanicCountLabel, 8) (by simp)).1 (hs (globalPanicCountLabel, 8) (by simp)).2 (Nat.le_refl 8) R.panic
    env := stL0 hF (hs (envLockLabel, 12) (by simp)).1 (hs (envLockLabel, 12) (by simp)).2 (by decide) R.env
    random := by
      obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩, h3⟩ := R.random
      have d := hs (hrkDevice, 8) (by simp)
      exact ⟨⟨a, ha, stL0 hF (hs (hrkAvail, 1) (by simp)).1 (hs (hrkAvail, 1) (by simp)).2 (Nat.le_refl 1) h1⟩,
        ⟨b, hb, stL0 hF (hs (hrkInsecure, 1) (by simp)).1 (hs (hrkInsecure, 1) (by simp)).2 (Nat.le_refl 1) h2⟩,
        h3.imp (fun h ↦ stL0 hF d.1 d.2 (by decide) h) fun h ↦ stL0 hF d.1 d.2 (by decide) h⟩
    inTask := R.inTask.of_agree fun i hi ↦ by
      have h := WarmProve.task_at (C := C) hT
      rw [← WarmProve.tb_eq] at h
      have e : (tbP + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 i).toNat = 0x30000000 + C inTaskDtpoffLabel := by
        rw [show i = 0 by omega, show (tbP + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0) = tbP + addrOf inTaskDtpoffLabel from BitVec.add_zero _]
        exact h.1
      exact dL_high hF (by omega) (by omega)
    thread := fun p hp ↦ .inl (R.thread p hp) }

/-- **`TABLE` is not built.** -/
theorem dlogL (hF : HostFacts G C) : ProverX64V3Clmul.Hints.DlogTableAt σL (dL G C) none := by
  have hL := EntryProve.loaded hF
  have hs : ((ProverX64V3Clmul.Hints.tableLabel, ProverX64V3Clmul.Hints.tableBytes) : Label × Nat) ∈ proveImageAll.statics ∧
      ((ProverX64V3Clmul.Hints.tableLabel, ProverX64V3Clmul.Hints.tableBytes) : Label × Nat) ≠ (topologyLabel, 24) ∧
      ((ProverX64V3Clmul.Hints.tableLabel, ProverX64V3Clmul.Hints.tableBytes) : Label × Nat) ≠ (poolLabel, 16) ∧
      ((ProverX64V3Clmul.Hints.tableLabel, ProverX64V3Clmul.Hints.tableBytes) : Label × Nat) ≠ (gPowTablesLabel, 56) := by decide +kernel
  obtain ⟨h0, h1, h2, h3⟩ := hs
  obtain ⟨-, t2, -, t4, t5⟩ := dlogTable_first hL
  have low : ∀ q, InRange (addrOf ProverX64V3Clmul.Hints.tableLabel) ProverX64V3Clmul.Hints.tableBytes q → q.toNat < 0x5000000 := fun q hq ↦ by
    have h1 := WarmProve.static_rg hF h0 hq
    have h2 := WarmProve.static_at hF h0
    dsimp only at h1 h2
    omega
  refine ⟨fun i hi ↦ dL_some (by have := low _ (ProverAsm.Runtime.inRange_add hi); omega), t2, fun q ⟨r, hr, hq⟩ ho ↦ ?_, t4,
    stL hF h0 h3 (by decide) (WarmProve.low_word hF h0 h1 h2 (by decide) t5)⟩
  obtain rfl := List.mem_singleton.1 hr
  have := low q hq
  have := (own2 (own_sub ho)).1
  omega

omit [End] in
theorem cells_prove {r : BitVec 64 × Nat} (h : r ∈ entryImage.cells tbP) : r ∈ proveImageAll.cells tbP := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
  exact List.mem_map.2 ⟨c, (List.append_nil proveImageAll.locals) ▸ hc, rfl⟩

omit [Host] [End] in
/-- No piece of the image has the label of a `tls_index`. -/
theorem tls_off : ∀ k ∈ proveImageAll.tls.map labelKey, k ∉ ((ImageWindows.pieces entryImage).map (·.label)).map labelKey := by heavy_decide

/-- The image, mapped and off the runtime and the heap. -/
theorem imageL (hF : HostFacts G C) (hX : InWindows) : ∀ r ∈ (entryImage.fixed ++ entryImage.writable) ++ entryImage.cells tbP,
    Mapped (dL G C) r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → (q.toNat < 0x10000000 ∨ 0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0) ∧ ¬ σL.own q ∧ ∀ b ∈ σL.live, ¬ InRange b.1 b.2 q := by
  intro r hr
  have key : ∃ A, r.1 = BitVec.ofNat 64 A ∧ (A + r.2 ≤ 0x10000000 ∨ 0x30000000 ≤ A ∧ A + r.2 ≤ 0x300000A0) := by
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨A, e, h⟩ := regionL hF hX hr
      exact ⟨A, e, .inl h⟩
    · obtain ⟨A, e, h⟩ := cell_at hF (cells_prove hr)
      exact ⟨A, e, .inr h⟩
  obtain ⟨A, e, h⟩ := key
  rw [e]
  refine ⟨dL_mapped (by omega), fun q hq ↦ ?_⟩
  have h1 := rgN hq (by omega)
  exact ⟨by omega, fun ho ↦ by have := (own2 (own_sub ho)).1; omega, fun b hb hx ↦ by have := live_atL hb hx; omega⟩

theorem holeL : HoleUnmapped (dL G C) := fun p hp ↦ by
  have hp : 2 ^ 62 ≤ p.toNat := hp.1
  rw [dL_get, ite_eq_right (by omega)]
  rfl

theorem fileL (hF : HostFacts G C) (hX : InWindows) : FileAt entryImage (dL G C) := (fileX hF hX).of_same fun _ hr _ hq ↦ dL_fixed hF hX hr hq

theorem loaderL (hF : HostFacts G C) (hX : InWindows) : LoaderAt entryImage (C scratchDtpoffLabel) (mL G C) where
  got l hl := slotL hF (List.mem_append_left _ (List.mem_append_left _ ((List.append_nil proveImageAll.got) ▸ hl)))
  weak l hl := .inl (slotL hF (List.mem_append_left _ (List.mem_append_right _ ((List.append_nil proveImageAll.weak) ▸ hl))))
  tls l hl := by
    have hl : l ∈ proveImageAll.tls := (List.append_nil proveImageAll.tls) ▸ hl
    have hw : l ∈ windowLabels := List.mem_append_left _ (fixed_labels (List.mem_append_right _ hl))
    have hr : (addrOf l, 16) ∈ entryImage.fixed := proveAll_sub_entry.fixed (tls_fixed hl)
    have h := EntryProve.zero_img (holdsL (G := G) (C := C)) hw (fun q hq e ↦ not_mem_of_keys tls_off hl (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩)) (o := 8) (n := 8) (by decide)
    rw [← hX l hw] at h
    refine h.of_agree fun i hi ↦ dL_fixed hF hX hr ?_
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact ProverAsm.Runtime.inRange_add (by omega)
  scratch := (hF.cell _ proveImageAll_statics.scratch).1.symm
  cxa := hF.cxa

/-! ## The kept state -/

omit [End] in
theorem keys_low (hF : HostFacts G C) {p : BitVec 64} (h : InRange (ProverX64V3Clmul.Shim.StartK.keysCell tbP) 24 p) : 0x30000000 ≤ p.toNat := by
  obtain ⟨A, e, h1, h2⟩ := cell_at hF (List.mem_map.2 ⟨_, ready_listed.2.2.2.2.2.1, rfl⟩)
  have h : InRange (tbP + addrOf keysDtpoffLabel) 24 p := h
  dsimp only at e h2
  rw [e] at h
  have := rgN h (by omega)
  omega

/-- No byte of `KEYS` is in the kept memory. -/
theorem keysL (hF : HostFacts G C) (hT : ThreadFacts C) : ∀ p, memL G C p → ¬ InRange (ProverX64V3Clmul.Shim.StartK.keysCell tbP) 24 p := fun p hp hk ↦ by
  have h30 := keys_low hF hk
  have own : ¬ OwnThread tbP cellW (C scratchDtpoffLabel) p := fun h ↦ keys_off_first (EntryProve.loaded hF) p h hk
  rcases hp with (h | ⟨r, hr, h⟩ | ⟨i, hi, h⟩ | ⟨-, h⟩ | h) | h
  · have := WarmProve.pool_mem h
    omega
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
    have hi : i < 2 := List.mem_range.1 hi
    rcases List.mem_cons.1 hr with rfl | hr
    · have h : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes p := h
      have h' := h
      rw [WarmProve.cell_eq hT i] at h'
      have h1 := WarmProve.local_at hT hi WarmProve.scratch_mem h'
      obtain rfl : i = 0 := by omega
      exact own (.inl (by rw [WarmProve.tb_eq]; exact h))
    · obtain rfl := List.mem_singleton.1 hr
      exact absurd h (WarmProve.no_line (i := i))
  · obtain ⟨l, hl, -, h'⟩ := WarmProve.word_local h
    have h1 := WarmProve.local_at hT hi hl h'
    obtain rfl : i = 0 := by omega
    exact own (.inr (.inl (by rw [WarmProve.cellW, WarmProve.tb_eq]; exact h.resolve_right fun h ↦ absurd h.1 (Nat.lt_irrefl 0))))
  · have := WarmProve.own_at hT h
    omega
  · exact own h
  · have := bufs_at h
    omega

omit [End] in
theorem region_table (hF : HostFacts G C) {p : BitVec 64} (h : InRange (addrOf ProverX64V3Clmul.Hints.tableLabel) ProverX64V3Clmul.Hints.tableBytes p) :
    0x1000000 ≤ p.toNat ∧ p.toNat < 0x5000000 := by
  have hs := ready_listed.2.2.2.2.1
  have h1 := WarmProve.static_rg hF hs h
  have h2 := WarmProve.static_at hF hs
  dsimp only at h1 h2
  omega

theorem keptByte_at (hF : HostFacts G C) (hT : ThreadFacts C) {p : BitVec 64} (h : memL G C p ∨ ProverX64V3Clmul.Hints.TableMem none p) :
    p.toNat < 0x101004E0 ∨ (0x30000000 ≤ p.toNat ∧ p.toNat < 0x300000A0) := by
  rcases h with h | h | ⟨_, h, -⟩
  · have := mem_atL hF hT h
    omega
  · have := region_table hF h
    omega
  · exact nomatch h

/-- **`KeptState`**: what the call before has left. -/
theorem keptL (hF : HostFacts G C) (hT : ThreadFacts C) (hX : InWindows) : KeptState σL tbP (C scratchDtpoffLabel) (memL G C) none (mL G C) := by
  have sub : ∀ {r}, r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tbP → r ∈ (entryImage.fixed ++ entryImage.writable) ++ entryImage.cells tbP :=
    fun h ↦ append_sub (append_sub proveAll_sub_entry.fixed proveAll_sub_entry.writable) (proveAll_sub_entry.cells tbP) h
  have exec : ∀ {q}, InRegions execOnly.readOnly q → q.toNat < 0x10000000 := fun ⟨r, hr, hq⟩ ↦
    region_lt hF hX (List.mem_append_left _ (List.mem_append_left _ (execOnly_sub_entry.readOnly hr))) hq
  have LE := loaderL hF hX
  exact {
    ready := readyL hF hT
    safe := mem_safeL hF hT
    map := fun p hp ↦ dL_some (by have := mem_atL hF hT hp; omega)
    image := fun r hr ↦ ⟨(imageL hF hX r (sub hr)).1, fun q hq ↦ ((imageL hF hX r (sub hr)).2 q hq).2⟩
    hole := holeL
    file := (fileL hF hX).of_sub proveAll_sub_entry
    loader := ⟨fun l hl ↦ LE.got l (proveAll_sub_entry.got hl), fun l hl ↦ LE.weak l (proveAll_sub_entry.weak hl), fun l hl ↦ LE.tls l (proveAll_sub_entry.tls hl), LE.scratch, LE.cxa⟩
    execFile := (fileL hF hX).of_sub execOnly_sub_entry
    table := dlogL hF
    tableApart := fun p hp hx ↦ by
      rcases hx with hx | ⟨_, h, -⟩
      · obtain ⟨-, h⟩ := region_table hF hx
        have := mem_atL hF hT hp
        omega
      · exact nomatch h
    keys := keysL hF hT
    objects := ⟨fun q hq hx ↦ by have := exec hx; have := mem_atL hF hT hq; omega, fun q hq hx ↦ by
      have := exec hx
      rcases hq with hq | hq | ⟨b, hb, hq⟩
      · have := (own2 (own_sub hq)).1
        omega
      · exact isNone_absurd (dL_some (by omega)) hq
      · have := live_atL hb hq
        omega⟩ }

/-! ## The call -/

/-- **The call**, Prove's code at `k`. -/
noncomputable def bL (k : Nat) (G C : Label → Nat) : ProverX64V3Clmul.Shim.Ctx where
  k := k
  m0 := mL G C
  rt := wrt 64
  S := 130160
  σ₀ := σL
  buf := 0#64
  cap := 0

theorem stack_eqL {k : Nat} : ProverX64V3Clmul.Shim.frameSize + (bL k G C).S = stackX := by
  have h1 : ProverX64V3Clmul.Shim.frameSize = 912 := rfl
  have h2 : (bL k G C).S = 130160 := rfl
  have h3 : stackX = 131072 := rfl
  omega

/-- The objects of the call are the input's block, the output's struct at `0x28000300` and the stack. -/
theorem call_atL {q : BitVec 64} (h : CallByte stackX 1 inputR 0#64 0 (mL G C) q) :
    (0x101004F0 ≤ q.toNat ∧ q.toNat < 0x10100750) ∨ (0x28000300 ≤ q.toNat ∧ q.toNat < 0x28000320) ∨ (0x3FFE0008 ≤ q.toNat ∧ q.toNat < 0x40000010) := by
  rcases h with h | h | h | h
  · unfold inputR at h
    omega
  · have := out_atL h
    omega
  · exact absurd h no_buf
  · exact .inr (.inr (stack_atL h))

/-- **The image at the call**, with the executor's objects. -/
theorem callImageL (hF : HostFacts G C) (hX : InWindows) : CallImage entryImage σL tbP (C scratchDtpoffLabel) stackX 1 inputR 0#64 0 (mL G C) := by
  have hP := EntryProve.held_apart hF
  have off : ∀ r ∈ (entryImage.fixed ++ entryImage.writable) ++ entryImage.cells tbP, Mapped (dL G C) r.1 r.2 ∧
      ∀ q, InRange r.1 r.2 q → OffRun σL stackX 1 inputR 0#64 0 (mL G C) q := fun r hr ↦ by
    obtain ⟨h1, h2⟩ := imageL hF hX r hr
    refine ⟨h1, fun q hq ↦ ⟨(h2 q hq).2.1, (h2 q hq).2.2, fun hc ↦ ?_⟩⟩
    have := (h2 q hq).1
    have := call_atL hc
    omega
  exact ⟨linkL hF hX, fileL hF hX, loaderL hF hX, {
    held := fun r hr ↦ off r (List.mem_append_left _ hr)
    cells := fun r hr ↦ off r (List.mem_append_right _ hr)
    cellsNoWrap := fun r hr ↦ hP.cellsNoWrap r (cells_prove hr)
    cellsGot := fun r hr ↦ hP.cellsGot r (cells_prove hr)
    cellsOff := fun r hr c hc q hq hq' ↦ by
      have h1 := region_lt hF hX hr hq
      obtain ⟨A, e, h3, h4⟩ := cell_at hF (cells_prove hc)
      rw [e] at hq'
      have := rgN hq' (by omega)
      omega
    cellsApart := fun a ha c hc ↦ hP.cellsApart a ((List.append_nil proveImageAll.locals) ▸ ha) c ((List.append_nil proveImageAll.locals) ▸ hc) }⟩

/-- **The executor's objects at the call.** -/
theorem execL (hF : HostFacts G C) (hX : InWindows) {R : BitVec 64 → Prop} (hR : ∀ p, R p → inputR p) :
    ExecOnlyAt σL tbP stackX 1 R 0#64 0 (mL G C) :=
  (ObjectsAt.of_callImage (callImageL hF hX) (prove_sub_all.trans proveAll_sub_entry) execOnly_sub_entry).areas hR

omit [Host] [End] in
theorem input_iff (p : BitVec 64) : inputR p ↔ InRange inputBlock.1 inputBlock.2 p :=
  ⟨fun h ↦ rgN' (A := 0x101004F0) (n := 0x260) h (by decide), fun h ↦ rgN (A := 0x101004F0) (n := 0x260) h (by decide)⟩

omit [Host] [End] in
/-- The input and the output's struct, in a memory with `EntryLoaded`'s bytes there. -/
private theorem args_of {d : DataMem} (h : ∀ p : BitVec 64, 0x28000000 ≤ p.toNat → p.toNat < 0x30000000 → d.get? p = EntryLoaded.dm.get? p)
    (hm : ∀ p : BitVec 64, p.toNat < 0x40001000 → (d.get? p).isSome) :
    ProverAsm.Statement.InputAt argR d (0x28000000#64) wInput ∧ ProverAsm.Statement.OutputAt d (0x28000300#64) 0#64 0 1 := by
  refine ⟨ProverX64V3Clmul.Shim.InputAt.congr (d := EntryLoaded.dm) EntryLoaded.input_at fun p hp ↦ ?_,
    ProverX64V3Clmul.Shim.OutputAt.congr (d := EntryLoaded.dm) EntryLoaded.output_at (fun p hp ↦ ?_) fun i hi ↦ ?_⟩
  · unfold argR at hp
    exact h p (by omega) (by omega)
  · rw [EntryLoaded.dm_get] at hp
    split at hp
    · rename_i h
      exact hm p h
    · cases hp
  · have e := nat_add (A := 0x28000300) (i := i) (by omega)
    exact h (BitVec.ofNat 64 0x28000300 + BitVec.ofNat 64 i) (by omega) (by omega)

omit [End] in
/-- The GOT slots are off the call's objects. -/
private theorem got_args (hF : HostFacts G C) {m : MachineData} (hm : reg m .rsi = 0x28000300#64) :
    ∀ p, argR p ∨ InRange (reg m .rsi) 32 p ∨ InRange 0#64 0 p → GotApart p 1 := fun p hp ↦ WarmProve.got_byte hF (by
  rcases hp with hp | hp | hp
  · unfold argR at hp
    omega
  · rw [hm] at hp
    have := rgN (A := 0x28000300) (n := 32) hp (by decide)
    omega
  · exact absurd hp (Nat.not_lt_zero _))

/-- A call before, at the first entry of `WarmProve`'s process. -/
def b0 (k : Nat) (G C : Label → Nat) : ProverX64V3Clmul.Shim.Ctx where
  k := k
  m0 := EntryProve.mP G C
  rt := wrt 64
  S := 15472
  σ₀ := σ0
  buf := 0#64
  cap := 0

omit [End] in
theorem stack_eq0 {k : Nat} : ProverX64V3Clmul.Shim.frameSize + (b0 k G C).S = EntryLoaded.stackE := by
  have h1 : ProverX64V3Clmul.Shim.frameSize = 912 := rfl
  have h2 : (b0 k G C).S = 15472 := rfl
  have h3 : EntryLoaded.stackE = 16384 := rfl
  omega

omit [End] in
/-- **The caller's part of that call.** `LegalCall.later` takes the linked file's facts from a legal call. -/
theorem input0 (hF : HostFacts G C) (k : Nat) : ProveInput (b0 k G C) wInput argR := by
  obtain ⟨a1, a2⟩ := args_of (d := EntryProve.dP G C) (fun p h h' ↦ EntryProve.dP_far (by omega) (.inl h')) fun p h ↦ by
    rw [EntryProve.dP_get, ite_eq_left h]
    rfl
  have stk : ∀ {q}, scratchRet (EntryProve.mP G C) EntryLoaded.stackE q → 0x3FFFC008 ≤ q.toNat ∧ q.toNat < 0x40000010 := EntryProve.stack_at (Nat.le_refl _)
  obtain ⟨-, r2, r3, -, r5, -⟩ := EntryProve.rtPre hF
  have out : ∀ {q}, InRange (reg (EntryProve.mP G C) .rsi) 32 q → 0x28000300 ≤ q.toNat ∧ q.toNat < 0x28000320 := EntryProve.out_at
  exact {
    input := a1
    output := a2
    align := show (0x40000008#64).toNat % 16 = 8 by decide
    df := rfl
    rt := by
      rw [stack_eq0]
      refine ⟨EntryProve.stack_ok (Nat.le_refl _), r2, r3, fun p hp ↦ EntryLoaded.not_own (by have := stk hp; omega), r5, fun l hl i hi hs ↦ ?_⟩
      have h := stk hs
      obtain ⟨e', h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
      rw [e', nat_add (by omega)] at h
      omega
    hole := fun p hp ↦ by
      have hp : 2 ^ 62 ≤ p.toNat := hp.1
      show ((EntryProve.dP G C).get? p).isNone = true
      rw [EntryProve.dP_get, ite_eq_right (by omega)]
      rfl
    areas := fun p hp ↦ by
      unfold argR at hp
      rw [stack_eq0]
      exact ⟨fun h ↦ by have := out h; omega, Nat.not_lt_zero _, fun h ↦ by have := stk h; omega, EntryLoaded.not_own (by omega)⟩
    out := fun p hp ↦ by
      have hp := out hp
      rw [stack_eq0]
      exact ⟨Nat.not_lt_zero _, fun h ↦ by have := stk h; omega, EntryLoaded.not_own (by omega)⟩
    buf := fun _ hp ↦ absurd hp (Nat.not_lt_zero _)
    outWrap := show (0x28000300#64).toNat + 32 ≤ 2 ^ 64 by decide
    empty := fun _ o _ ↦ .inr (show (0#64).toNat + 0 ≤ o.1.toNat from Nat.zero_le _)
    got := got_args hF rfl
    live := fun _ h ↦ nomatch h }

/-- **Words of the input**, from their bytes. -/
private theorem words_atL (o : Nat) (ws : List Nat) (ho : o + 8 * ws.length ≤ 0x260)
    (hw : ∀ i (h : i < ws.length), ws[i] < 256 ^ 8 ∧ ∀ k < 8, inputByte (o + 8 * i + k) = UInt8.ofNat (ws[i] / 256 ^ k % 256)) :
    ProverAsm.Statement.WordsAt inputR (dL G C) (BitVec.ofNat 64 (0x101004F0 + o)) ws := by
  have e : ∀ i k, i < ws.length → k < 8 → (BitVec.ofNat 64 (0x101004F0 + o) + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k).toNat = 0x101004F0 + o + 8 * i + k := fun i k hi hk ↦ by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact nat_ofNat (by omega)
  have h8 : ∀ {v k : Nat}, k < (ProverAsm.Statement.leBytes 8 v).length → k < 8 := fun h ↦ by simpa [ProverAsm.Statement.leBytes] using h
  refine ⟨by rw [nat_ofNat (by omega)]; omega, fun i hi ↦ ⟨(hw i hi).1, fun k hk ↦ ?_, fun k hk ↦ ?_⟩⟩
  · have hk8 := h8 hk
    have ei := e i k hi hk8
    show (dL G C).get? (BitVec.ofNat 64 (0x101004F0 + o) + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k) = _
    rw [dL_get, ite_eq_left (by omega)]
    refine congrArg some ?_
    unfold bytL heapByte
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ei, show 0x101004F0 + o + 8 * i + k - 0x101004F0 = o + 8 * i + k by omega, (hw i hi).2 k hk8]
    simp [ProverAsm.Statement.leBytes]
  · have hk8 := h8 hk
    have ei := e i k hi hk8
    show inputR (BitVec.ofNat 64 (0x101004F0 + o) + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k)
    unfold inputR
    omega

/-- The input in its block. -/
theorem input_atL : ProverAsm.Statement.InputAt inputR (dL G C) (0x101004F0#64) wInput := by
  have none_words : ∀ ws, ProverAsm.Statement.WordArea inputR (dL G C) 0 0 ws := fun _ ↦ ⟨by decide, fun h ↦ absurd rfl h⟩
  exact ⟨by decide, by decide, by decide, EntryLoaded.wAreas, 0x101006F0, 0, 0, 0, 0, 0, 0, 0, EntryLoaded.encodes,
    words_atL 0 _ (by decide +kernel) (by decide +kernel),
    ⟨by decide, fun _ ↦ ⟨by decide, by decide, words_atL 0x200 _ (by decide +kernel) (by decide +kernel)⟩⟩,
    none_words _, none_words _, ⟨by decide +kernel, fun h ↦ absurd rfl h⟩, none_words _, none_words _, none_words _, none_words _⟩

/-- **The caller's part.** The input is in the block `inputBlock`. -/
theorem inputL (hF : HostFacts G C) (k : Nat) : ProveInput (bL k G C) wInput inputR := by
  obtain ⟨-, a2⟩ := args_of (d := dL G C) (fun p h h' ↦
    (dL_high hF (by omega) (by omega)).trans ((WarmProve.dW_far hF (by omega)).trans (EntryProve.dP_far (by omega) (.inl h')))) fun p h ↦ dL_some h
  have own : ∀ {p : BitVec 64}, 0x20000000 ≤ p.toNat → ¬ σL.own p := fun h ho ↦ by
    have := (own2 (own_sub ho)).1
    omega
  have inp : ∀ {p}, inputR p → ¬ σL.own p := fun {p} hp ho ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset ((input_iff p).1 hp)
    exact (apartL hF).1 inputBlock (live_newL List.mem_cons_self) i hi ho
  exact {
    input := input_atL
    output := a2
    align := show (0x40000008#64).toNat % 16 = 8 by decide
    df := rfl
    rt := by
      rw [stack_eqL]
      exact rtL hF
    hole := holeL
    areas := fun p hp ↦ by
      have ho := inp hp
      unfold inputR at hp
      rw [stack_eqL]
      exact ⟨fun h ↦ by have := out_atL h; omega, Nat.not_lt_zero _, fun h ↦ by have := stack_atL h; omega, ho⟩
    out := fun p hp ↦ by
      have hp := out_atL hp
      rw [stack_eqL]
      exact ⟨Nat.not_lt_zero _, fun h ↦ by have := stack_atL h; omega, own (by omega)⟩
    buf := fun _ hp ↦ absurd hp (Nat.not_lt_zero _)
    outWrap := show (0x28000300#64).toNat + 32 ≤ 2 ^ 64 by decide
    empty := fun _ o _ ↦ .inr (show (0#64).toNat + 0 ≤ o.1.toNat from Nat.zero_le _)
    got := fun p hp ↦ hp.elim (fun hp ↦ WarmProve.got_byte hF (by unfold inputR at hp; omega)) fun hp ↦ got_args hF (m := mL G C) rfl p (.inr hp)
    live := fun a ha ↦ by
      have hst : StackOk (bL k G C).m0 (ProverX64V3Clmul.Shim.frameSize + (bL k G C).S) := by
        rw [stack_eqL]
        exact stack_okL
      have hl := (apartL hF).2.2 a ha
      refine ProverAsm.Runtime.Fragment.apart_of_disjoint hl.2.2.2.2.1 (Nat.succ_pos _) hl.2.1 ?_ fun q hq hq' ↦ ?_
      · have h1 := hst.1
        have h2 := hst.2.1
        unfold NoWrap
        rw [← stack_entry, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      · have h := scratch_entry.2 hq'
        rw [stack_eqL] at h
        have := stack_atL h
        have := live_atL ha hq
        omega }

omit [End] in
/-- `TABLES`' vtable does not wrap around. -/
theorem vtable_wrap (hF : HostFacts G C) : NoWrap (addrOf ProverAsm.Statement.Build.X64.gPowInitVtableLabel) 40 := by
  have hl : ProverAsm.Statement.Build.X64.gPowInitVtableLabel ∈ proveLabels := by decide +kernel
  have hi := List.idxOf_lt_length_of_mem hl
  have hn := hF.few
  unfold NoWrap
  rw [hF.data _ hl]
  unfold idxAddr
  rw [nat_ofNat (by omega)]
  omega

/-- **The call is legal**, from the kept state and the caller's part. -/
theorem legalL (hF : HostFacts G C) (hT : ThreadFacts C) (hX : InWindows) {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k) :
    LegalCall (bL k G C) wInput (InMem inputR (mL G C).dmem) tbP cellW (C scratchDtpoffLabel) (memL G C) none := by
  have first := legalCall_first (b := b0 k G C) (tb := tbP) (off := C scratchDtpoffLabel) hp (vtable_wrap hF) (by
    rw [stack_eq0]
    exact EntryProve.loaded hF) (EntryProve.process_start hF) (input0 hF k)
  refine LegalCall.later first (b' := bL k G C) (keptL hF hT hX) hp (inputL hF k) fun q hc hk ↦ ?_
  rw [stack_eqL] at hc
  have hc := call_atL hc
  rcases hk with (hk | ⟨b, hb, ⟨p, hp, hin⟩, hq⟩) | ⟨r, hr, hq⟩
  · have := keptByte_at hF hT hk
    omega
  · -- a live block with a kept byte is not the input's
    have h1 := keptByte_at hF hT hp
    rcases live_atL hb hq with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩
    · omega
    · omega
    · have := (input_iff p).2 hin
      unfold inputR at this
      omega
  · have := ((imageL hF hX r (append_sub (append_sub proveAll_sub_entry.fixed proveAll_sub_entry.writable) (proveAll_sub_entry.cells tbP) hr)).2 q hq).1
    omega

omit [End] in
/-- **`ExecLink`** there. -/
theorem exec_link (hF : HostFacts G C) : ExecLink := by
  have key : ∀ l ∈ proveLabels, (addrOf l).toNat = 0x1000000 + 0x4000 * proveLabels.idxOf l := fun l hl ↦ by
    have := List.idxOf_lt_length_of_mem hl
    have hn := hF.few
    rw [hF.data l hl]
    unfold idxAddr
    exact nat_ofNat (by omega)
  have h1 := key hrkPathError (by decide +kernel)
  have h2 := key ProverX64V3Clmul.Hints.tableLabel (by decide +kernel)
  refine ⟨fun h ↦ ?_, by rw [h2]; omega, by rw [h2]; omega⟩
  rw [h] at h1
  have h1 : 0 = 0x1000000 + 0x4000 * proveLabels.idxOf hrkPathError := h1
  omega

end

/-! ## A host -/

open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost
open ProverAsm.Witness.PlaceCells (startOf)
open ProverAsm.Witness.LibHost (pairwise_total label_index)
open ProverAsm.Witness.FirstCall (cellProg cellStarts bytes_pad cell_labels cell_split)

/-- The code of `leanvm_prover_prove`. -/
def proveCode : Program := ProverX64V3Clmul.Prove.LeanvmProverProve.code

/-- The targets of the jump tables of the other functions. Prove's own targets are in its code. -/
def otherTargets : List Label := (proveImageAll.jumps.filter fun j ↦ !Nat.beq (labelKey j.1) (labelKey ProverX64V3Clmul.Shim.jumpTableLabel)).flatMap (·.2)

/-- The labels with a window. -/
def hostLabels : List Label := windowLabels ++ (otherTargets ++ ["__cxa_thread_atexit_impl"])

theorem few_host : hostLabels.length ≤ 0x3C00 := by heavy_decide

/-- **The labels with small addresses**: the thread-locals' offsets below `160`, those of the prover's module and of std, then the GOT slots. -/
def cells : List (Label × Nat) :=
  proveImageAll.locals.map (fun c ↦ (c.1, max 8 c.2)) ++ (startLocals.filter fun l ↦ !(proveImageAll.locals.any fun c ↦ Nat.beq (labelKey c.1) (labelKey l.1))) ++
    (".LWitnessPad", 24) :: slotLabels.eraseDups.map fun l ↦ (gotLabel l, 8)

/-- Their addresses. -/
def cellsAt : List (Label × Nat) := cellStarts 0 cells

/-- What is before Prove's code: the cells, a pad and the windows. -/
def front : Program := cellProg cells ++ (.nops (PlaceHost.dataAt - bytes (cellProg cells)) :: windows [] hostLabels)

/-- The program: Prove's code comes last. -/
def prog : Program := front ++ proveCode

theorem cells_size : bytes (cellProg cells) ≤ PlaceHost.dataAt := by heavy_decide

theorem code_size : bytes proveCode ≤ 0x10000 := by heavy_decide

/-- For variables: a step that compares the bytes of two programs evaluates both. -/
private theorem size_lt {a b n D : Nat} (hD : D ≤ 0x1000000) (h1 : a ≤ D) (h2 : b ≤ 0x10000) (hn : n ≤ 0x3C00) : a + (D - a + 0x4000 * n) + b < 2 ^ 31 := by omega

theorem front_bytes : bytes front = bytes (cellProg cells) + (PlaceHost.dataAt - bytes (cellProg cells) + 0x4000 * hostLabels.length) :=
  (bytes_append _ _).trans (congrArg (bytes (cellProg cells) + ·) ((bytes_pad _ _).trans (congrArg (PlaceHost.dataAt - bytes (cellProg cells) + ·) (bytes_windows [] hostLabels))))

theorem prog_small : bytes prog < 2 ^ 31 := by
  have e : bytes prog = bytes front + bytes proveCode := bytes_append _ _
  rw [e, front_bytes]
  exact size_lt (D := PlaceHost.dataAt) (Nat.le_refl _) cells_size code_size few_host

/-- The host. -/
@[instance_reducible]
def hostL : Host := seqHost prog (Nat.lt_trans prog_small (by decide))

/-- **The kernel's check of the labels**: those of the cells and of the code are different, and none has a window. -/
theorem labels_check : Bits.scanOwn 4194301 (hostLabels.map labelKey) ((cells.map (·.1) ++ progLabels proveCode).map labelKey) 0 = true := by decide +kernel

theorem prog_nodup : (progLabels prog).Nodup := by
  have h := Bits.scanOwn_sound labels_check
  have h1 := List.pairwise_append.1 (nodup_of_labelKeys h.1)
  have none_window : ∀ {l}, l ∈ progLabels (windows [] hostLabels) → l ∉ cells.map (·.1) ++ progLabels proveCode := fun hl hm ↦
    (h.2.2 _ (List.mem_map.2 ⟨_, (windows_mem hl).1, rfl⟩)).1 (List.mem_map.2 ⟨_, hm, rfl⟩)
  have hw : progLabels (.nops (PlaceHost.dataAt - bytes (cellProg cells)) :: windows [] hostLabels) = progLabels (windows [] hostLabels) := rfl
  unfold prog front
  rw [progLabels_append, progLabels_append, hw, cell_labels]
  refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨h1.1, windows_nodup [] hostLabels, fun l hl l' hl' he ↦ ?_⟩, h1.2.1, fun l hl l' hl' he ↦ ?_⟩
  · exact none_window hl' (he ▸ List.mem_append_left _ hl)
  · rcases List.mem_append.1 hl with hl | hl
    · exact h1.2.2 l hl l' hl' he
    · exact none_window hl (he ▸ List.mem_append_right _ hl')

/-- A label is at the number of bytes before it. -/
theorem label_at {Q R : Program} {l : Label} (h : prog = Q ++ .label l :: R) : @addrOf (@instLabelsOfHost hostL) l = BitVec.ofNat 64 (bytes Q) := by
  have hk : prog[Q.length]? = some (.label l) := by
    rw [h]
    exact get_mid _ _ _
  have ht : prog.take Q.length = Q := by rw [h, List.take_left]
  exact congrArg (·.toBitVec) ((seq_label prog_nodup hk).trans (congrArg (fun p ↦ Int64.ofNat (bytes p)) ht))

/-- Prove's code is placed. -/
theorem code_placed : ∃ k, @NativeRustcX64.Placed hostL proveCode k :=
  ⟨front.length, seq_placed prog_nodup ⟨[], by
    unfold prog
    rw [List.drop_left, List.append_nil]⟩⟩

theorem host_cell {l : Label} {k : Nat} (h : (l, k) ∈ cellsAt) : @addrOf (@instLabelsOfHost hostL) l = BitVec.ofNat 64 k := by
  obtain ⟨Q, R, h1, h2⟩ := cell_split h
  rw [h2, Nat.zero_add]
  refine label_at (R := R ++ (.nops (PlaceHost.dataAt - bytes (cellProg cells)) :: windows [] hostLabels) ++ proveCode) ?_
  unfold prog front
  rw [h1]
  simp only [List.append_assoc, List.cons_append]

theorem host_window {l : Label} (hl : l ∈ hostLabels) : @addrOf (@instLabelsOfHost hostL) l = BitVec.ofNat 64 (idxAddr hostLabels l) := by
  obtain ⟨Q, R, h1, h2⟩ := windows_split (seen := []) hl List.not_mem_nil
  have h := label_at (Q := cellProg cells ++ .nops (PlaceHost.dataAt - bytes (cellProg cells)) :: Q) (R := R ++ proveCode) (l := l) (by
    unfold prog front
    rw [h1]
    simp only [List.append_assoc, List.cons_append])
  refine h.trans (congrArg (BitVec.ofNat 64) ?_)
  have h1 := cells_size
  have h0 : PlaceHost.dataAt = 0x1000000 := rfl
  unfold idxAddr
  rw [bytes_append, bytes_pad, h2]
  omega

theorem host_windows : @InWindows (@instLabelsOfHost hostL) := fun l hl ↦ (host_window (List.mem_append_left _ hl)).trans (congrArg (BitVec.ofNat 64) (by
  unfold idxAddr hostLabels
  rw [List.idxOf_append_of_mem hl]))

/-- A label of the program is below `2 ^ 31`. -/
theorem host_near {l : Label} (h : l ∈ progLabels prog) : (@addrOf (@instLabelsOfHost hostL) l).toNat < 2 ^ 31 := by
  obtain ⟨j, hj⟩ := label_index h
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hj
  have hs : prog = prog.take j ++ .label l :: prog.drop (j + 1) := by rw [← he, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have hb : bytes prog = bytes (prog.take j) + bytes (.label l :: prog.drop (j + 1)) := (congrArg bytes hs).trans (bytes_append _ _)
  have hlt : bytes (prog.take j) < 2 ^ 31 := Nat.lt_of_le_of_lt (Nat.le.intro hb.symm) prog_small
  rw [label_at hs, nat_ofNat (Nat.lt_trans hlt (by decide))]
  exact hlt

/-- The targets of Prove's jump table are labels of its code. -/
theorem own_targets : ((proveImageAll.jumps.filter fun j ↦ Nat.beq (labelKey j.1) (labelKey ProverX64V3Clmul.Shim.jumpTableLabel)).all fun j ↦
    j.2.all fun l ↦ (progLabels proveCode).any (Nat.beq (labelKey l) <| labelKey ·)) = true := by heavy_decide

/-- The address of the GOT slot of `l`. -/
def slotOf (l : Label) : Nat := startOf cellsAt (gotLabel l)

theorem slots_in : ∀ l ∈ slotLabels, (gotLabel l, slotOf l) ∈ cellsAt ∧ 160 ≤ slotOf l ∧ slotOf l + 8 ≤ 4744 := by heavy_decide

theorem locals_in : (∀ c ∈ proveImageAll.locals, (c.1, startOf cellsAt c.1) ∈ cellsAt ∧ startOf cellsAt c.1 + c.2 ≤ 160) ∧
    ∀ a ∈ proveImageAll.locals, ∀ b ∈ proveImageAll.locals, a ≠ b →
      startOf cellsAt a.1 + a.2 ≤ startOf cellsAt b.1 ∨ startOf cellsAt b.1 + b.2 ≤ startOf cellsAt a.1 := by
  constructor <;> decide +kernel

theorem warm_in : (∀ c ∈ warmLocals, (c.1, startOf cellsAt c.1) ∈ cellsAt ∧ startOf cellsAt c.1 + c.2 ≤ 152) ∧
    ∀ a ∈ warmLocals, ∀ b ∈ warmLocals, a ≠ b →
      startOf cellsAt a.1 + a.2 ≤ startOf cellsAt b.1 ∨ startOf cellsAt b.1 + b.2 ≤ startOf cellsAt a.1 := by
  constructor <;> decide +kernel

theorem cells_order : cellsAt.Pairwise fun a b ↦ a.2 + 8 ≤ b.2 := by heavy_decide

/-- **The host has all addresses that the first state needs.** -/
theorem host_facts : @HostFacts (@instLabelsOfHost hostL) slotOf (startOf cellsAt) := by
  let _ : Kraken.Labels := @instLabelsOfHost hostL
  have cxa : "__cxa_thread_atexit_impl" ∈ hostLabels := List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))
  exact {
    data := fun l hl ↦ (host_windows l (List.mem_append_left _ hl)).trans (congrArg (BitVec.ofNat 64) (by
      unfold idxAddr windowLabels
      rw [List.idxOf_append_of_mem hl]))
    few := by decide +kernel
    slot := fun l hl ↦ ⟨host_cell (slots_in l hl).1, (slots_in l hl).2⟩
    slots := fun a ha b hb ↦ (pairwise_total cells_order (slots_in a ha).1 (slots_in b hb).1).imp_left fun e ↦
      (String.append_left_inj "@GOTPCREL").mp (congrArg Prod.fst e)
    cell := fun c hc ↦ ⟨host_cell (locals_in.1 c hc).1, (locals_in.1 c hc).2⟩
    cells := locals_in.2
    near := fun j hj l hl ↦ by
      cases hk : Nat.beq (labelKey j.1) (labelKey ProverX64V3Clmul.Shim.jumpTableLabel) with
      | true =>
        refine host_near ?_
        unfold prog
        rw [progLabels_append]
        obtain ⟨l', hl', he⟩ := List.any_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 own_targets j (List.mem_filter.2 ⟨hj, hk⟩)) l hl)
        exact List.mem_append_right _ (labelKey_inj (Nat.eq_of_beq_eq_true he) ▸ hl')
      | false =>
        have hm : l ∈ hostLabels := List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_filter.2 ⟨hj, by rw [hk]; rfl⟩, hl⟩))
        have := List.idxOf_lt_length_of_mem hm
        have hn := few_host
        rw [host_window hm]
        unfold idxAddr
        rw [nat_ofNat (by omega)]
        omega
    cxa := fun h ↦ by
      have := List.idxOf_lt_length_of_mem cxa
      have hn := few_host
      have h0 : (addrOf "__cxa_thread_atexit_impl").toNat = 0 := congrArg BitVec.toNat h
      rw [host_window cxa] at h0
      unfold idxAddr at h0
      rw [nat_ofNat (by omega)] at h0
      omega }

/-- **It has those of the threads' blocks.** -/
theorem thread_facts : @ThreadFacts (@instLabelsOfHost hostL) (startOf cellsAt) :=
  let _ : Kraken.Labels := @instLabelsOfHost hostL
  ⟨fun l hl ↦ ⟨host_cell (warm_in.1 l hl).1, (warm_in.1 l hl).2⟩, warm_in.2⟩

/-! ## All premises together -/

section
variable [Host] {G C : Label → Nat} [End]

/-- **All premises at the state `bL`**, on each host with these addresses and with Prove's code at `k`: the kept state of the call before (`KeptState`) with two threads and `TABLES`
built, worker `1`'s block, the caller's part with its input in a live block, and so `LegalCall`; the executor's objects, and the kept memory off them; `ExecLink`; and the stack of
`prove_published_of_execute`. -/
theorem premisesL (hF : HostFacts G C) (hT : ThreadFacts C) (hX : InWindows) {k : Nat} (hk : NativeRustcX64.Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k) :
    KeptState (bL k G C).σ₀ tbP (C scratchDtpoffLabel) (memL G C) none (bL k G C).m0 ∧ TopologyAt 2 (bL k G C).m0.dmem ∧ ¬ PoolUninit (bL k G C).m0.dmem ∧
      (bL k G C).σ₀.tls 1 ≠ 0 ∧ ProverAsm.Runtime.WordAt (bL k G C).m0.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧ gPowBlocks (bL k G C).m0.dmem ≠ [] ∧
      ProveInput (bL k G C) wInput inputR ∧ (∃ c ∈ (bL k G C).σ₀.live, ∀ p, inputR p → InRange c.1 c.2 p) ∧
      LegalCall (bL k G C) wInput (InMem inputR (bL k G C).m0.dmem) tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) (memL G C) none ∧
      ExecOnlyAt (bL k G C).σ₀ tbP (ProverX64V3Clmul.Shim.frameSize + (bL k G C).S) 1 (InMem inputR (bL k G C).m0.dmem) (bL k G C).buf (bL k G C).cap (bL k G C).m0 ∧
      (∀ q, memL G C q → ¬ InRegions execOnly.readOnly q) ∧ ExecLink ∧
      max ((bL k G C).rt.budget + 128448) (2 * (bL k G C).rt.budget + 9936) ≤ (bL k G C).S := by
  have K := keptL hF hT hX
  have T : TopologyAt 2 (dL G C) := ProverX64V3Clmul.Runtime.TopologyAt.of_agree (WarmProve.topology_at hF) fun i hi ↦
    dL_static hF (s := (topologyLabel, 24)) (by decide +kernel) (by decide +kernel) (ProverAsm.Runtime.inRange_add (Nat.lt_of_lt_of_le hi (by decide)))
  refine ⟨K, T, fun h ↦ ?_, tls_oneL, gPow_once hF, ?_, inputL hF _, ⟨inputBlock, live_newL List.mem_cons_self, fun p ↦ (input_iff p).1⟩, legalL hF hT hX hk, ?_, K.mem_off,
    exec_link hF, ?_⟩
  · -- the word of `POOL`'s `Once` is `0`
    have h0 := (poolL hF hT).1.2.1 (by decide)
    exact absurd (h.2.symm.trans h0.pool.2.1.2) (by decide)
  · show gPowBlocks (dL G C) ≠ []
    rw [blocksL hF]
    exact List.cons_ne_nil _ _
  · rw [stack_eqL]
    exact execL hF hX fun _ hp ↦ hp.1
  · show max (64 + 128448) (2 * 64 + 9936) ≤ 130160
    decide

end

/-- **The premises on the state of a later call hold together.** They are those of `premisesL`, with Prove's code placed. The theorem has no premise. -/
theorem laterCall_witness : ∃ (_ : Host) (b : ProverX64V3Clmul.Shim.Ctx) (x : ProverAsm.Statement.Input) (R M : BitVec 64 → Prop) (tb : BitVec 64) (off : Nat),
    KeptState b.σ₀ tb off M none b.m0 ∧ TopologyAt 2 b.m0.dmem ∧ ¬ PoolUninit b.m0.dmem ∧ b.σ₀.tls 1 ≠ 0 ∧
      ProverAsm.Runtime.WordAt b.m0.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧ gPowBlocks b.m0.dmem ≠ [] ∧
      ProveInput b x R ∧ (∃ c ∈ b.σ₀.live, ∀ p, R p → InRange c.1 c.2 p) ∧
      LegalCall b x (InMem R b.m0.dmem) tb (tb + addrOf workerIdDtpoffLabel) off M none ∧
      ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 (InMem R b.m0.dmem) b.buf b.cap b.m0 ∧ (∀ q, M q → ¬ InRegions execOnly.readOnly q) ∧
      ExecLink ∧ max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S ∧ NativeRustcX64.Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k := by
  let _ : Host := hostL
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := code_placed
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := premisesL host_facts thread_facts host_windows hk
  exact ⟨hostL, bL k slotOf (startOf cellsAt), wInput, inputR, memL slotOf (startOf cellsAt), tbP, startOf cellsAt scratchDtpoffLabel,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hk⟩

end

#guard_axioms keptL
#guard_axioms inputL
#guard_axioms legalL
#guard_axioms premisesL
#guard_axioms host_facts
#guard_axioms laterCall_witness

end ProverAsm.Witness.LaterCall
