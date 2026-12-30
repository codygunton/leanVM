module

public import ProverAsm.Witness.CallPlace
public import ProverAsm.Witness.LaterCall
import ProverAsm.Heavy

/-!
# The state of a first call, on each host that has the image's windows

`firstCall_witness` (`Witness/FirstCall.lean`) has the state `mX` of a first call on a host with a window for each target of a jump table too, so with no code. Here the
host has windows for the labels of the image only (`LaterCall.InWindows`), so the targets can be in placed code.

- `loadedF`: the loaded image at `mX`, on each host with `HostFacts` and these windows;
- `bF k B`: the call with Prove's code at `k` and the model runtime with the budget `B`;
- **`premisesF`**: `LegalCall`, `ExecOnlyAt`, and the first memory off the executor's objects.

**It shows consistency only. It says nothing of a real process.**
-/

namespace ProverAsm.Witness.ColdCall

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.EntryLoaded (argR wInput no_buf)
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.FirstCall hiding InWindows
open ProverAsm.Witness.LaterCall (InWindows windowLabels holdsL linkL fileX regionL)

public section

-- other modules have instances of `Labels` too
attribute [local instance high] instLabelsOfHost

private theorem mem_nil {α : Type} {l : List α} {x : α} (h : x ∈ l ++ []) : x ∈ l := (List.append_nil l) ▸ h

private theorem piece_add {p : Piece} (h : p ∈ ImageWindows.pieces entryImage) : p ∈ ImageWindows.pieces proveImageAll ∨ p ∈ ImageWindows.pieces execOnly := by
  simp only [ImageWindows.pieces, entryImage, Image.add, List.map_append, List.mem_append] at h ⊢
  tauto

private theorem zero_exec : ∀ k ∈ zeroLabels.map labelKey, k ∉ ((ImageWindows.pieces execOnly).map (·.label)).map labelKey := by decide +kernel

private theorem once_small : ∀ o ∈ proveImageAll.onces, o.1 ∈ proveImageAll.statics.map (·.1) ∧ o.2 + 4 ≤ 0x4000 := by decide +kernel

section
variable [Kraken.Labels] {G C : Label → Nat}

/-- The bytes of the labels with no piece are `0`. -/
theorem zeroF (hX : InWindows) {l : Label} (hl : l ∈ zeroLabels) {o n : Nat} (hn : o + n ≤ 0x4000) :
    ProverAsm.Runtime.WordAt (dX G C) (addrOf l + BitVec.ofNat 64 o) n 0 := by
  have hm : l ∈ windowLabels := List.mem_append_left _ (zero_labels l hl)
  rw [hX l hm]
  refine zero_img holdsL hm (fun q hq e ↦ ?_) hn
  rcases piece_add hq with hq | hq
  · exact not_mem_of_keys zero_off hl (e ▸ piece_label hq)
  · exact not_mem_of_keys zero_exec hl (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩)

theorem zeroF0 (hX : InWindows) {l : Label} (hl : l ∈ zeroLabels) {n : Nat} (hn : n ≤ 0x4000) : ProverAsm.Runtime.WordAt (dX G C) (addrOf l) n 0 := by
  have h := zeroF (G := G) (C := C) hX hl (o := 0) (n := n) (by omega)
  rwa [show addrOf l + BitVec.ofNat 64 0 = addrOf l from BitVec.add_zero _] at h

/-- The image's objects are apart from the call's. -/
theorem heldF (hF : HostFacts G C) (hX : InWindows) : HeldApart entryImage σ0 tbP stackX 1 argR 0#64 0 (mX G C) := by
  have hc : ∀ {r}, r ∈ entryImage.cells tbP → r ∈ proveImageAll.cells tbP := fun h ↦ by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    exact List.mem_map.2 ⟨c, mem_nil hc, rfl⟩
  have hP := held_apart hF
  exact {
    held := fun r hr ↦ by
      obtain ⟨A, e, h⟩ := regionL hF hX hr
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
      obtain ⟨A, e, h⟩ := regionL hF hX hr
      obtain ⟨B, e', h3, h4⟩ := cell_at hF (hc hc')
      rw [e] at hq
      rw [e'] at hq'
      have := rgN hq (by omega)
      have := rgN hq' (by omega)
      omega
    cellsApart := fun a ha c hc ↦ hP.cellsApart a (mem_nil ha) c (mem_nil hc) }

/-- **The statics' first values.** -/
theorem firstF (hF : HostFacts G C) (hX : InWindows) : FirstState entryImage tbP (dX G C) where
  once := onceAt holdsL entry_consistent
    (fun o ho ↦ ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (once_small o (mem_nil ho)).1)), (once_small o (mem_nil ho)).2⟩) hX
  panic := zeroF0 hX zero_mem.1.1 (n := 8) (by decide)
  std := by
    have hs := proveImageAll_statics.hooks
    have h := cell_word0 (n := 8) hF hs (by decide) (first_state hF).std.2.2.1
    have h' := cell_word (k := 8) (n := 1) hF hs (by decide) (cell_zero hF hs locals_ne.2.2 (o := 8) (n := 1) (by decide))
    exact ⟨zeroF0 hX zero_mem.1.2.1 (n := 4) (by decide), .inr (.inl (zeroF0 hX zero_mem.1.2.2 (n := 8) (by decide))), h, ⟨0, by decide, h'⟩,
      .inl (zeroF0 hX zero_mem.2.1 (n := 8) (by decide))⟩
  random := ⟨⟨0, by decide, zeroF0 hX zero_mem.2.2.1 (n := 1) (by decide)⟩, ⟨0, by decide, zeroF0 hX zero_mem.2.2.2.1 (n := 1) (by decide)⟩,
    .inr (zeroF0 hX zero_mem.2.2.2.2 (n := 4) (by decide))⟩
  inTask := cell_word0 hF proveImageAll_statics.inTask (Nat.le_refl _) (first_state hF).inTask
  worker := cell_word0 hF proveImageAll_statics.worker (Nat.le_refl _) (first_state hF).worker

/-- **The loaded image**, with the executor's objects. -/
theorem loadedF (hF : HostFacts G C) (hX : InWindows) :
    LoadedImage entryImage σ0 tbP (C scratchDtpoffLabel) stackX 1 argR 0#64 0 (mX G C) where
  link := linkL hF hX
  file := fileX hF hX
  loader := {
    got := fun l hl ↦ slotX hF (List.mem_append_left _ (List.mem_append_left _ (mem_nil hl)))
    weak := fun l hl ↦ .inl (slotX hF (List.mem_append_left _ (List.mem_append_right _ (mem_nil hl))))
    tls := fun l hl ↦ zeroF hX (List.mem_append_left _ (mem_nil hl)) (o := 8) (n := 8) (by decide)
    scratch := (hF.cell _ proveImageAll_statics.scratch).1.symm
    cxa := hF.cxa }
  held := heldF hF hX
  first := firstF hF hX

end

/-! ## The call -/

/-- **The first call**, with Prove's code at `k` and `B` bytes of stack for the library. -/
@[expose] def bF [Kraken.Labels] (k B : Nat) (G C : Label → Nat) : ProverX64V3Clmul.Shim.Ctx where
  k := k
  m0 := mX G C
  rt := wrt B
  S := 130160
  σ₀ := σ0
  buf := 0#64
  cap := 0

section
variable [Host] {G C : Label → Nat} {k B : Nat}

theorem stack_eqF : ProverX64V3Clmul.Shim.frameSize + (bF k B G C).S = stackX := stack_eq (G := G) (C := C)

/-- **The caller's part.** The runtime's invariant does not name the budget. -/
theorem inputF (hF : HostFacts G C) : ProveInput (bF k B G C) wInput argR := by
  have I := inputX hF
  exact ⟨I.input, I.output, I.align, I.df, I.rt, I.hole, I.areas, I.out, I.buf, I.outWrap, I.empty, I.got, I.live⟩

/-- **What a first call has at its entry**, on each host with these addresses and with Prove's code at `k`. -/
theorem premisesF (hF : HostFacts G C) (hX : InWindows) (hk : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k) :
    LegalCall (bF k B G C) wInput (InMem argR (mX G C).dmem) tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel)
        (OwnThread tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel)) none ∧
      ExecOnlyAt σ0 tbP (ProverX64V3Clmul.Shim.frameSize + (bF k B G C).S) 1 (InMem argR (mX G C).dmem) 0#64 0 (mX G C) ∧
      ∀ q, OwnThread tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) q → ¬ ProverAsm.Statement.Commit.X64.InRegions execOnly.readOnly q := by
  have hI : LoadedImage entryImage (bF k B G C).σ₀ tbP (C scratchDtpoffLabel) (ProverX64V3Clmul.Shim.frameSize + (bF k B G C).S) 1 argR
      (bF k B G C).buf (bF k B G C).cap (bF k B G C).m0 := by
    rw [stack_eqF]
    exact loadedF hF hX
  have hO := execOnlyAt_first hI
  exact ⟨legalCall_first (b := bF k B G C) hk (LaterCall.vtable_wrap hF) (hI.mono proveAll_sub_entry) (startX hF) (inputF hF), hO,
    hO.first_off proveImage_statics hI.loader.scratch⟩

end

end

#guard_axioms loadedF
#guard_axioms inputF
#guard_axioms premisesF

end ProverAsm.Witness.ColdCall
