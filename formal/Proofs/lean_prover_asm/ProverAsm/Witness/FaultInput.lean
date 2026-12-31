module

public import ProverAsm.Witness.FirstEntry
public import ProverAsm.Witness.CallInput
import all ProverAsm.Witness.FirstEntry
import ProverX64V3Clmul.Shim.Main
import ProverX64V3Clmul.KeccakGkr.Skip.Effect
import ProverAsm.Heavy

/-!
# A first call of Prove on an input on which the statement's executor fails (x86-64)

`Witness/FirstEntry.lean` has a first call with the input `wInput`, on which the executor halts. Here is the same call with one byte of the input's memory changed: the word of `main`'s frame is `2 ^ 28`, the
number of cells at which the executor gives up.

- `fInput`: the input. **`fails`**: the executor fails on it, with `outOfMemory` at `pc` 0. `valid_fault`: it is a valid input;
- **`premisesFault`**: `LegalCall`, `ExecOnlyAt`, and the first memory off the executor's objects, for this call.

**It shows consistency only. It says nothing of a real process.**
-/

namespace ProverAsm.Witness.FaultInput

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Statement (Areas Encodes InputAt OutputAt WordsAt)
open ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve ProverAsm.Witness.ColdCall
open ProverAsm.Witness.EntryLoaded (argByte argR dm dm_arg dm_get no_buf nat_ofNat nat_add wAreas wInput)
open ProverAsm.Witness.FirstCall hiding InWindows
open ProverAsm.Witness.LaterCall (InWindows windowLabels holdsL linkL regionL fitsL window_labels few_windows)

public section

-- other modules have instances of `Labels` too
attribute [local instance high] instLabelsOfHost

/-! ## The input -/

/-- `wInput` with a frame of `2 ^ 28` cells for `main`. -/
@[expose] def fInput : ProverAsm.Statement.Input := { wInput with adv := ⟨2 ^ 28, [], []⟩ }

/-- **The input is valid.** -/
theorem valid_fault : ProverAsm.Statement.ValidInput fInput :=
  let ⟨h1, h2, _, _, _⟩ := CallInput.valid_input
  ⟨h1, h2, fun _ h ↦ absurd h List.not_mem_nil, List.nodup_nil, List.nodup_nil⟩

theorem rate_fault : 1 ≤ fInput.rho ∧ fInput.rho ≤ 4 := CallInput.rate_ok

/-- **The statement's executor fails on the input.** -/
theorem fails : fInput.execution = .error (0, .outOfMemory) := by
  obtain ⟨C, hC, -⟩ := CallInput.ctx_w
  have hC : LeanVM.Prover.Exec.Ctx.of fInput.prog fInput.adv = .ok C := hC
  unfold ProverAsm.Statement.Input.execution LeanVM.Prover.Exec.execute
  rw [hC]
  simp only [bind, Except.bind]
  rw [ite_eq_left (show LeanVM.Prover.Exec.maxCells ≤ fInput.adv.mainFrame by decide)]
  rfl

/-! ## The memory -/

/-- The memory `d` with the changed byte: byte 3 of the frame's word. -/
@[expose] def frameMem (d : DataMem) : DataMem := writeBytes d 0x28000083#64 (fun _ ↦ 16) 1

theorem frameMem_get (d : DataMem) (p : BitVec 64) : (frameMem d).get? p = if p.toNat = 0x28000083 then some 16 else d.get? p := by
  have e : ((p - 0x28000083#64).toNat < 1) ↔ p.toNat = 0x28000083 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := p.isLt
    omega
  rw [frameMem, get?_writeBytes _ _ _ _ _ (by decide)]
  simp only [e]

theorem frameMem_same {d : DataMem} {p : BitVec 64} (h : p.toNat < 0x28000000 ∨ 0x28000100 ≤ p.toNat) : (frameMem d).get? p = d.get? p := by
  rw [frameMem_get, ite_eq_right (by omega)]

theorem frameMem_some {d : DataMem} (h : (d.get? 0x28000083#64).isSome) (p : BitVec 64) : ((frameMem d).get? p).isSome = (d.get? p).isSome := by
  rw [frameMem_get]
  split
  · next hp =>
    obtain rfl : p = 0x28000083#64 := BitVec.eq_of_toNat_eq hp
    exact h.symm
  · rfl

/-- The bytes of the input's words. -/
@[expose] def argF (k : Nat) : UInt8 := if k = 131 then 16 else argByte k

theorem argF_get {p : BitVec 64} (h1 : 0x28000000 ≤ p.toNat) (h2 : p.toNat < 0x28000400) : (frameMem dm).get? p = some (argF (p.toNat - 0x28000000)) := by
  rw [frameMem_get]
  unfold argF
  by_cases hp : p.toNat = 0x28000083
  · rw [ite_eq_left hp, ite_eq_left (by omega)]
  · rw [ite_eq_right hp, ite_eq_right (by omega), dm_arg h1 h2]

/-- Words of the input's memory, from their bytes. -/
theorem argsF_at (o : Nat) (ws : List Nat) (R : BitVec 64 → Prop) (ho : o + 8 * ws.length ≤ 0x400)
    (hw : ∀ i (h : i < ws.length), ws[i] < 256 ^ 8 ∧ ∀ k < 8, argF (o + 8 * i + k) = UInt8.ofNat (ws[i] / 256 ^ k % 256))
    (hR : ∀ p : BitVec 64, 0x28000000 + o ≤ p.toNat → p.toNat < 0x28000000 + o + 8 * ws.length → R p) : WordsAt R (frameMem dm) (BitVec.ofNat 64 (0x28000000 + o)) ws := by
  have e : ∀ i k, i < ws.length → k < 8 → (BitVec.ofNat 64 (0x28000000 + o) + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k).toNat = 0x28000000 + o + 8 * i + k := fun i k hi hk ↦ by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact nat_ofNat (by omega)
  have h8 : ∀ {v k : Nat}, k < (ProverAsm.Statement.leBytes 8 v).length → k < 8 := fun h ↦ by simpa [ProverAsm.Statement.leBytes] using h
  refine ⟨by rw [nat_ofNat (by omega)]; omega, fun i hi ↦ ⟨(hw i hi).1, fun k hk ↦ ?_, fun k hk ↦ ?_⟩⟩
  · have hk8 := h8 hk
    have ei := e i k hi hk8
    refine (argF_get (p := BitVec.ofNat 64 (0x28000000 + o) + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k) (by omega) (by omega)).trans (congrArg some ?_)
    rw [ei, show 0x28000000 + o + 8 * i + k - 0x28000000 = o + 8 * i + k by omega, (hw i hi).2 k hk8]
    simp [ProverAsm.Statement.leBytes]
  · have hk8 := h8 hk
    have ei := e i k hi hk8
    have h := hR (BitVec.ofNat 64 (0x28000000 + o) + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k) (by omega) (by omega)
    exact h

theorem input_fault : InputAt argR (frameMem dm) (BitVec.ofNat 64 0x28000000) fInput := by
  have none_words : ∀ ws, ProverAsm.Statement.WordArea argR (frameMem dm) 0 0 ws := fun _ ↦ ⟨by decide, fun h ↦ absurd rfl h⟩
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := EntryLoaded.encodes
  refine ⟨by decide, by decide, by decide, wAreas, 0x28000200, 0, 0, 0, 0, 0, 0, 0, ⟨c1, c2, c3, c4, c5, c6⟩,
    argsF_at 0 _ _ (by decide +kernel) (by decide +kernel) fun _ h1 h2 ↦ ⟨h1, Nat.lt_of_lt_of_le h2 (by decide +kernel)⟩,
    ⟨by decide, fun _ ↦ ⟨by decide, by decide, argsF_at 0x200 _ _ (by decide +kernel) (by decide +kernel) fun _ h1 h2 ↦ ⟨Nat.le_trans (by decide) h1, Nat.lt_of_lt_of_le h2 (by decide +kernel)⟩⟩⟩,
    none_words _, none_words _, ⟨by decide +kernel, fun h ↦ absurd rfl h⟩, none_words _, none_words _, none_words _, none_words _⟩

/-! ## The state -/

/-- The objects of the image do not depend on the values in the memory. -/
theorem heldApart_dmem [Kraken.Labels] {I : Image} {σ : RtState} {tb buf : BitVec 64} {n unit cap : Nat} {R : BitVec 64 → Prop} {m : MachineData} {d : DataMem} (hs : ∀ p, (d.get? p).isSome = (m.dmem.get? p).isSome)
    (h : HeldApart I σ tb n unit R buf cap m) : HeldApart I σ tb n unit R buf cap { m with dmem := d } where
  held := fun r hr ↦ ⟨fun i hi ↦ (hs _).trans ((h.held r hr).1 i hi), (h.held r hr).2⟩
  cells := fun r hr ↦ ⟨fun i hi ↦ (hs _).trans ((h.cells r hr).1 i hi), (h.cells r hr).2⟩
  cellsNoWrap := h.cellsNoWrap
  cellsGot := h.cellsGot
  cellsOff := h.cellsOff
  cellsApart := h.cellsApart

/-- **The input's premises for another memory and input**: the same bytes are mapped, and the runtime's memory, the result's words and the loader's slots are kept. -/
theorem proveInput_dmem [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x x' : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {d : DataMem} (I : ProveInput b x R) (hs : ∀ p, (d.get? p).isSome = (b.m0.dmem.get? p).isSome) (hi : InputAt R d b.inp x')
    (ho : ∀ i < 16, d.get? (b.outp + BitVec.ofNat 64 i) = b.m0.dmem.get? (b.outp + BitVec.ofNat 64 i)) (own : ∀ p, b.σ₀.own p → d.get? p = b.m0.dmem.get? p) (live : b.σ₀.live = [])
    (slots : ∀ l ∈ runtimeSyms, ProverAsm.Runtime.WordAt d (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat) : ProveInput { b with m0 := { b.m0 with dmem := d } } x' R where
  input := hi
  output := ProverX64V3Clmul.Shim.OutputAt.congr I.output (fun p hp ↦ (hs p).trans hp) ho
  align := I.align
  df := I.df
  rt := by
    obtain ⟨⟨s1, s2, s3⟩, i1, l1, o1, g1, a1⟩ := I.rt
    exact ⟨⟨s1, s2, fun i hi ↦ (hs _).trans (s3 i hi)⟩, b.rt.inv_frame _ _ _ i1 own, ⟨l1.1, l1.2.1, fun _ h ↦ absurd (live ▸ h) List.not_mem_nil⟩, o1, ⟨fun l hl ↦ ⟨slots l hl, (g1.1 l hl).2⟩, g1.2⟩, a1⟩
  hole := fun p hp ↦ by
    have h := I.hole p hp
    have e := hs p
    revert h e
    show (b.m0.dmem.get? p).isNone = true → (d.get? p).isSome = (b.m0.dmem.get? p).isSome → (d.get? p).isNone = true
    cases b.m0.dmem.get? p <;> cases d.get? p <;> simp
  areas := I.areas
  out := I.out
  buf := I.buf
  outWrap := I.outWrap
  empty := I.empty
  got := I.got
  live := I.live

section
variable [Kraken.Labels] {G C : Label → Nat}

/-- The state of the call. -/
@[expose] def mF (G C : Label → Nat) : MachineData := { mX G C with dmem := frameMem (dX G C) }

private theorem mF_some (p : BitVec 64) : ((frameMem (dX G C)).get? p).isSome = ((dX G C).get? p).isSome :=
  frameMem_some (by rw [dX_get]; rfl) p

private theorem wordF {a : BitVec 64} {n v : Nat} (h : ProverAsm.Runtime.WordAt (dX G C) a n v) (hf : ∀ i < n, (a + BitVec.ofNat 64 i).toNat < 0x28000000 ∨ 0x28000100 ≤ (a + BitVec.ofNat 64 i).toNat) :
    ProverAsm.Runtime.WordAt (frameMem (dX G C)) a n v := h.of_agree fun i hi ↦ frameMem_same (hf i hi)

private theorem holdsF : Holds windowLabels (ImageWindows.pieces entryImage) (frameMem (dX G C)) := fun a h1 h2 ↦ by
  have := few_windows
  exact (frameMem_same (.inl (by rw [nat_ofNat (by omega)]; omega))).trans (holdsL a h1 h2)

private theorem slotF (hF : HostFacts G C) {l : Label} (hl : l ∈ slotLabels) : ProverAsm.Runtime.WordAt (frameMem (dX G C)) (gotAddr l) 8 (addrOf l).toNat := by
  obtain ⟨e, h1, h2⟩ := hF.slot l hl
  exact wordF (slotX hF hl) fun i hi ↦ .inl (by rw [e, nat_add (by omega)]; omega)

private theorem cellF (hF : HostFacts G C) {c : Label × Nat} (hc : c ∈ proveImageAll.locals) {n v : Nat} (hk : n ≤ c.2) (h : ProverAsm.Runtime.WordAt (dX G C) (tbP + addrOf c.1) n v) :
    ProverAsm.Runtime.WordAt (frameMem (dX G C)) (tbP + addrOf c.1) n v := wordF h fun i hi ↦ .inr (by
  have := (hF.cell c hc).2
  rw [cell_addr hF hc, nat_add (by omega)]
  omega)

private theorem windowF (hX : InWindows) {l : Label} (hl : l ∈ zeroLabels) {o n v : Nat} (hn : o + n ≤ 0x4000) (h : ProverAsm.Runtime.WordAt (dX G C) (addrOf l + BitVec.ofNat 64 o) n v) :
    ProverAsm.Runtime.WordAt (frameMem (dX G C)) (addrOf l + BitVec.ofNat 64 o) n v := wordF h fun i hi ↦ .inl (by
  have hm : l ∈ windowLabels := List.mem_append_left _ (zero_labels l hl)
  have h1 : windowLabels.idxOf l < windowLabels.length := List.idxOf_lt_length_of_mem hm
  have h2 := few_windows
  rw [hX l hm]
  unfold idxAddr
  rw [ProverAsm.Runtime.add_ofNat_add, nat_add (by omega)]
  omega)

private theorem windowF0 (hX : InWindows) {l : Label} (hl : l ∈ zeroLabels) {n : Nat} (hn : n ≤ 0x4000) : ProverAsm.Runtime.WordAt (frameMem (dX G C)) (addrOf l) n 0 := by
  have h := windowF (G := G) (C := C) hX hl (o := 0) (n := n) (by omega) (zeroF hX hl (by omega))
  rwa [show addrOf l + BitVec.ofNat 64 0 = addrOf l from BitVec.add_zero _] at h

private theorem heldFault (hF : HostFacts G C) (hX : InWindows) : HeldApart entryImage σ0 tbP stackX 1 argR 0#64 0 (mF G C) := by
  exact heldApart_dmem mF_some (heldF hF hX)

private theorem firstFault (hF : HostFacts G C) (hX : InWindows) : FirstState entryImage tbP (frameMem (dX G C)) := by
  have h := firstF hF hX
  have hs := proveImageAll_statics.hooks
  exact {
    once := onceAt holdsF entry_consistent
      (fun o ho ↦ ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (once_small o (mem_nil ho)).1)), (once_small o (mem_nil ho)).2⟩) hX
    panic := windowF0 hX zero_mem.1.1 (n := 8) (by decide)
    std := by
      have h1 := cellF hF hs (by decide) h.std.2.2.1
      have h2 := FirstCall.cell_word (k := 8) (n := 1) hF hs (by decide) (cell_zero hF hs locals_ne.2.2 (o := 8) (n := 1) (by decide))
      refine ⟨windowF0 hX zero_mem.1.2.1 (n := 4) (by decide), .inr (.inl (windowF0 hX zero_mem.1.2.2 (n := 8) (by decide))), h1, ⟨0, by decide, wordF h2 fun i hi ↦ .inr ?_⟩, .inl (windowF0 hX zero_mem.2.1 (n := 8) (by decide))⟩
      have e : spawnHooksCell tbP = BitVec.ofNat 64 (0x30000000 + C spawnHooksDtpoffLabel) := cell_addr hF hs
      have hm := (hF.cell _ hs).2
      dsimp only at hm
      rw [ProverAsm.Runtime.add_ofNat_add, e, nat_add (by omega)]
      omega
    random := ⟨⟨0, by decide, windowF0 hX zero_mem.2.2.1 (n := 1) (by decide)⟩, ⟨0, by decide, windowF0 hX zero_mem.2.2.2.1 (n := 1) (by decide)⟩, .inr (windowF0 hX zero_mem.2.2.2.2 (n := 4) (by decide))⟩
    inTask := cellF hF proveImageAll_statics.inTask (Nat.le_refl _) h.inTask
    worker := cellF hF proveImageAll_statics.worker (Nat.le_refl _) h.worker }

/-- **The loaded image**, with the changed input. -/
theorem loadedFault (hF : HostFacts G C) (hX : InWindows) : LoadedImage entryImage σ0 tbP (C scratchDtpoffLabel) stackX 1 argR 0#64 0 (mF G C) where
  link := linkL hF hX
  file := fileAt holdsF entry_consistent fitsL (fun _ ↦ window_labels) (by have := few_windows; omega) hX fun j hj ↦ hF.near j ((List.append_nil proveImageAll.jumps) ▸ hj)
  loader := {
    got := fun l hl ↦ slotF hF (List.mem_append_left _ (List.mem_append_left _ (mem_nil hl)))
    weak := fun l hl ↦ .inl (slotF hF (List.mem_append_left _ (List.mem_append_right _ (mem_nil hl))))
    tls := fun l hl ↦ windowF hX (List.mem_append_left _ (mem_nil hl)) (by decide) (zeroF hX (List.mem_append_left _ (mem_nil hl)) (o := 8) (n := 8) (by decide))
    scratch := (hF.cell _ proveImageAll_statics.scratch).1.symm
    cxa := hF.cxa }
  held := heldFault hF hX
  first := firstFault hF hX

private theorem startFault (hF : HostFacts G C) : ProcessStart σ0 tbP (C scratchDtpoffLabel) (frameMem (dX G C)) := by
  have h := startX hF
  refine ⟨?_, h.main, h.workers⟩
  have hs := proveImageAll_statics.scratch
  have hm := (hF.cell _ hs).2
  have e : scratchCell tbP (C scratchDtpoffLabel) = BitVec.ofNat 64 (0x30000000 + C scratchDtpoffLabel) := by
    rw [← cell_addr hF hs]
    unfold scratchCell
    rw [(hF.cell _ hs).1]
  refine h.scratch.of_sameOutside (R := fun q ↦ 0x28000000 ≤ q.toNat ∧ q.toNat < 0x28000100) (fun q hq ↦ (mF_some q).trans hq) (fun q hq ↦ frameMem_same (by omega)) fun i hi _ hr ↦ ?_
  dsimp only at hr hm
  rw [e, nat_add (by omega)] at hr
  omega

end

/-- The first call on the changed input, with Prove's code at `k` and `B` bytes of stack for the library. -/
@[expose] def bFault [Kraken.Labels] (k B : Nat) (G C : Label → Nat) : ProverX64V3Clmul.Shim.Ctx := { bF k B G C with m0 := mF G C }

section
variable [Host] {G C : Label → Nat} {k B : Nat}

private theorem inputFault (hF : HostFacts G C) : ProveInput (bFault k B G C) fInput argR := by
  have I := inputF (k := k) (B := B) hF
  have far : ∀ {p : BitVec 64}, 0x10000000 ≤ p.toNat → p.toNat < 0x30000000 → (frameMem (dX G C)).get? p = (frameMem dm).get? p := fun h h' ↦ by
    rw [frameMem_get, frameMem_get, (dX_far (.inr h)).trans (dP_far h (.inl h'))]
  refine proveInput_dmem I mF_some (ProverX64V3Clmul.Shim.InputAt.congr (d := frameMem dm) input_fault fun p hp ↦ ?_) (fun i hi ↦ frameMem_same (.inr ?_)) (fun p hp ↦ frameMem_same ?_) rfl fun l hl ↦ slotF hF (List.mem_append_right _ hl)
  · unfold argR at hp
    exact far (by omega) (by omega)
  · have e := nat_add (A := 0x28000300) (i := i) (by omega)
    show 0x28000100 ≤ (BitVec.ofNat 64 0x28000300 + BitVec.ofNat 64 i).toNat
    omega
  · exact Classical.byContradiction fun h ↦ EntryLoaded.not_own (q := p) (by omega) hp

/-- **What a first call on an input on which the executor fails has at its entry**, on each host with these addresses and with Prove's code at `k`. -/
theorem premisesFault (hF : HostFacts G C) (hX : InWindows) (hk : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k) :
    LegalCall (bFault k B G C) fInput (InMem argR (mF G C).dmem) tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) (OwnThread tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel)) none ∧
      ExecOnlyAt σ0 tbP (ProverX64V3Clmul.Shim.frameSize + (bFault k B G C).S) 1 (InMem argR (mF G C).dmem) 0#64 0 (mF G C) ∧
      ∀ q, OwnThread tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) q → ¬ ProverAsm.Statement.Commit.X64.InRegions execOnly.readOnly q := by
  have hI : LoadedImage entryImage (bFault k B G C).σ₀ tbP (C scratchDtpoffLabel) (ProverX64V3Clmul.Shim.frameSize + (bFault k B G C).S) 1 argR (bFault k B G C).buf (bFault k B G C).cap (bFault k B G C).m0 := by
    rw [show ProverX64V3Clmul.Shim.frameSize + (bFault k B G C).S = stackX from stack_eq (G := G) (C := C)]
    exact loadedFault hF hX
  have hO := execOnlyAt_first hI
  exact ⟨legalCall_first (b := bFault k B G C) hk (LaterCall.vtable_wrap hF) (hI.mono proveAll_sub_entry) (startFault hF) (inputFault hF), hO, hO.first_off proveImage_statics hI.loader.scratch⟩

end

end

#guard_axioms fails
#guard_axioms valid_fault
#guard_axioms premisesFault

end ProverAsm.Witness.FaultInput
