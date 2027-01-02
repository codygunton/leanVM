module

public import ProverAsm.Witness.ColdLibFacts
public import ProverAsm.Witness.FirstEntry
public import ProverX64V3Clmul.Shim.StartK.RandomStateFalse
import ProverAsm.Contract.Prove.KeysPreChanged
import ProverAsm.Runtime.LibcWitness.AnyHost
import ProverAsm.Runtime.LibcWitness.Steps
import ProverAsm.Heavy
public meta import ProverAsm.Witness.CallLabels
public meta import ProverAsm.Witness.EntryProve

/-!
# `RandomStateSpec` is false on a closed host (x86-64)

**`randomStateSpec_false`**: on `host2` (`Witness/ColdLib.lean`: the pinned functions of the package, a model library that answers each request, `panic_fmt` as `ud2`) no `RandomStateSpec` holds for
the stack sizes from 848 to 130160 bytes, among them the size at `start`'s call. There is no premise.

The state (`mK`) is the memory of the first call of `Witness/FirstEntry.lean` with three changes: the 16 bytes at `.LCPI1124_0` are `8`, `DEVICE` is not opened (`3`), and the return address is outside the program.
`state_pre`: it meets the precondition of `RandomState::new`'s contract.

**What it shows.** The contract's precondition is too wide: it does not name the bytes of the path's constant, and with other bytes the pinned code does not return.
**What it does not show.** The memory is not the image's at that constant, so no state of a process loaded from the image is this one, and no end theorem is false by it. Nothing is said of `RandomState::new` with the
image's bytes. The host is a model.
-/

namespace ProverAsm.Witness.KeysFalse

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Statement
open ProverAsm.Runtime.Hrk (BadCall BadMask unwrapFailedLabel)
open ProverAsm.Witness.CallLabels ProverAsm.Witness.CallHost ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve ProverAsm.Witness.ColdLib ProverAsm.Witness.ColdCall
open ProverAsm.Witness.PlaceHost ProverAsm.Witness.LibHost ProverAsm.Witness.SeqHost
open ProverAsm.Witness.Place.All (functions codes slotOf cellsAt)
open ProverAsm.Witness.PlaceCells (startOf)
open ProverAsm.Statement.TranscriptTier (InRegions stackRegion)
open ProverX64V3Clmul.Shim.StartK (RandomStateSpec KeysPre KeysDrawn keysCell keysRegions startWrites)
open ProverX64V3Clmul.Shim (frameSize)

public section

/-- The constant of the path's test. -/
@[expose] def maskL : Label := ".LCPI1124_0"

/-! ## The memory -/

section
variable [Kraken.Labels]

/-- The memory `d` with `DEVICE` not opened, `8` in the 16 bytes of the path's constant, and the return address at `sp` outside the program. -/
@[expose] def badMem (d : DataMem) (sp : BitVec 64) : DataMem :=
  writeBytes (writeBytes (writeBytes d (addrOf hrkDevice) (fun i ↦ if i = 0 then 3 else 0) 4) (addrOf maskL) (fun _ ↦ 8) 16) sp (fun _ ↦ 0xFF) 8

/-- The changed bytes. -/
@[expose] def Changed (sp q : BitVec 64) : Prop := InRange (addrOf hrkDevice) 4 q ∨ InRange (addrOf maskL) 16 q ∨ InRange sp 8 q

variable {d : DataMem} {sp : BitVec 64}

omit [Kraken.Labels] in
local instance (a : BitVec 64) (n : Nat) (q : BitVec 64) : Decidable (InRange a n q) := inferInstanceAs (Decidable ((q - a).toNat < n))

theorem badMem_get (q : BitVec 64) : (badMem d sp).get? q = if InRange sp 8 q then some 0xFF else if InRange (addrOf maskL) 16 q then some 8 else
    if InRange (addrOf hrkDevice) 4 q then some (if (q - addrOf hrkDevice).toNat = 0 then 3 else 0) else d.get? q := by
  unfold badMem InRange
  rw [get?_writeBytes _ _ _ _ _ (by decide), get?_writeBytes _ _ _ _ _ (by decide), get?_writeBytes _ _ _ _ _ (by decide)]
  rfl

theorem badMem_same {q : BitVec 64} (h : ¬ Changed sp q) : (badMem d sp).get? q = d.get? q := by
  unfold Changed at h
  rw [badMem_get, ite_eq_right fun h' ↦ h (.inr (.inr h')), ite_eq_right fun h' ↦ h (.inr (.inl h')), ite_eq_right fun h' ↦ h (.inl h')]

theorem badMem_ret {q : BitVec 64} (h : InRange sp 8 q) : (badMem d sp).get? q = some 0xFF := by
  rw [badMem_get, ite_eq_left h]

theorem badMem_mask {q : BitVec 64} (h1 : ¬ InRange sp 8 q) (h2 : InRange (addrOf maskL) 16 q) : (badMem d sp).get? q = some 8 := by
  rw [badMem_get, ite_eq_right h1, ite_eq_left h2]

theorem badMem_dev {q : BitVec 64} (h1 : ¬ InRange sp 8 q) (h2 : ¬ InRange (addrOf maskL) 16 q) (h3 : InRange (addrOf hrkDevice) 4 q) :
    (badMem d sp).get? q = some (if (q - addrOf hrkDevice).toNat = 0 then 3 else 0) := by
  rw [badMem_get, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]

theorem badMem_some (h : ∀ q, Changed sp q → (d.get? q).isSome) (q : BitVec 64) : ((badMem d sp).get? q).isSome = (d.get? q).isSome := by
  by_cases hq : Changed sp q
  · rw [h q hq, badMem_get]
    unfold Changed at hq
    by_cases h1 : InRange sp 8 q
    · rw [ite_eq_left h1]; rfl
    by_cases h2 : InRange (addrOf maskL) 16 q
    · rw [ite_eq_right h1, ite_eq_left h2]; rfl
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (by tauto)]
    rfl
  · rw [badMem_same hq]

end

/-! ## The closed host -/

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

private theorem rg {A n : Nat} {q : BitVec 64} (h : InRange (BitVec.ofNat 64 A) n q) (h1 : A + n < 2 ^ 64) : A ≤ q.toNat ∧ q.toNat < A + n := by
  unfold InRange at h
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := A) (by omega)] at h
  have := q.isLt
  omega

/-- A part of a label's window. -/
private theorem win {l : Label} (hl : l ∈ callLabels) {o n : Nat} (hn : o + n ≤ 0x4000) {q : BitVec 64} (h : InRange (addrOf l + BitVec.ofNat 64 o) n q) :
    idxAddr callLabels l ≤ q.toNat ∧ q.toNat < idxAddr callLabels l + 0x4000 ∧ 0x1000000 ≤ q.toNat := by
  have hx : callLabels.idxOf l < callLabels.length := List.idxOf_lt_length_of_mem hl
  have hf := call_few
  rw [windows2 l hl, ← BitVec.ofNat_add] at h
  have e : idxAddr callLabels l = 0x1000000 + 0x4000 * callLabels.idxOf l := rfl
  have := rg h (by omega)
  omega

private theorem win0 {l : Label} (hl : l ∈ callLabels) {n : Nat} (hn : n ≤ 0x4000) {q : BitVec 64} (h : InRange (addrOf l) n q) :
    idxAddr callLabels l ≤ q.toNat ∧ q.toNat < idxAddr callLabels l + 0x4000 ∧ 0x1000000 ≤ q.toNat :=
  win hl (o := 0) (n := n) (by omega) (by rw [show addrOf l + BitVec.ofNat 64 0 = addrOf l from BitVec.add_zero _]; exact h)

/-- Parts of two windows are apart. -/
private theorem win_off {l l' : Label} (hl : l ∈ callLabels) (hl' : l' ∈ callLabels) (hne : l ≠ l') {o n k : Nat} (hn : o + n ≤ 0x4000) (hk : k ≤ 0x4000) {q : BitVec 64}
    (h : InRange (addrOf l + BitVec.ofNat 64 o) n q) : ¬ InRange (addrOf l') k q := fun h' ↦ by
  have h1 := win hl hn h
  have h2 := win0 hl' hk h'
  have := idxAddr_apart hl hl' hne
  omega

private theorem win_off0 {l l' : Label} (hl : l ∈ callLabels) (hl' : l' ∈ callLabels) (hne : l ≠ l') {n k : Nat} (hn : n ≤ 0x4000) (hk : k ≤ 0x4000) {q : BitVec 64}
    (h : InRange (addrOf l) n q) : ¬ InRange (addrOf l') k q :=
  win_off hl hl' hne (o := 0) (n := n) (by omega) hk (by rw [show addrOf l + BitVec.ofNat 64 0 = addrOf l from BitVec.add_zero _]; exact h)

private theorem labels_in : ∀ l ∈ [ProverAsm.Statement.Build.X64.gPowTablesLabel, keysTlsIndexLabel, hrkDeviceVtable, hrkOsTable, ".LJTI1119_0", ".LJTI1119_1", hrkAvail, hrkInsecure],
    l ∈ callLabels ∧ l ≠ maskL ∧ l ≠ hrkDevice := by heavy_decide

private theorem two_in : maskL ∈ callLabels ∧ hrkDevice ∈ callLabels ∧ maskL ≠ hrkDevice := by heavy_decide

private theorem got_in : ∀ l ∈ hrkLibcSyms ++ ["getrandom", "open64"], l ∈ slotLabels := by heavy_decide

private theorem objs_in : (hrkDevice, 8) ∈ proveImageAll.statics ∧ (maskL, 16) ∈ setupImage.reads ∧ (keysDtpoffLabel, 24) ∈ proveImageAll.locals := by heavy_decide

private theorem keys_ne : ((scratchDtpoffLabel, scratchCellBytes) : Label × Nat) ≠ (keysDtpoffLabel, 24) := by heavy_decide

private theorem compiled_in : ProverX64V3Clmul.Shim.ProgramNew.compiledDropJt ∈ proveImageAll.jumps := by heavy_decide

/-- The call of `Witness/FirstEntry.lean` on this host. -/
abbrev b3 (k B : Nat) : ProverX64V3Clmul.Shim.Ctx := bF k B slotOf (startOf cellsAt)

/-- Its state. -/
abbrev m3 : MachineData := FirstCall.mX slotOf (startOf cellsAt)

/-- **The state.** -/
@[expose] def mK : MachineData := { m3 with dmem := badMem m3.dmem (rspOf m3) }

private theorem mK_dmem : mK.dmem = badMem m3.dmem (rspOf m3) := rfl

private theorem mK_regs : mK.regs = m3.regs := by
  unfold mK
  rfl

private theorem mK_df : mK.df = m3.df := by
  unfold mK
  rfl

private theorem mK_rsp : rspOf mK = rspOf m3 := by
  unfold rspOf
  rw [mK_regs]

theorem prove3 : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k :=
  placed2 (f := Place.Prove2.fLeanvmProverProve) (by unfold functions; simp [Place.Prove2.fns])

/-- **The state meets the precondition of `RandomState::new`'s contract**, for each stack size up to the call's. -/
theorem state_pre {B S : Nat} (hS : S ≤ 130160) : CallRule mK ∧ RtPre (wrt B) S σ0 mK ∧ KeysPre (InRegions (startWrites tbP)) tbP σ0 mK S ∧ ¬ KeysDrawn tbP mK.dmem ∧ BadCall mK.dmem := by
  obtain ⟨k, hk⟩ := prove3
  have hX : LaterCall.InWindows := fun l hl ↦ windows2 l hl
  obtain ⟨L, -, -⟩ := premisesF (B := B) hostFacts2 hX hk
  have hI := inputF (k := k) (B := B) hostFacts2
  have himg := L.image
  obtain ⟨t1, t2, t3⟩ := two_in
  obtain ⟨o1, o2, o3⟩ := objs_in
  have hrt : RtPre (wrt B) (frameSize + 130160) σ0 m3 := hI.rt
  have hmono : ∀ q, scratchRet m3 S q → scratchRet m3 (frameSize + 130160) q := fun q hq ↦
    ProverAsm.Runtime.Hrk.scratchRet_down (j := 0) hrt.1 (BitVec.sub_zero _).symm (by omega) hq
  -- each object of the image is off the call's stack, the runtime and the heap
  have off : ∀ r ∈ imageRegions proveImageAll tbP, Mapped m3.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬ σ0.own q ∧ (∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q) ∧ ¬ scratchRet m3 (frameSize + 130160) q := fun r hr ↦ by
    have h : Mapped m3.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ0 (frameSize + 130160) 1 _ _ _ m3 q := (List.mem_append.mp hr).elim (himg.held.held r) (himg.held.cells r)
    exact ⟨h.1, fun q hq ↦ ⟨(h.2 q hq).1, (h.2 q hq).2.1, fun hx ↦ (h.2 q hq).2.2 (.inr (.inr (.inr hx)))⟩⟩
  have h0 : ImageHere proveImageAll S σ0 tbP (startOf cellsAt scratchDtpoffLabel) m3 :=
    ⟨setup_sub_all, himg.imageLink (ne_zero windows2 path_mem), himg.file, himg.loader, fun r hr ↦ ⟨(off r hr).1, fun q hq ↦ ⟨((off r hr).2 q hq).1, ((off r hr).2 q hq).2.1⟩⟩, L.hole,
      fun q hq ⟨r, hr, hx⟩ ↦ ((off r hr).2 q hx).2.2 (hmono q hq)⟩
  have hst0 : ProverX64V3Clmul.Shim.StartK.StartStatics σ0 m3.dmem (stackRegion m3 S) [] := by
    obtain ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩, -⟩ := L.hyp.statics
    exact startStatics_here h0 ⟨c1, c2, c3, c4, c5, c6, c7, h0.file.relJt h0.link.link compiled_in, c8, c9, c10, c11, c12⟩ hrt.2.2.1 hrt.2.2.2.2.1.2.1
      (fun b hb ↦ by
        have h3 := ((firstF (G := slotOf) (C := startOf cellsAt) hostFacts2 hX).once _ (List.mem_append_left _ proveImageAll_statics.tables)).2
        rw [gPowBlocks_none (d := m3.dmem) (fun h ↦ absurd (h3.symm.trans h) (by decide))] at hb
        cases hb) (fun _ h ↦ nomatch h)
  have hst := (firstF (G := slotOf) (C := startOf cellsAt) hostFacts2 hX).random
  have ha : (rspOf m3).toNat % 16 = 8 := hI.align
  have hk0 := keysPre_here h0 hst0 hst ha
  -- the changed bytes
  have rdev : (addrOf hrkDevice, 8) ∈ imageRegions proveImageAll tbP := List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun s : Label × Nat ↦ (addrOf s.1, s.2)) o1))
  have rmask : (addrOf maskL, 16) ∈ imageRegions proveImageAll tbP := List.mem_append_left _ (List.mem_append_left _ (reads_fixed (setup_sub_all.reads o2)))
  have hsp : ∀ q, InRange (rspOf m3) 8 q → scratchRet m3 S q := fun q hq ↦ by
    have h1 := hrt.1.1
    have h2 := hrt.1.2.1
    unfold scratchRet
    unfold InRange at hq ⊢
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [BitVec.toNat_sub] at hq
    have := q.isLt
    omega
  have hret : ∀ r ∈ imageRegions proveImageAll tbP, ∀ q, InRange r.1 r.2 q → ¬ InRange (rspOf m3) 8 q := fun r hr q hq hx ↦ ((off r hr).2 q hq).2.2 (hmono q (hsp q hx))
  have hmapped : ∀ q, Changed (rspOf m3) q → (m3.dmem.get? q).isSome := fun q hq ↦ by
    rcases hq with hq | hq | hq
    · obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact (off _ rdev).1 i (by simp only; omega)
    · obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact (off _ rmask).1 i hi
    · obtain ⟨i, hi, rfl⟩ := range_offset (hmono q (hsp q hq))
      exact hrt.1.2.2 i hi
  have hsome : ∀ p, (mK.dmem.get? p).isSome = (m3.dmem.get? p).isSome := by
    rw [mK_dmem]
    exact badMem_some hmapped
  have same : ∀ {q}, ¬ Changed (rspOf m3) q → mK.dmem.get? q = m3.dmem.get? q := by
    rw [mK_dmem]
    exact badMem_same
  -- a window that is none of the two
  have hwin : ∀ l ∈ [ProverAsm.Statement.Build.X64.gPowTablesLabel, keysTlsIndexLabel, hrkDeviceVtable, hrkOsTable, ".LJTI1119_0", ".LJTI1119_1", hrkAvail, hrkInsecure],
      ∀ {o n : Nat}, o + n ≤ 0x4000 → ∀ q, InRange (addrOf l + BitVec.ofNat 64 o) n q → mK.dmem.get? q = m3.dmem.get? q := fun l hl o n hn q hq ↦ same fun hc ↦ by
    obtain ⟨a1, a2, a3⟩ := labels_in l hl
    have hq' := win a1 hn hq
    rcases hc with hc | hc | hc
    · exact win_off a1 t2 a3 hn (by decide) hq hc
    · exact win_off a1 t1 a2 hn (by decide) hq hc
    · have := rg (A := 0x40000008) hc (by decide)
      have := call_few
      have : callLabels.idxOf l < callLabels.length := List.idxOf_lt_length_of_mem a1
      have e : idxAddr callLabels l = 0x1000000 + 0x4000 * callLabels.idxOf l := rfl
      omega
  have hwin0 : ∀ l ∈ [ProverAsm.Statement.Build.X64.gPowTablesLabel, keysTlsIndexLabel, hrkDeviceVtable, hrkOsTable, ".LJTI1119_0", ".LJTI1119_1", hrkAvail, hrkInsecure],
      ∀ {n : Nat}, n ≤ 0x4000 → ∀ q, InRange (addrOf l) n q → mK.dmem.get? q = m3.dmem.get? q := fun l hl n hn q hq ↦
    hwin l hl (o := 0) (n := n) (by omega) q (by rw [show addrOf l + BitVec.ofNat 64 0 = addrOf l from BitVec.add_zero _]; exact hq)
  have hgot : ∀ l ∈ slotLabels, ∀ q, InRange (gotAddr l) 8 q → mK.dmem.get? q = m3.dmem.get? q := fun l hl q hq ↦ same fun hc ↦ by
    obtain ⟨e, -, h2⟩ := hostFacts2.slot l hl
    rw [e] at hq
    have h3 := rg hq (by omega)
    rcases hc with hc | hc | hc
    · have := win0 t2 (by decide) hc
      omega
    · have := win0 t1 (by decide) hc
      omega
    · have := rg (A := 0x40000008) hc (by decide)
      omega
  -- the statics
  have w0 : ProverAsm.Runtime.WordAt mK.dmem (addrOf hrkAvail) 1 0 :=
    (zeroF0 (G := slotOf) (C := startOf cellsAt) hX zero_mem.2.2.1 (n := 1) (by decide)).of_agree fun i hi ↦ hwin0 _ (by simp) (n := 1) (by decide) _ (ProverAsm.Runtime.inRange_add hi)
  have w1 : ProverAsm.Runtime.WordAt mK.dmem (addrOf hrkInsecure) 1 0 :=
    (zeroF0 (G := slotOf) (C := startOf cellsAt) hX zero_mem.2.2.2.1 (n := 1) (by decide)).of_agree fun i hi ↦ hwin0 _ (by simp) (n := 1) (by decide) _ (ProverAsm.Runtime.inRange_add hi)
  have w3 : ProverAsm.Runtime.WordAt mK.dmem (addrOf hrkDevice) 4 3 := by
    refine wordAt_of_digits (by decide) fun i hi ↦ ?_
    have hx : InRange (addrOf hrkDevice) 4 (addrOf hrkDevice + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
    rw [mK_dmem]
    refine (badMem_dev (hret _ rdev _ (ProverAsm.Runtime.inRange_add (by simp only; omega))) (win_off0 t2 t1 (Ne.symm t3) (by decide) (by decide) hx) hx).trans ?_
    rw [show addrOf hrkDevice + BitVec.ofNat 64 i - addrOf hrkDevice = BitVec.ofNat 64 i by rw [BitVec.add_comm, BitVec.add_sub_cancel]]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    | _ + 4, h => omega
  have hbad : BadMask mK.dmem := fun i hi ↦ by
    have hi : i < 16 := by simpa only [List.length_replicate] using hi
    have hx : InRange (addrOf maskL) 16 (addrOf maskL + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
    rw [mK_dmem]
    exact (badMem_mask (hret _ rmask _ hx) hx).trans (by rw [List.getElem_replicate])
  refine ⟨⟨by rw [mK_rsp]; exact ha, mK_df.trans hI.df⟩, rtPre_changed hrt (by omega) mK_rsp hsome (fun p hp ↦ same fun hc ↦ ?_) fun l hl ↦ hgot l (List.mem_append_right _ hl), keysPre_changed hk0 hst0 mK_rsp hsome (fun r hr ↦ ?_)
    ⟨⟨0, by decide, w0⟩, ⟨0, by decide, w1⟩, .inl w3⟩, fun hd ↦ ?_, w0, w3, hbad⟩
  · rcases hc with hc | hc | hc
    · exact ((off _ rdev).2 p (Nat.lt_of_lt_of_le hc (by decide))).1 hp
    · exact ((off _ rmask).2 p hc).1 hp
    · exact hrt.2.2.2.1 p (hmono p (hsp p hc)) hp
  · unfold valued at hr
    rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hwin0 ProverAsm.Statement.Build.X64.gPowTablesLabel (by simp) (n := 56) (by decide)
      · exact hwin0 keysTlsIndexLabel (by simp) (n := 16) (by decide)
      · exact hwin hrkDeviceVtable (by simp) (o := 32) (n := 8) (by decide)
      · exact hwin0 hrkOsTable (by simp) (n := 24) (by decide)
      · exact hwin0 ".LJTI1119_0" (by simp) (n := 152) (by decide)
      · exact hwin0 ".LJTI1119_1" (by simp) (n := 152) (by decide)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact hgot l (got_in l hl)
  · -- the thread's keys are not drawn
    have hz := FirstCall.cell_word (k := 16) (n := 1) hostFacts2 o3 (by decide) (cell_zero hostFacts2 o3 keys_ne (o := 16) (n := 1) (by decide))
    have hcell : (tbP + addrOf keysDtpoffLabel, 24) ∈ proveImageAll.cells tbP := List.mem_map.2 ⟨(keysDtpoffLabel, 24), o3, rfl⟩
    have hc : (tbP + addrOf keysDtpoffLabel, 24) ∈ imageRegions proveImageAll tbP := List.mem_append_right _ hcell
    have hz' : ProverAsm.Runtime.WordAt mK.dmem (tbP + addrOf keysDtpoffLabel + BitVec.ofNat 64 16) 1 0 := hz.of_agree fun i hi ↦ same fun hx ↦ by
      have hq : InRange (tbP + addrOf keysDtpoffLabel) 24 (tbP + addrOf keysDtpoffLabel + BitVec.ofNat 64 16 + BitVec.ofNat 64 i) := by
        rw [ProverAsm.Runtime.add_ofNat_add]
        exact ProverAsm.Runtime.inRange_add (by omega)
      rcases hx with hx | hx | hx
      · exact himg.held.cellsOff _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun s : Label × Nat ↦ (addrOf s.1, s.2)) o1)) _ hcell _ (Nat.lt_of_lt_of_le hx (by decide)) hq
      · exact himg.held.cellsOff _ (List.mem_append_left _ (reads_fixed (setup_sub_all.reads o2))) _ hcell _ hx hq
      · exact hret _ hc _ hq hx
    exact absurd (hz'.2.symm.trans hd.2) (by decide)

/-! ## The return address and `unwrap_failed` -/

/-- Each directive of the host is below `2 ^ 31`. -/
private theorem addr_low (j : Nat) : (Host.addrOf j).toBitVec.toNat < 2 ^ 31 := by
  have e : Host.addrOf j = Int64.ofNat (bytes ((placeProg codes callLabels ++ lib2).take j)) := seq_addr (hb := lib_lt (Nat.le_trans (joined_bytes codes) Place.All.size_ok) Place.All.few_ok lib2_size) j
  have h1 := bytes_take (placeProg codes callLabels ++ lib2) j
  rw [bytes_append, place_bytes (Nat.le_trans (joined_bytes codes) Place.All.size_ok)] at h1
  have h0 : PlaceHost.dataAt = 0x1000000 := rfl
  have h2 := lib2_size
  have h3 := call_few
  rw [e, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
  omega

private theorem out_ne (j : Nat) : Int64.ofBitVec (BitVec.allOnes 64) ≠ Host.addrOf j := fun h ↦ by
  have := addr_low j
  rw [← h] at this
  exact absurd this (by decide)

private theorem drop_all {α : Type} {p : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = true) → l.dropWhile p = []
  | [], _ => rfl
  | x :: l, h => by
    rw [List.dropWhile_cons_of_pos (h x List.mem_cons_self)]
    exact drop_all fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

private theorem out_none : Host.exe.directivesAtAddress (Int64.ofBitVec (BitVec.allOnes 64)) = [] := by
  unfold Kraken.Executable.directivesAtAddress
  dsimp only
  rw [drop_all fun x hx ↦ ?_]
  · rfl
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
  rw [Kraken.Executable.getElem?_withAddresses_eq] at hj
  obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp hj
  exact decide_eq_true fun h ↦ out_ne j h.symm

/-- **The state's return address** is outside the program. -/
theorem state_ret : retOf mK = Int64.ofBitVec (BitVec.allOnes 64) := by
  have hb : ∀ i < 8, some (0xFF : UInt8) = some (UInt8.ofNat ((BitVec.allOnes 64).toNat / 256 ^ i)) := by decide
  refine retOf_word (x := BitVec.allOnes 64) (wordAt_of_digits (BitVec.isLt _) fun i hi ↦ ?_)
  rw [mK_dmem, mK_rsp]
  exact (badMem_ret (ProverAsm.Runtime.inRange_add hi)).trans (hb i hi)

/-- **`RandomStateSpec` is false on this host**, with no premise. -/
theorem randomStateSpec_false {B S : Nat} (h : 848 ≤ S) (h' : S ≤ 130160) : ¬ RandomStateSpec (wrt B) S (InRegions (startWrites tbP)) tbP := by
  obtain ⟨_, hp⟩ := placed2 (f := Place.Isa1.fRandomRandomState) (by unfold functions; simp [Place.Isa1.fns])
  obtain ⟨_, hl⟩ := placed2 (f := Place.Isa1.fLinuxHashmapRandomKeys) (by unfold functions; simp [Place.Isa1.fns])
  obtain ⟨_, hn⟩ := placed2 (f := Place.Isa1.fErrorError) (by unfold functions; simp [Place.Isa1.fns])
  obtain ⟨_, hd⟩ := placed2 (f := Place.Runtime1.fDeviceInit) (by unfold functions; simp [Place.Runtime1.fns])
  obtain ⟨_, ho⟩ := placed2 (f := Place.Isa1.fOnceCall) (by unfold functions; simp [Place.Isa1.fns])
  obtain ⟨_, hu⟩ := placed2 (f := Place.Isa1.fResultUnwrapFailed) (by unfold functions; simp [Place.Isa1.fns])
  obtain ⟨_, hq⟩ := panic_in
  obtain ⟨_, l1⟩ := libc_in
  obtain ⟨_, l2⟩ := memcpy_in
  obtain ⟨_, l3⟩ := memset_in
  have C := cContracts (B := B) (S := 0) l1 Place.All.lib_flags l2 l3
  have t1 := C.tls
  have t2 := C.plt
  obtain ⟨h1, h2, h3, h4, h5⟩ := state_pre (B := B) h'
  refine ProverX64V3Clmul.Shim.StartK.not_randomStateSpec (fun _ h ↦ False.elim h) hp hl hn hd ho t1 t2 (by omega) h h1 h2 h3 h4 h5 rfl ?_ ?_ <;> rw [state_ret]
  · exact fun st hb hs ↦ unwrap_never hu hq (fun i _ ↦ out_ne _) (out_ne _) (fun h ↦ False.elim h) hb hs
  · refine fun st hb hs ↦ never (J := fun s ↦ s.pc = Int64.ofBitVec (BitVec.allOnes 64)) (fun s hs P hP ↦ ⟨s, hs, out_stays (by rw [hs]; exact out_none) (hP.resolve_left fun h ↦ False.elim h.1).2⟩) (fun s hs e ↦ ?_) hb hs
    exact out_ne _ ((hs.symm.trans e).trans (hu.label (j := 0) (l := unwrapFailedLabel) (by decide +kernel)))

/-- **At the stack of `start`'s call** in the first call of `Witness/FirstEntry.lean`. -/
theorem randomStateSpec_false_start {k B : Nat} : ¬ RandomStateSpec (b3 k B).rt ((b3 k B).S - ProverX64V3Clmul.Shim.StartK.fsz) (InRegions (startWrites tbP)) tbP :=
  randomStateSpec_false (show 848 ≤ 130160 - 976 by decide) (show 130160 - 976 ≤ 130160 by decide)

end

#guard_axioms state_pre
#guard_axioms randomStateSpec_false
#guard_axioms randomStateSpec_false_start

end ProverAsm.Witness.KeysFalse
