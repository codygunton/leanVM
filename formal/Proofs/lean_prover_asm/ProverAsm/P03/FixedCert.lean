import ProverAsm.P03.Cert
import ProverAsm.P03.Fixed
import ProverAsm.P03.Refuted
import ProverAsm.P02Cert.Fixed

/-!
# `P03Fixed` for the linked test file, from a recording

`fixed_of_recording`: the tests of a recording (`RecOk`, by evaluation) and the premise that the process was as it says (`Shows`) give `P03Fixed`. `slot_refused`, `code_refused`: a process as a recording with another slot, or with another byte of the code, is refused by the text itself.
-/

set_option maxRecDepth 100000

namespace ProverAsm.P03.Cert

open NativeRustc.ElfWitness NativeRustc.Binary.Elf64 NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Contract.Prove.EntryImage Wave.L

theorem fixed_of_recording {bs : ByteArray} (hb : bs = img S.C.t S.C.n) {k top : Nat} {calls : P02CertSrc.Frozen.Entry → P02CertSrc.Frozen.CallSite} {hX : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true}
    (h : P02CertSrc.P02Fixed bs fs ts Xs k top calls hX) (e : P02CertSrc.Frozen.Entry) {r : Rec} (hk : r.below = k)
    (hr : RecOk S.C S.ph lk proveImageAll loaderNames r (entryAt (entryOf e)) (calls e).pc k top) {run : EntryRun} (hs : Shows r file run) :
    P03Fixed bs fs ts Xs k top calls hX e run where
  file := h
  process f hf lib hL := by
    obtain rfl : f = file := Except.ok.inj (hf.symm.trans (parse_file hb))
    subst hk
    exact (loaded hb hL hr hs).2

/-- The facts of the file in it are shown: this is `fixed_of_recording` at `P02Fixed` of the linked test file. -/
theorem fixed {bs : ByteArray} (hb : bs = img S.C.t S.C.n) (e : P02CertSrc.Frozen.Entry) {r : Rec} (hk : r.below = 160)
    (hr : RecOk S.C S.ph lk proveImageAll loaderNames r (entryAt (entryOf e)) (_root_.Cert.callsFrozen e).pc 160 1732008) {run : EntryRun} (hs : Shows r file run) :
    P03Fixed bs fs ts Xs 160 1732008 _root_.Cert.callsFrozen (_root_.Cert.linked_file hb).layout.1 e run :=
  fixed_of_recording hb (_root_.Cert.p02_fixed hb) e hk hr hs

/-! ## Refused recordings -/

section
variable {bs : ByteArray} {k top : Nat} {calls : P02CertSrc.Frozen.Entry → P02CertSrc.Frozen.CallSite} {hX : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true} {e : P02CertSrc.Frozen.Entry} {r : Rec} {run : EntryRun}

/-- A process that has not loaded the file, with no model library. -/
theorem not_fixed (hb : bs = img S.C.t S.C.n) (h : ∀ hL : (layOf fs ts).structuralOkExt (specOf fs ts) (Xs ++ []) = true, ¬ P03C (entryOf e) file fs ts Xs [] hL run (calls e).pc k k top) :
    ¬ P03Fixed bs fs ts Xs k top calls hX e run := fun H ↦
  have hL : (layOf fs ts).structuralOkExt (specOf fs ts) (Xs ++ []) = true := by rw [List.append_nil]; exact hX
  h hL (H.process file (parse_file hb) [] hL)

/-- The slot of `l` is at `a`, and the recording has the word `w` there, which is not the address that `l` is bound to. -/
noncomputable def slotOff (r : Rec) (l : Label) (a w : Nat) : Bool :=
  Nat.beq (a % 8) 0 && (loadPh S.ph).any (inSeg a (a + 8)) && r.words.get a == some w && Nat.blt w (2 ^ 64) && lk (labelKey (gotLabel l)) == some a &&
    bindsOk r && !Nat.beq w ((r.bound (labelKey l)).getD 0)

theorem slot_refused (hb : bs = img S.C.t S.C.n) (hs : Shows r file run) {l : Label} {a w : Nat} (hl : l ∈ loaderNames) (h : slotOff r l a w = true) :
    ¬ P03Fixed bs fs ts Xs k top calls hX e run := by
  unfold slotOff at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine not_fixed hb fun hL ↦ P03.slot_refuted hs hl (Nat.eq_of_beq_eq_true h1) (by rw [file_phdrs]; exact h2) h3 (Nat.le_of_ble_eq_true h4) ((_root_.Cert.address _).trans h5) ?_
  rw [bound_eq hs h6]
  exact fun e ↦ by rw [e, Nat.beq_refl] at h7; cases h7

/-- A function begins at `a`. -/
noncomputable def fnAt (a : Nat) : Bool := fs.any fun g ↦ Nat.beq g.2.1 a && P02CertSrc.hasCode (fnSec g) && Nat.blt 0 (fnSec g).byteLen

/-- The recorded byte at `a` is not the file's. -/
noncomputable def codeOff (r : Rec) (a : Nat) : Bool :=
  match r.words.get (a / 8 * 8) with
  | some v => (loadPh S.ph).all fun p ↦ !(Nat.ble p.pVaddr a && Nat.blt a (p.pVaddr + p.pFilesz)) || imgByte S.C.t (p.pOffset + (a - p.pVaddr)) != wordByte v (a % 8)
  | none => false

theorem code_refused (hb : bs = img S.C.t S.C.n) (hs : Shows r file run) {a : Nat} (h1 : fnAt a = true) (h2 : codeOff r a = true) :
    ¬ P03Fixed bs fs ts Xs k top calls hX e run := by
  obtain ⟨g, hg, h1⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true] at h1
  obtain ⟨⟨h1, hc⟩, hl⟩ := h1
  have ha : (fnSec g).vaddr + 0 = a := Nat.eq_of_beq_eq_true h1
  refine not_fixed hb fun hL ↦ P03.code_refuted hs (List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩)) hc (Nat.le_of_ble_eq_true hl) fun p hp q1 q2 ↦ ?_
  rw [ha] at q1 q2 ⊢
  have hph : file.loadSegments = loadPh S.ph := by unfold File.loadSegments loadPh; rw [file_phdrs]
  refine ⟨(seg_bounds file_tab (by rw [hph]; exact S.relocs_ok) hp).1, ?_⟩
  unfold codeOff at h2
  unfold Rec.byte
  rw [show p.pVaddr + (a - p.pVaddr) = a by omega]
  cases hw : r.words.get (a / 8 * 8) with
  | none => rw [hw] at h2; cases h2
  | some v =>
    rw [hw] at h2
    have h3 := List.all_eq_true.mp h2 p (hph ▸ hp)
    rw [Nat.ble_eq_true_of_le q1, show Nat.blt a (p.pVaddr + p.pFilesz) = true from Nat.ble_eq_true_of_le q2, Bool.and_self, Bool.not_true, Bool.false_or, bne_iff_ne] at h3
    dsimp only
    rw [file_tab.bytes]
    unfold img
    intro e
    rw [Array.getElem?_ofFn] at e
    split at e
    · exact h3 (Option.some.inj e)
    · cases e

end

#guard_axioms slot_refused
#guard_axioms code_refused
#guard_axioms fixed_of_recording
#guard_axioms fixed

end ProverAsm.P03.Cert
