import ProverAsm.Wave0.Cert.Parts
import ProverAsm.Wave0.Cert.Gen.Scan

/-!
# The one stub, of `_Unwind_Resume` (depends on the pinned lists)
-/

namespace Wave0.Cert

noncomputable section

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host W0P02

-- Closed for the elaborator, which shall not evaluate the image or the literals. The kernel is not affected.
attribute [local irreducible] imgTree wave0 r0 st0 dy0 sy0 dy0K rl0 rt0 labels0 ext0 roLit gotLit relLit daLit dtLit pltLit
  codeLit runLit code0 sizes0 rodata0 got0 relro0 data0 dtpoff0 P.scanRipJmpsAux P.decodeX64Instr

/-- The `k` bytes at `a` are at a file offset with property `q`, in an executable segment that is not writable. -/
def rxK (q : Nat → Bool) (ph : List Phdr) (n a k : Nat) : Bool :=
  match placeOf ph n a k with
  | some (o, f) => q o && ((f &&& PF_X) != 0 && (f &&& PF_W) == 0)
  | none => false

/-! ## The linkage stub -/

theorem plt_rx {spec : X64ElfSpec} {elf : File} {t : NatTree} {n B : Nat} (h : Img elf t n B) {ks : List SymK}
    (hk : elf.dynsym.map symK = ks) {sym : Label} (hs : spec.pltSyms = [sym]) {sl st : Nat}
    (hl : loaderOk elf ks (labelKey sym) sl = true) {p : Phdr} (he : elf.execSegments = [p])
    (hj : P.scanRipJmpsAux (win t 0 n) p.pOffset p.pVaddr sl (p.pFilesz - 5) 0 [] = [st])
    (hf : rxK (fun _ => true) elf.phdrs n st 6 = true) (hr : freeOf elf.relas B st 6 = true) :
    x64PltTable spec elf = .ok [(x64PltLabel sym, st)] := by
  refine plt_of h hk hs hl he hj ?_ hr
  unfold rxK at hf
  cases e : placeOf elf.phdrs n st 6 with
  | none => rw [e] at hf; cases hf
  | some q => rw [e] at hf; exact hf

noncomputable def exPh : Phdr := (elf0.phdrs.filter fun p => p.pType == PT_LOAD && (p.pFlags &&& PF_X) != 0).headD ⟨0, 0, 0, 0, 0, 0⟩

#kernel_eq ex_one : elf0.execSegments = [exPh]
#kernel_true ex_nums : Nat.beq exPh.pOffset 0xb000 && Nat.beq exPh.pVaddr 0xb000 && Nat.beq (exPh.pFilesz - 5) scanTotal
#kernel_eq plt_syms : pinnedSpec.pltSyms = ["_Unwind_Resume"]
#kernel_true plt_slot : loaderOk elf0 dy0K (labelKey "_Unwind_Resume") unwSlot
#kernel_true plt_seg : rxK (fun _ => true) elf0.phdrs imgSize unwStub 6
#kernel_true plt_free : freeOf elf0.relas B0 unwStub 6

theorem plt_scan : P.scanRipJmpsAux (win imgTree 0 imgSize) exPh.pOffset exPh.pVaddr unwSlot (exPh.pFilesz - 5) 0 [] =
    [unwStub] := by
  have h := and_split ex_nums
  have h' := and_split h.1
  rw [Nat.eq_of_beq_eq_true h'.1, Nat.eq_of_beq_eq_true h'.2, Nat.eq_of_beq_eq_true h.2]
  exact scan_all

theorem plt0_def : [(x64PltLabel "_Unwind_Resume", unwStub)] = plt0 := rfl

theorem plt0Ok : x64PltTable pinnedSpec elf0 = .ok plt0 :=
  (plt_rx (sl := unwSlot) (st := unwStub) img0 dyn0_key plt_syms plt_slot ex_one plt_scan plt_seg plt_free).trans
    (congrArg Except.ok plt0_def)

#print axioms plt0Ok

end

end Wave0.Cert
