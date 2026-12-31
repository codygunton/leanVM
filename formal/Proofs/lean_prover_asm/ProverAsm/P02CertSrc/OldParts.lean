module

public import ProverAsm.P02CertSrc.OldGot
import ProverAsm.Heavy

/-!
# The old checker's four clauses: what follows from what

- `verify_of_search`, `ext_of_verify`, `got_of_verify`, `structural_of_verify`: the old search ends with the old verifier, and the verifier runs the check of the edges to outside functions (`checkExtTargets`) and that of the
  import slots. So **the search alone gives the other three clauses** of the frozen `P02`.
- From `LinkedFileFacts`, without the search: the import slots whole (`got_of_facts`, `OldGot.lean`), and of the verifier its test of the file's header (`header_of_facts`), of the first page (`imageBase_of_facts`) and of the functions' alignment
  (`align_of_facts`).
- **Not proved from `LinkedFileFacts`:** the rest of the verifier (structure of the old layout, thread-local windows, tables, relocated tables, statics, relative words, code) and the edges. For the edges three facts are missing: that every name in a call, a jump or a `lea` is
  in the old label table or in `proverExtern`; that only one instruction of the whole code segment jumps through the slot of `_Unwind_Resume`; and that the decoder gives the same on a piece of the code as on the whole function, for the functions with a relaxed thread-local access.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime.X64

private theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

public section

variable {spec : OldElf.X64ElfSpec} {lay : OldElf.X64ElfLayout} {bs : ByteArray}

/-- **What the old search returns, the old verifier accepts.** -/
theorem verify_of_search {hints : List (String × Nat)} {fold : Bool} (h : OldElf.checkLinkedElfX64 spec bs hints fold = .ok lay) : OldElf.verifyX64Elf spec bs lay = .ok () := by
  unfold OldElf.checkLinkedElfX64 at h
  obtain ⟨l, -, h⟩ := bind_ok h
  dsimp only at h
  obtain ⟨⟨⟩, hv, h⟩ := bind_ok h
  obtain rfl := Except.ok.inj h
  exact hv

theorem structural_of_verify (h : OldElf.verifyX64Elf spec bs lay = .ok ()) : lay.structuralOkExt spec [] = true := by
  rw [OldElf.X64ElfLayout.structuralOkExt_nil]
  unfold OldElf.verifyX64Elf at h
  cases hs : lay.structuralOk spec with
  | true => rfl
  | false => simp [hs] at h

/-- The part of the verifier that reads the file's bytes. -/
theorem bytes_of_verify (h : OldElf.verifyX64Elf spec bs lay = .ok ()) : OldElf.verifyX64ElfBytes spec bs lay = .ok () := by
  have hs := structural_of_verify h
  rw [OldElf.X64ElfLayout.structuralOkExt_nil] at hs
  unfold OldElf.verifyX64Elf at h
  rw [hs] at h
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
  iterate 7 obtain ⟨-, -, h⟩ := bind_ok h
  exact h

/-- **An accepted file has the edges to the outside functions right**, when the specification asks for them. -/
theorem ext_of_verify (h : OldElf.verifyX64Elf spec bs lay = .ok ()) (hc : spec.checkExtTargets = true) : OldElf.x64ExtEdgesOk spec bs lay = true := by
  have h := bytes_of_verify h
  unfold OldElf.verifyX64ElfBytes at h
  obtain ⟨f, hf, h⟩ := bind_ok h
  obtain ⟨-, -, h⟩ := bind_ok h
  obtain ⟨p, -, h⟩ := bind_ok h
  dsimp only at h
  obtain ⟨-, -, h⟩ := bind_ok h
  rw [hc] at h
  simp only [ite_true] at h
  obtain ⟨⟨⟩, he, -⟩ := bind_ok h
  unfold OldElf.x64ExtEdgesOk
  rw [hf]
  show (match OldElf.x64ExtEdgesCheck spec f lay with | .ok () => true | .error _ => false) = true
  rw [he]

variable {fs : List FnAt} {ts : List TabAt} {Xs : List (FlatSec Instr ConstExpr)} {k top : Nat} {f : File}

/-- **The old check of the file's header**: the machine, the load segments apart, the stack not executable; the specification hides no symbol. -/
theorem header_of_facts (F : LinkedFileFacts bs fs ts Xs k top) (hf : NativeRustc.Binary.Elf64.parse bs = .ok f) : OldElf.x64HeaderCheck OldElf.proverX64ElfSpec f = .ok () := by
  obtain ⟨g, hg, h1, h2⟩ := F.parse
  obtain rfl : f = g := Except.ok.inj (hf.symm.trans hg)
  have h := F.tables
  unfold verifyX64Elf at h
  split at h
  · cases h
  unfold verifyX64ElfBytes at h
  obtain ⟨g, hg, h⟩ := bind_ok h
  obtain rfl : f = g := Except.ok.inj (hf.symm.trans hg)
  have h3 : f.loadSegmentsDisjoint = true := by
    cases e : f.loadSegmentsDisjoint with
    | true => rfl
    | false => simp [h1, e, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  unfold OldElf.x64HeaderCheck
  have h4 : OldElf.proverX64ElfSpec.hiddenSyms = [] := by rw [OldElf.proverX64ElfSpec]
  simp only [h1, h2, h3, h4, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure]
  rfl

/-- **The old check of the first page**: the first `PT_LOAD` maps the file's header at the address 0. -/
theorem imageBase_of_facts (F : LinkedFileFacts bs fs ts Xs k top) : OldElf.x64ImageBaseCheck OldElf.proverX64ElfSpec bs = .ok () := by
  obtain ⟨f, hf, -⟩ := F.parse
  have h := (F.header f hf).1
  have h' : OldElf.x64HeaderAtZero f = true := by
    unfold headerAtZero at h
    unfold OldElf.x64HeaderAtZero
    cases e : f.phdrs.find? (·.pType == PT_LOAD) with
    | none => rw [e] at h; cases h
    | some p =>
      rw [e] at h
      simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  have h0 : OldElf.proverX64ElfSpec.headerAtZero = true := by rw [OldElf.proverX64ElfSpec]
  unfold OldElf.x64ImageBaseCheck
  rw [h0, hf]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rw [h']
  rfl

/-- **Every function is at a multiple of 16**, as the old check of a function asks. -/
theorem align_of_facts (F : LinkedFileFacts bs fs ts Xs k top) (order : List Label) : ∀ a ∈ (layOld fs ts Xs order).codeAddrs, a % functionAlign = 0 := by
  obtain ⟨f, hf, -⟩ := F.parse
  exact (F.header f hf).2

end

#guard_axioms verify_of_search
#guard_axioms structural_of_verify
#guard_axioms ext_of_verify
#guard_axioms header_of_facts
#guard_axioms imageBase_of_facts
#guard_axioms align_of_facts

end ProverAsm.P02CertSrc
