import ProverAsm.P02Cert.End
import ProverAsm.Runtime.X64.StructGap
import ProverAsm.P03.End

/-!
# The linked test file in a process, from its certificate

`file` is the parser's result for the bytes of the certificate's tree. `parse_file`: a file with these bytes (`hb`, the certificate's one premise) parses to
it. `loaded`: **the text of P.03 for the linked test file**, from `hb`, the tests of a recording (`RecOk`, by evaluation) and the premise that the process
was as the recording says (`Shows`). There is no recording of this file: the theorem holds for each that passes the tests.
-/

set_option maxRecDepth 100000

namespace ProverAsm.P03.Cert

open NativeRustc.ElfWitness NativeRustc.Binary.Elf64 NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce Wave.L

theorem held_prove : (roRg proveImageAll).all (heldOk S.C S.ph lk) = true := by
  decide +kernel

theorem held_exec : (roRg execOnly).all (heldOk S.C S.ph lk) = true := by
  decide +kernel

theorem tables_ok : ts.all (tableOk S.ph) = true := by
  decide +kernel

theorem aligned_ok : alignedOk lk = true := by
  decide +kernel

/-- The addresses of the two entries. -/
def entryAt : Entry → Nat
  | .prove => 0x1c110
  | .execute => 0x1b9c0

theorem entry_ok : ∀ e : Entry, lk (labelKey e.label) = some (entryAt e)
  | .prove => by decide +kernel
  | .execute => by decide +kernel

/-- **The linked test file**, as the parser gives it for the bytes of the tree. -/
noncomputable def file : File := Classical.choose S.whole

theorem file_tab : FileTab file S.C := (Classical.choose_spec S.whole).2.1.toFileTab

theorem file_phdrs : file.phdrs = S.ph := (Classical.choose_spec S.whole).2.2.1.trans S.ph_eq.symm

/-- The bytes of the tree parse to `file`. -/
theorem parse_file {bs : ByteArray} (hb : bs = img S.C.t S.C.n) : NativeRustc.Binary.Elf64.parse bs = .ok file :=
  hb ▸ (Classical.choose_spec S.whole).1

/-- **The certificate of the linked test file.** -/
theorem fileCert : FileCert file S.C S.ph lk fs ts Xs where
  tab := file_tab
  phdrs := file_phdrs
  relocs := S.relocs_ok
  address := _root_.Cert.address
  code := Code.code_all file_tab _root_.Cert.address
  cut := _root_.Cert.cut
  prove := (_root_.Cert.file file_tab file_phdrs).1
  exec := (_root_.Cert.file file_tab file_phdrs).2.1
  held := by rw [List.all_append, held_prove, held_exec]; rfl
  tables := tables_ok
  aligned := aligned_ok

/-- The layout with the sections `lib` of a model library in a gap of it. `n` is the number of the layout's directives. -/
theorem layout_lib : ∃ n, ∀ {S' A' : KTree} {lib : List (FlatSec Instr ConstExpr)} {lo hi : Nat}, gapOk S A S' A' lib n lo hi = true →
    (layOf fs ts).structuralOkExt (specOf fs ts) (Xs ++ lib) = true :=
  ⟨_, fun h ↦ structural_gap _root_.Cert.whole.1 _root_.Cert.whole.2 h⟩

/-- **A recorded process has loaded the linked test file.** `hb`: the bytes `bs` are those of the certificate's tree. `hr`: the tests of the recording, by
evaluation. `hs`: the process was as the recording says. -/
theorem loaded {bs : ByteArray} (hb : bs = img S.C.t S.C.n) {lib : List (FlatSec Instr ConstExpr)}
    (hX : (layOf fs ts).structuralOkExt (specOf fs ts) (Xs ++ lib) = true) {e : Entry} {r : Rec} {run : EntryRun} {site size top : Nat}
    (hr : RecOk S.C S.ph lk proveImageAll loaderNames r (entryAt e) site size top) (hs : Shows r file run) :
    NativeRustc.Binary.Elf64.parse bs = .ok file ∧ P03C e file fs ts Xs lib hX run site r.below size top :=
  ⟨parse_file hb, loaded_of_recording fileCert hX (entry_ok e) hr hs⟩

#guard_axioms parse_file
#guard_axioms fileCert
#guard_axioms layout_lib
#guard_axioms loaded

end ProverAsm.P03.Cert
