import ProverAsm.P02Cert.Closed
import ProverAsm.P02Cert.CodeAll
import ProverAsm.Runtime.X64.StructGap
import ProverAsm.P03.End

/-!
# The linked test file in a process, from its certificate

`fileCert`: the certificate `ProverAsm.P02Cert` gives `FileCert`. `loaded`: **the text of P.03 for the linked test file**, from three named groups of
premises: that the parsed file has the numbers of the certificate (`FileTab`, the parser's part), the tests of a recording (`RecOk`, by evaluation) and
that the process was as the recording says (`Shows`). There is no recording of this file: these theorems hold for each that passes the tests.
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

/-- **The certificate of the linked test file**, for a parsed file that has its numbers. -/
theorem fileCert {f : File} (h : FileTab f S.C) (hp : f.phdrs = S.ph) : FileCert f S.C S.ph lk fs ts Xs where
  tab := h
  phdrs := hp
  relocs := S.relocs_ok
  address := _root_.Cert.address
  code := Code.code_all h _root_.Cert.address
  cut := _root_.Cert.cut
  prove := (_root_.Cert.file h hp).1
  exec := (_root_.Cert.file h hp).2.1
  held := by rw [List.all_append, held_prove, held_exec]; rfl
  tables := tables_ok
  aligned := aligned_ok

/-- The layout with the sections `lib` of a model library in a gap of it. -/
theorem layout_lib {S' A' : KTree} {lib : List (FlatSec Instr ConstExpr)} {lo hi : Nat} (h : gapOk S A S' A' lib 282551 lo hi = true) :
    (layOf fs ts).structuralOkExt (specOf fs ts) (Xs ++ lib) = true :=
  structural_gap _root_.Cert.whole.1 _root_.Cert.whole.2 h

/-- **A recorded process has loaded the linked test file.** -/
theorem loaded {f : File} (h : FileTab f S.C) (hp : f.phdrs = S.ph) {lib : List (FlatSec Instr ConstExpr)}
    (hX : (layOf fs ts).structuralOkExt (specOf fs ts) (Xs ++ lib) = true) {e : Entry} {r : Rec} {run : EntryRun} {site size top : Nat}
    (hr : RecOk S.C S.ph lk proveImageAll loaderNames r (entryAt e) site size top) (hs : Shows r f run) :
    P03C e f fs ts Xs lib hX run site r.below size top :=
  loaded_of_recording (fileCert h hp) hX (entry_ok e) hr hs

#guard_axioms fileCert
#guard_axioms layout_lib
#guard_axioms loaded

end ProverAsm.P03.Cert
