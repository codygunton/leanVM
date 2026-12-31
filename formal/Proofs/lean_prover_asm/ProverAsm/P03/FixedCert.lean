import ProverAsm.P03.Cert
import ProverAsm.P03.Fixed
import ProverAsm.P02Cert.Fixed

/-!
# `P03Fixed` for the linked test file, from a recording

`fixed_of_recording`: the tests of a recording (`RecOk`, by evaluation) and the premise that the process was as it says (`Shows`) give `P03Fixed`. **There is no recording of this file yet**, so the text is shown for no process.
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

#guard_axioms fixed_of_recording
#guard_axioms fixed

end ProverAsm.P03.Cert
