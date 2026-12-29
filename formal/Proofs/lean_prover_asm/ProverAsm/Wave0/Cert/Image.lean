import ProverAsm.Wave0.Cert.Bytes
import ProverAsm.Wave0.Cert.Gen.Img0
import ProverAsm.Wave0.Cert.Gen.Img1
import ProverAsm.Wave0.Cert.Gen.Img2
import ProverAsm.Wave0.Cert.Gen.Img3
import ProverAsm.Wave0.Cert.Gen.Img4
import ProverAsm.Wave0.Cert.Gen.Img5
import ProverAsm.Wave0.Cert.Gen.Img6
import ProverAsm.Wave0.Cert.Gen.Img7
import ProverAsm.Wave0.Cert.Gen.Layout

/-!
# `wave0.elf` and its layout as kernel terms

The literals are `gen.py`'s (`Gen/Img*.lean`, `Gen/Layout.lean`). That the array they denote is the file is an execution of
its own (`x/Compare.lean`); no theorem says it.
-/

namespace Wave0.Cert

open NativeRustc.ElfWitness NativeRustcX64.BinaryBridge

/-- The blocks of 1,024 bytes, by the low bits of their number. -/
def imgTree : NatTree :=
  .node (.node (.node imgT0 imgT4) (.node imgT2 imgT6)) (.node (.node imgT1 imgT5) (.node imgT3 imgT7))

/-- The bytes of `wave0.elf`. -/
noncomputable def wave0 : ByteArray := img imgTree imgSize

/-- Its layout. -/
def lay0 : X64ElfLayout where
  codeAddrs := code0
  instrSizes := sizes0
  rodataAddrs := rodata0
  gotAddrs := got0
  relroAddrs := relro0
  dataAddrs := data0
  dtpoffAddrs := dtpoff0
  rodataFold := true

end Wave0.Cert
