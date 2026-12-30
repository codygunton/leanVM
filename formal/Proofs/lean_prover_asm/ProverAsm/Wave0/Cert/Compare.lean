import ProverAsm.Wave0.Cert.Final
import Lean.Data.Json

/-!
# The literals and the file (an execution, no proof)

The array that `imgTree` and `imgSize` denote is compared with the file's bytes, `lay0` with the layout file of the
checker's own accepted run, and both files' sha256 are printed.
-/

namespace Wave0.Cert

open Lean NativeRustc.ElfWitness NativeRustcX64.BinaryBridge

def dir : System.FilePath := "/home/devops/prover-fv/scratch/w0-p02-image/out"

run_cmd Lean.Elab.Command.liftTermElabM do
  for f in ["wave0.elf", "layout.json"] do
    logInfo m!"{(← IO.Process.run { cmd := "sha256sum", args := #[(dir / f).toString] }).trimAscii}"
  let bs ← IO.FS.readBinFile (dir / "wave0.elf")
  let same := decide (bs.size = imgSize) && (List.range bs.size).all fun i => bs.get! i == imgByte imgTree i
  unless same do throwError "the literals are not the file's bytes"
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "layout.json")))
  let nats (k : String) : Except String (List Nat) := do fromJson? (← j.getObjVal? k)
  let sizes : List (List Nat) ← IO.ofExcept (do fromJson? (← j.getObjVal? "instrSizes"))
  let got ← IO.ofExcept (do (← (← j.getObjVal? "gotAddrs").getArr?).toList.mapM fun p => do
    pure ((← (← p.getArrVal? 0).getStr?), (← fromJson? (← p.getArrVal? 1) : Nat)))
  let ok ← IO.ofExcept (do pure ((← nats "codeAddrs") == lay0.codeAddrs && sizes == lay0.instrSizes &&
    (← nats "rodataAddrs") == lay0.rodataAddrs && got == lay0.gotAddrs && (← nats "relroAddrs") == lay0.relroAddrs &&
    (← nats "dataAddrs") == lay0.dataAddrs && lay0.rodataFold))
  unless ok do throwError "the literals are not the layout file's"
  logInfo m!"the {bs.size} bytes of imgTree are wave0.elf's; lay0 is layout.json's"

end Wave0.Cert
