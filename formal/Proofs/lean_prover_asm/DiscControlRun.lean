import ProverAsm.Wave0.Cert.Image
import ProverAsm.Wave0.Host

/-! EXECUTION, no proof: the trusted check on `wave0.elf` with `lay0`, and with one address of `lay0` changed. -/

namespace Wave0.Disc

open Lean NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open Wave0.Cert Wave0.Host

run_cmd Lean.Elab.Command.liftTermElabM do
  let bs ← IO.FS.readBinFile "/home/devops/prover-fv/scratch/w0-p02-image/out/wave0.elf"
  match verifyX64Elf pinnedSpec bs lay0 with
  | .ok _ => logInfo "lay0: accepted"
  | .error e => throwError "lay0: rejected: {e}"
  let bad := { lay0 with codeAddrs := lay0.codeAddrs.modify 0 (· + 1) }
  if bad = lay0 then throwError "the control changes nothing"
  match verifyX64Elf pinnedSpec bs bad with
  | .ok _ => throwError "changed address: ACCEPTED"
  | .error e => logInfo m!"changed address: rejected: {e}"

end Wave0.Disc
