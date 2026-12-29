import ProverAsm.Wave0.Cert.Final
import ProverAsm.Wave0.Cert.P02Proposed

/-!
# The one retained root: the proposed P.02 for the image (held)

`p02P0`: the image, the layout and the two calls satisfy the PROPOSED P.02 for every external runtime with
`structuralOkExt`. The frozen P.02 follows if the checker's search returns this layout (`Proposed.P02_iff`); that is not
proved here.
-/

namespace Wave0.Cert

open NativeRustc NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host Wave0.LoadBind Wave0.Instance Wave0.Join W0P02

theorem p02P0 {X : List (FlatSec Instr ConstExpr)}
    {hX : lay0.structuralOkExt pinnedSpec X = true} : Proposed.P02P wave0 lay0 calls0 X hX :=
  Proposed.p02P_of_checks rfl verify0 p02Check0 hX

#print axioms p02P0

end Wave0.Cert
