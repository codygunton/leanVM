import Bridge.ProverAsm.Statement.Tables
import ProverX64V3Clmul.Execute.ExecOnce.Contract
import ProverX64V3Clmul.Execute.SegWalk.PlaceValueTables

/-!
# The table lists the proofs state outside the statement

`lake env lean --run cli/DumpProofTables.lean`, from `Proofs/lean_prover_asm` after building the modules it imports:
the read-only table lists that `rodata-contracts.json` names and that live in the proofs, not in the statement
(`dump-tables` prints those, `cli/DumpTables.lean`), in `dump-tables`' format (the list's name, the label,
`tableAlign` of the label, the byte count and the bytes in hex, tab-separated). `rodata.sh` joins this output to
`dump-tables`'. A run, not an executable: the proofs' modules are read from their `.olean` files, not compiled.
-/

open ProverAsm.Statement

def hexByte (b : UInt8) : String :=
  let d := Nat.toDigits 16 b.toNat
  String.ofList (if d.length < 2 then '0' :: d else d)

def dump (name : String) (ts : List (Label × List UInt8)) : IO Unit :=
  for t in ts do
    IO.println s!"{name}\t{t.1}\t{tableAlign t.1}\t{t.2.length}\t{String.join (t.2.map hexByte)}"

def main : IO UInt32 := do
  dump "runRoData" ProverX64V3Clmul.Execute.ExecOnce.runRoData
  dump "placeValueTables" ProverX64V3Clmul.Execute.SegWalk.placeValueTables
  return 0
