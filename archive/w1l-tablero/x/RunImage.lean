import Elf.X64.SharedTables
import Bridge.ProverAsm.StatementX64.Functions
import Bridge.ProverAsm.StatementX64.FunctionsMore
import Bridge.ProverAsm.StatementX64.Rodata
import Lean.Data.Json

/-! EXECUTION, no proof: the checker with the table rule on the pinned image, at the addresses and sizes of the held layout. -/

open Lean NativeRustcX64 NativeRustcX64.BinaryBridge NativeRustc.Binary.X64 NativeRustc.Binary.Elf64
open ProverAsm.Statement.X64 NativeRustc.ElfWitness

namespace TableRule

def dir : System.FilePath := "/home/devops/prover-fv/scratch/w0-p02-image/out"
def ld (e : ConstExpr) : Bool := match e with
  | .label l | .sub (.label l) .after_current_instruction => l.endsWith "@TLSLD"
  | _ => false
def pairs (p : _root_.Program) : Nat := (p.filter fun
  | .instr (.regular _ _ (.lea _ a)) => ld a.disp
  | _ => false).length

def relaxed : List UInt8 := [0x66, 0x66, 0x66, 0x64, 0x48, 0x8B, 0x04, 0x25, 0, 0, 0, 0]
def kept : List UInt8 := [0x48, 0x8D, 0x3D, 0, 0, 0, 0, 0xE8, 0, 0, 0, 0]

/-- The image with the unrelaxed twelve bytes at each relaxed pair (in memory only, a control). -/
def restore (bs : ByteArray) : Nat × ByteArray := Id.run do
  let mut out := bs; let mut n := 0
  for i in [0:bs.size - 12] do
    if bs.get! i == 0x66 && bs.get! (i + 3) == 0x64 && (List.range 12).all fun k => bs.get! (i + k) == relaxed[k]! then
      n := n + 1
      for k in [0:12] do out := out.set! (i + k) kept[k]!
  (n, out)

structure Row where
  name : String
  prog : _root_.Program
  va : Nat

run_cmd Lean.Elab.Command.liftTermElabM do
  for f in ["wave0.elf", "layout.json"] do
    logInfo m!"{(← IO.Process.run { cmd := "sha256sum", args := #[(dir / f).toString] }).trimAscii}"
  let bs ← IO.FS.readBinFile (dir / "wave0.elf")
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "layout.json")))
  let nats (k : String) : Except String (List Nat) := do fromJson? (← j.getObjVal? k)
  let szs : List (List Nat) ← IO.ofExcept (do fromJson? (← j.getObjVal? "instrSizes"))
  let ca ← IO.ofExcept (nats "codeAddrs")
  let ra ← IO.ofExcept (nats "rodataAddrs")
  let relro ← IO.ofExcept (nats "relroAddrs")
  let data ← IO.ofExcept (nats "dataAddrs")
  let gots : List (String × Nat) ← IO.ofExcept (do fromJson? (← j.getObjVal? "gotAddrs"))
  let ts := proverRodata ++ proverRelroLocals
  logInfo m!"functions {proverFunctions.length} at {ca.length}, tables {ts.length} at {ra.length}, GOT slots {gots.length}"
  let mk (fns : List (String × _root_.Program)) (share : Bool) (ts := ts) : X64ElfSpec :=
    { codeFns := fns, rodataSecs := ts, gotSyms := [], hiddenSyms := [], allowExt := fun _ => true, shareRodata := share }
  let lay : X64ElfLayout := { codeAddrs := ca, instrSizes := szs, rodataAddrs := ra, gotAddrs := gots }
  let show' : Except String Unit → String | .ok _ => "ACCEPTED" | .error e => s!"refused: {e}"
  -- the tables alone
  let tlay := { lay with codeAddrs := [], instrSizes := [] }
  logInfo m!"A. the tables and the GOT slots alone, the whole check on the file: flag off, {show' (verifyX64Elf (mk [] false) bs tlay)}; flag on, {show' (verifyX64Elf (mk [] true) bs tlay)}"
  -- one byte of one shared table changed
  let srt := (ts.zip ra).toArray.qsort (fun a b => a.2 < b.2)
  let i := ((List.range (srt.size - 1)).find? fun i => srt[i]!.2 + srt[i]!.1.2.length > srt[i + 1]!.2 && srt[i + 1]!.1.2.length > 0).getD 0
  let l := srt[i + 1]!.1.1
  let bad := ts.map fun t => if t.1 == l then (t.1, t.2.set 0 (t.2.headD 0 + 1)) else t
  logInfo m!"A. one byte of the shared table {l} changed: structuralOk {tlay.structuralOk (mk [] true bad)}"
  -- the whole layout
  logInfo m!"B. structuralOk, code, tables and GOT slots: flag off {lay.structuralOk (mk proverFunctions false)}, flag on {lay.structuralOk (mk proverFunctions true)}"
  let X := (relro ++ data).zipIdx.map fun (a, i) => x64RodataFlatSec s!"other {i}" [0] a
  logInfo m!"B. the same and the first byte of each of the {X.length} relocated tables and statics: structuralOkExt {lay.structuralOkExt (mk proverFunctions true) X}"
  -- the bytes of the file
  logInfo m!"C. the whole check on the file: flag off, {show' (verifyX64Elf (mk proverFunctions false) bs lay)}; flag on, {show' (verifyX64Elf (mk proverFunctions true) bs lay)}"
  let (n, bs') := restore bs
  let rows := (proverFunctions.zip ca).zip szs
  let batches (rows : List ((_ × Nat) × List Nat)) (bs : ByteArray) : List String := Id.run do
    let mut out := []; let mut rest := rows
    for _ in [0:rows.length / 40 + 1] do
      let b := rest.take 40; rest := rest.drop 40
      unless b.isEmpty do
        match verifyX64Elf (mk (b.map (·.1.1)) true) bs { lay with codeAddrs := b.map (·.1.2), instrSizes := b.map (·.2) } with
        | .ok _ => pure ()
        | .error e => out := e :: out
    out.reverse
  let free := rows.filter fun r => pairs r.1.1.2 == 0
  let bf := batches free bs
  logInfo m!"C. the file, the {free.length} functions without a relaxed pair, 40 at a time beside all the tables, flag on: refused batches {bf.length} {bf.take 3}"
  let br := batches rows bs'
  logInfo m!"D. control, {n} pairs restored in memory, all {rows.length} functions, 40 at a time beside all the tables, flag on: refused batches {br.length} {br.take 3}"

end TableRule
