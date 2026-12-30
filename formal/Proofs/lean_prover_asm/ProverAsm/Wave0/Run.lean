import ProverAsm.Wave0.Joint
import Lean.Data.Json

/-!
# The checks of P.02 and P.03 run on one file and one layout (executed by Lean's interpreter; no proof)

The layout is the result of `checkLinkedElfX64` in this same run. The load bias and the loader's bindings are read from
the captured artifact `loaded-start.json` (GDB at the entry of `execute/chain4-serial`), whose sha256 must be `captureHash`
and which must name the sha256 of the ELF file read here. `x/go.sh` runs this over the tree with proposal H4.
-/

namespace Wave0.Run

open Lean NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Runtime ProverAsm.Statement.X64 Wave0.Host Wave0.LoadBind Wave0.Instance Wave0.Join Wave0.Joint W0P02

def dir : System.FilePath := "/home/devops/prover-fv/scratch/w0-p02-image/out"

def calls : Entry → CallSite
  | .prove => ⟨"wave0_call_entry", 0x18908⟩
  | .execute => ⟨"wave0_call_entry", 0x188fb⟩

def captureHash : String := "5603052c27affc30d6605f968c57c565a9c8ecd1b04e970ce7548cb9b27c43c7"

/-- Value and size fields of undefined entries of the file's `.dynsym`: 16 zero bytes each, read-only. -/
def windows : List Nat := [0x3c0, 0x3f0, 0x420, 0x450, 0x480, 0x4b0, 0x4e0, 0x510, 0x540]

def hex? (s : String) : Option Nat :=
  (s.toList.drop (if s.startsWith "0x" then 2 else 0)).foldlM (init := 0) fun n c =>
    if '0' ≤ c ∧ c ≤ '9' then some (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10)) else none

/-- A captured process: the load bias, the slots' words by symbol, and the mappings (start, end, permissions). -/
structure Capture where
  bias : Nat
  slots : List (Label × Nat)
  maps : List (Nat × Nat × String)

def readCapture (j : Json) (elfHash : String) : Except String Capture := do
  let image ← (← j.getObjVal? "image_sha256").getStr?
  unless image == elfHash do throw s!"the capture is of {image}"
  let rec' ← j.getObjVal? "recorded"
  let num (k : Json) : Except String Nat := do
    let some n := hex? (← k.getStr?) | throw "not a hexadecimal number"
    pure n
  let bias ← num (← rec'.getObjVal? "base")
  let slots ← (proverLoaderSyms ++ ["__tls_get_addr"]).filterMapM fun l =>
    match (rec'.getObjVal? "slots").bind (·.getObjVal? l) with
    | .ok o => do pure (some (l, ← num (← o.getObjVal? "value")))
    | .error _ => pure none
  let maps ← (← (← rec'.getObjVal? "maps").getArr?).toList.mapM fun m => do
    match ((← m.getStr?).splitOn " ") with
    | range :: perms :: _ => match range.splitOn "-" with
      | [a, b] => match hex? a, hex? b with
        | some a, some b => pure (a, b, perms)
        | _, _ => throw "a mapping's range"
      | _ => throw "a mapping's range"
    | _ => throw "a mapping"
  pure { bias, slots, maps }

def Capture.mapped (c : Capture) (a n : Nat) (perms : String) : Bool :=
  c.maps.any fun (lo, hi, p) => decide (lo ≤ c.bias + a ∧ c.bias + a + n ≤ hi) && p.startsWith perms

def expect (name : String) (want got : Bool) : IO Unit := do
  IO.println s!"{name}: {got}"
  if want != got then throw (IO.userError s!"{name}: expected {want}")

def nats (j : Json) (k : String) : Except String (List Nat) := do fromJson? (← j.getObjVal? k)

def sameAsFile (j : Json) (lay : X64ElfLayout) : Except String Bool := do
  let sizes : List (List Nat) ← fromJson? (← j.getObjVal? "instrSizes")
  let got ← (← (← j.getObjVal? "gotAddrs").getArr?).toList.mapM fun p => do
    pure ((← (← p.getArrVal? 0).getStr?), (← fromJson? (← p.getArrVal? 1) : Nat))
  pure ((← nats j "codeAddrs") == lay.codeAddrs && sizes == lay.instrSizes && got == lay.gotAddrs &&
    (← nats j "dataAddrs") == lay.dataAddrs)

/-- What `StopsApart`'s check refuses: a stop entry and a section at its address. -/
def stopClashes (secs : List (FlatSec Instr ConstExpr)) : List (Option Label × Option Label) :=
  secs.flatMap fun s => if (headOf s).any proverStops.contains then
    (secs.filter (!apartFrom s ·)).map fun t => (headOf s, headOf t) else []

def run : IO Unit := do
  let t0 ← IO.monoMsNow
  let sha (f : String) : IO String := do
    let out ← IO.Process.run { cmd := "sha256sum", args := #[(dir / f).toString] }
    IO.print out
    pure (out.takeWhile (· != ' ')).toString
  let elfHash ← sha "wave0.elf"
  let _ ← sha "layout.json"
  expect "loaded-start.json is the captured artifact" true ((← sha "loaded-start.json") == captureHash)
  let cap ← IO.ofExcept (readCapture (← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "loaded-start.json")))) elfHash)
  let bias := cap.bias
  let loaded (l : Label) : Option Nat := (cap.slots.find? (·.1 == l)).map (·.2)
  IO.println s!"bias {bias}, {cap.slots.length} bindings, {cap.maps.length} mappings; \
    {(proverExtern.filter (·.startsWith ".L")).length} assembler locals in proverExtern"
  let bs ← IO.FS.readBinFile (dir / "wave0.elf")
  let .ok lay := checkLinkedElfX64 pinnedSpec bs [] (foldRodata := true) | throw (IO.userError "not accepted")
  IO.println s!"checkLinkedElfX64: accepted ({lay.codeAddrs.length} functions, {(lay.instrSizes.map List.length).sum} \
    sizes, {lay.dtpoffAddrs.length} windows)"
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "layout.json")))
  expect "its code, slots and statics are at layout.json's places" true (← IO.ofExcept (sameAsFile j lay))
  let elf ← IO.ofExcept (NativeRustc.Binary.Elf64.parse bs)
  -- P.02
  expect "p02Check" true (p02Check bs lay calls)
  let tls (e : File) := ((pinnedSpec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).all fun q => tlsWalk e q.1.2 q.1.1.2 q.2
  expect "one byte of a relaxed pair changed" false (tls { elf with bytes := bs.set! 0x18e91 0x90 })
  expect "a call's opcode changed to a jump's" false
    (entryCallOk pinnedSpec { elf with bytes := bs.set! 0x18908 0xE9 } lay Entry.prove.label "wave0_call_entry" 0x18908)
  expect "the entries' sites swapped" false (p02Check bs lay fun | .prove => calls .execute | .execute => calls .prove)
  expect "another caller's name" false (entryCallOk pinnedSpec elf lay Entry.prove.label "main" 0x18908)
  expect "ET_EXEC" false (imageCheck pinnedSpec { elf with ehdr := { elf.ehdr with eType := 2 } } lay)
  expect "no PT_INTERP" false
    (imageCheck pinnedSpec { elf with phdrs := elf.phdrs.filter (·.pType != PT_INTERP) } lay)
  let dynamic := elf.phdrs.map fun p => if p.pType == 2 then { p with pType := 0 } else p
  expect "no dynamic section, so no BIND_NOW" false (imageCheck pinnedSpec { elf with phdrs := dynamic } lay)
  let some seg := elf.phdrs.find? (·.pType == 2) | throw (IO.userError "no PT_DYNAMIC")
  -- clear the tag of each entry that asks for immediate binding
  let lazyBytes := (List.range (seg.pFilesz / 16)).foldl (init := bs) fun b i =>
    let o := seg.pOffset + 16 * i
    let tag := (readU64LE bs o).getD 0
    if tag == 24 || tag == 30 || tag == 0x6ffffffb then
      (List.range 8).foldl (fun b k => b.set! (o + k) (if k == 0 then 21 else 0)) b else b
  let lazy := { elf with bytes := lazyBytes }
  expect "immediate binding of the file" true elf.bindsNow
  expect "its three tags cleared (lazy binding)" false lazy.bindsNow
  expect "that image" false (imageCheck pinnedSpec lazy lay)
  -- TABLE
  let moved (d : Nat) := { lay with dataAddrs := (pinnedSpec.dataSecs.zip lay.dataAddrs).map fun t =>
    if t.1.1 == ExecuteTableLabel then t.2 + d else t.2 }
  IO.println s!"TABLE at {((pinnedSpec.dataSecs.zip lay.dataAddrs).filter (·.1.1 == ExecuteTableLabel)).map (·.2)}"
  expect "staticOk TABLE 664 8" true (staticOk pinnedSpec lay ExecuteTableLabel 664 8)
  expect "staticOk, TABLE 4 bytes on" false (staticOk pinnedSpec (moved 4) ExecuteTableLabel 664 8)
  expect "staticOk, another size" false (staticOk pinnedSpec lay ExecuteTableLabel 656 8)
  expect "staticOk, a label of no static" false (staticOk pinnedSpec lay "TABLE" 664 8)
  expect "staticOk, past 2 ^ 64" false (staticOk pinnedSpec (moved (2 ^ 64 - 0x1a6048 - 656)) ExecuteTableLabel 664 8)
  expect "dataAligned TABLE 8" true (dataAligned lay ExecuteTableLabel 8)
  expect "dataAligned, TABLE 4 bytes on" false (dataAligned (moved 4) ExecuteTableLabel 8)
  expect "tableLow" true (tableLow lay)
  expect "tableLow, TABLE 2 ^ 32 on" false (tableLow (moved (2 ^ 32)))
  expect "the captured bias is below 2 ^ 63 and at a page" true (decide (bias < 2 ^ 63) && bias % 4096 == 0)
  -- the extension of the captured process
  let X := extSecs elf lay bias loaded windows
  let secs := lay.rawSectionsExt pinnedSpec X
  IO.println s!"{X.length} extension sections; without an address: \
    {(proverLinkedExtLabels ++ proverLoaderSyms ++ runtimeSyms).eraseDups.filter fun l => (headAddr secs l).isNone}"
  IO.println s!"clashes at a stop entry: {stopClashes secs}"
  expect "structuralOkExt" true (lay.structuralOkExt pinnedSpec X)
  expect "instanceCheck, no name exempted" true (instanceCheck [] elf lay X bias loaded)
  let parts (X : List (FlatSec Instr ConstExpr)) (f : Label → Option Nat) (b : Nat) :=
    let secs := lay.rawSectionsExt pinnedSpec X
    [classCheck [] elf secs X, loaderCheck elf secs b f, stopsCheck secs,
      slotCheck elf lay secs X (boundWord b (f "_Unwind_Resume"))]
  IO.println s!"class, loader, stops, slots: {parts X loaded bias}"
  -- changed inputs
  let without (l : Label) := X.filter (headOf · != some l)
  let move (l : Label) (a : Nat) := X.map fun s => if headOf s == some l then { s with vaddr := a } else s
  let abort' := boundWord bias (loaded "abort")
  let ok (X : List (FlatSec Instr ConstExpr)) := instanceCheck [] elf lay X bias loaded
  expect "structuralOkExt, a checked label again" false (lay.structuralOkExt pinnedSpec (labelSec Entry.prove.label 0x100 :: X))
  expect "structuralOkExt, a section over TABLE" false
    (lay.structuralOkExt pinnedSpec ({ labelSec "x" 0x1a6050 with prog := [.label "x", .byteArray ⟨#[0]⟩], dirSizes := [1, 1], byteLen := 1 } :: X))
  expect "structuralOkExt, a section with a size too few" false
    (lay.structuralOkExt pinnedSpec ({ labelSec "x" 0x100 with dirSizes := [] } :: X))
  expect "without malloc" false (ok (without "malloc"))
  expect "malloc 1 byte on" false (ok (move "malloc" (boundWord bias (loaded "malloc") + 1)))
  expect "malloc at abort" false (stopsCheck (lay.rawSectionsExt pinnedSpec (move "malloc" abort')))
  expect "std::process::abort 1 byte on" false
    (ok (X.map fun s => if headOf s == some "_RNvNtCs8ZKwes1zzDd_3std7process5abort" then { s with vaddr := s.vaddr + 1 } else s))
  expect "without _Unwind_Resume's stub" false (ok (without "_Unwind_Resume@PLT"))
  expect "without pthread_self's slot" false (ok (without (gotLabel "pthread_self")))
  let other (l : Label) := if l == "free" then none else loaded l
  expect "free not bound" false (instanceCheck [] elf lay X bias other)
  expect "another bias" false (instanceCheck [] elf lay X (bias + 4096) loaded)
  -- the other trusted predicates that a file must meet
  let some (va, memsz, al) := x64TlsSegment bs | throw (IO.userError "no TLS segment")
  expect "LinkedTlsLayout: residue, and each thread-local's value and window" true
    (decide (al ≤ 1 ∨ va % al = 0) && tlsIndexSyms.all fun ld => (x64TlsSymValue bs (tlsSymOf ld)).any fun v =>
      (lay.dtpoffAddrs.find? (·.1 == dtpoffLabelOf ld)).any fun p =>
        Int64.ofNat p.2 == Int64.ofInt (x64TlsTpoff v memsz al))
  IO.println s!"TLS segment {(va, memsz, al)}; {tlsIndexSyms.length} thread-locals"
  expect "tlsCellsCheck" true (tlsCellsCheck lay X)
  expect "tlsCellsCheck, IN_TASK in WORKER_ID" false (tlsCellsCheck { lay with dtpoffAddrs := lay.dtpoffAddrs.map fun p =>
    if p.1 == inTaskDtpoffLabel then (p.1, ((lay.dtpoffAddrs.find? (·.1 == workerIdDtpoffLabel)).map (·.2)).getD 0 + 7) else p } X)
  -- one entry memory
  expect "holeFree" true (holeFree secs)
  expect "placesCheck" true (placesCheck secs)
  expect "tlsWordsCheck" true (tlsWordsCheck elf secs)
  expect "slotsReal" true (slotsReal elf secs bias loaded)
  expect "each window is mapped read-only in the process" true (windows.all fun a => cap.mapped a 16 "r--")
  expect "each slot of the runtime too" true (runtimeSyms.all fun l => (headAddr secs (gotLabel l)).any (cap.mapped · 8 "r--"))
  expect "no mapping of the process meets the hole" true (cap.maps.all fun (_, hi, _) => decide (hi ≤ 2 ^ 62))
  expect "every section with bytes of X is mapped in the process" true
    (X.all fun s => s.byteLen == 0 || cap.mapped s.vaddr s.byteLen "r")
  let inHole : FlatSec Instr ConstExpr := { vaddr := 2 ^ 62, prog := [.label "x", .byteArray ⟨#[0]⟩], dirSizes := [1, 1], byteLen := 1 }
  expect "holeFree, a byte in the hole" false (holeFree (inHole :: secs))
  let X' (w : List Nat) := lay.rawSectionsExt pinnedSpec (extSecs elf lay bias loaded w)
  expect "placesCheck, a window in the hole" false (placesCheck (X' (2 ^ 62 :: windows.drop 1)))
  expect "tlsWordsCheck, a window over other bytes" false (tlsWordsCheck elf (X' (0x3c8 :: windows.drop 1)))
  expect "tlsWordsCheck, a window in a writable segment" false (tlsWordsCheck elf (X' (0x1a6200 :: windows.drop 1)))
  -- the C library has no code on this host (`NoCode.lean`: the end statements are vacuous there)
  expect "noCodeAt, each of the 13 functions of the runtime" true (runtimeSyms.all (noCodeAt secs))
  expect "noCodeAt, with a return at memcpy" false (noCodeAt (secs.map fun s => if headOf s == some "memcpy" then
    x64CodeFlatSec s.vaddr [.label "memcpy", .instr (pltStubInstr "memcpy")] [6] else s) "memcpy")
  expect "noCodeAt, a function of the image" false (noCodeAt secs Entry.prove.label)
  IO.println s!"{(← IO.monoMsNow) - t0} ms"

end Wave0.Run
