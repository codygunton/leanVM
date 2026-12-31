module

public import ProverX64V3Clmul.Runtime.RealRun.Check
public import Lean.Data.Json

/-!
# Reading a record

`load DIR` reads `record.json`, `image.json`, `mem.bin` and the stops' `pagesN.bin` (format version 2,
`scripts/realrun/FORMAT.md`) into a `Rec`. A region's bytes stay in the files: `Region.get` looks each byte up through
the stop's page numbers in `mem.bin`, with no copy.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open Lean (Json)

@[expose] public section

/-- A hexadecimal string `0x…`. -/
def hexNat (s : String) : Option Nat :=
  let t := if s.startsWith "0x" || s.startsWith "0X" then s.drop 2 else s.toSlice
  if t.isEmpty then none else
  t.foldl (fun acc c ↦ acc.bind fun n ↦
    if '0' ≤ c ∧ c ≤ '9' then some (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10))
    else if 'A' ≤ c ∧ c ≤ 'F' then some (16 * n + (c.toNat - 'A'.toNat + 10))
    else none) (some 0)

/-- A number: a hexadecimal string or a JSON number. -/
def jNat (j : Json) : Except String Nat :=
  match j with
  | .str s => (hexNat s).elim (.error s!"not a hexadecimal number: {s}") .ok
  | j => j.getNat?

/-- A field. -/
def field (j : Json) (k : String) : Except String Json := j.getObjVal? k

/-- A field that may be absent or `null`. -/
def field? (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok .null => none
  | .ok v => some v
  | .error _ => none

/-- An array field. -/
def arr (j : Json) (k : String) : Except String (List Json) := do
  return (← (← field j k).getArr?).toList

/-- A string field. -/
def str (j : Json) (k : String) : Except String String := do (← field j k).getStr?

/-- A number field. -/
def num (j : Json) (k : String) : Except String Nat := do jNat (← field j k)

/-- An optional number field. -/
def num? (j : Json) (k : String) : Except String (Option Nat) :=
  match field? j k with
  | some v => some <$> jNat v
  | none => pure none

/-- A Boolean field, `false` when absent. -/
def flag (j : Json) (k : String) : Bool :=
  match field? j k with
  | some v => (v.getBool?).toOption.getD false
  | none => false

/-- The bytes of hexadecimal text. -/
def hexBytes (s : String) : List UInt8 :=
  let cs := s.toList
  (List.range (cs.length / 2)).map fun i ↦ UInt8.ofNat ((hexNat (String.ofList [cs[2 * i]!, cs[2 * i + 1]!])).getD 0)

/-- Sizes as one hexadecimal digit each. -/
def hexDigits (s : String) : List Nat := s.toList.map fun c ↦ (hexNat (String.singleton c)).getD 0

/-- The little-endian `u32` at the index `i`. -/
def u32At (b : ByteArray) (i : Nat) : Nat :=
  (b.get! (4 * i)).toNat + 256 * ((b.get! (4 * i + 1)).toNat + 256 * ((b.get! (4 * i + 2)).toNat +
    256 * (b.get! (4 * i + 3)).toNat))

/-- The little-endian `u64` at the index `i`. -/
def u64At (b : ByteArray) (i : Nat) : Nat :=
  (List.range 8).foldr (fun k acc ↦ (b.get! (8 * i + k)).toNat + 256 * acc) 0

/-- A region whose bytes are read through the page numbers `pages` in `mem`. -/
def pagedRegion (mem pages : ByteArray) (start stop first : Nat) (perms name : String) : Region where
  base := start
  size := stop - start
  get := fun i ↦ mem.get! (4096 * u32At pages (first + i / 4096) + (start + i) % 4096)
  perms := perms
  name := name

def readThread (j : Json) : Except String Thread := do
  let g ← field j "gpr"
  let names := ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp", "r8", "r9", "r10", "r11", "r12", "r13",
    "r14", "r15"]
  let gpr ← names.mapM fun n ↦ do return (n, ← num g n)
  let zmm ← match field? j "zmm" with
    | some (.arr zs) => zs.mapM jNat
    | _ => pure #[]
  let (lo, hi) ← match field? j "stack" with
    | some s => do pure ((← num? s "lo").getD 0, (← num? s "hi").getD 0)
    | none => pure (0, 0)
  return { tid := ← num j "tid", fsBase := (← num? j "fs_base").getD 0, rip := ← num j "rip", gpr,
           rflags := ← num j "rflags", zmm, stackLo := lo, stackHi := hi }

def readStop (dir : System.FilePath) (mem : ByteArray) (j : Json) : IO Stop := do
  let ex {α} (e : Except String α) : IO α := IO.ofExcept (e.mapError fun s ↦ IO.userError s)
  let at_ ← ex (field j "at")
  let pages ← IO.FS.readBinFile (dir / (← ex (str j "pages")))
  let regions ← (← ex (arr j "regions")).filterMapM fun r ↦ ex do
    match ← num? r "first" with
    | some first => return some (pagedRegion mem pages (← num r "start") (← num r "end") first (← str r "perms")
      ((str r "name").toOption.getD ""))
    | none => return none
  let live ← match field? j "heap" with
    | some h => do
      let b ← IO.FS.readBinFile (dir / (← ex (str h "live")))
      let n ← ex (num h "count")
      pure (some ((List.range n).map fun i ↦ (u64At b (2 * i), u64At b (2 * i + 1))))
    | none => pure none
  ex do return {
    sym := (field? at_ "sym").bind fun v ↦ v.getStr?.toOption
    off := ← num? at_ "off"
    directive := ← num? at_ "directive"
    nth := (← num? at_ "nth").getD 1
    ret := flag at_ "ret"
    tid := ← num j "tid"
    pc := ← num j "pc"
    threads := ← (← arr j "threads").mapM readThread
    regions, live }

def readImage (j : Json) : Except String Image := do
  let functions ← (← arr j "functions").mapM fun f ↦ do return (← str f "sym", ← num f "vaddr", hexDigits (← str f "sizes"))
  let tables ← (← arr j "tables").mapM fun t ↦ do return (← str t "label", ← num t "vaddr", hexBytes (← str t "bytes"))
  let pairs := fun (k a b : String) ↦ (do
    match field? j k with
    | some (.arr xs) => xs.toList.mapM fun x ↦ do return (← str x a, ← num x b)
    | _ => pure [] : Except String (List (String × Nat)))
  let objects ← match field? j "objects" with
    | some (.arr xs) => xs.toList.mapM fun o ↦ do
      let ls ← (← arr o "labels").mapM fun l ↦ do return (← str l "label", ← num l "off")
      return (← num o "vaddr", ← num o "len", ls)
    | _ => pure []
  -- the thread-local accesses that the linker relaxed: it made no `tls_index`, and the certified layout has their labels at the file's address `0`
  let tls ← match field? j "tls_index" with
    | some (.arr xs) => xs.toList.mapM fun x ↦ do return (← x.getStr?, 0)
    | _ => pure []
  return { functions, tables, objects, got := ← pairs "got" "sym" "vaddr", labels := (← pairs "labels" "label" "vaddr") ++ tls,
           dtpoff := ← pairs "dtpoff" "label" "off" }

/-- The stops' ids, in the record's order, with the stops. -/
structure Loaded where
  rcd : Rec
  ids : List String

/-- **Reads the record in `dir`.** -/
def load (dir : System.FilePath) : IO Loaded := do
  let ex {α} (e : Except String α) : IO α := IO.ofExcept (e.mapError fun s ↦ IO.userError s)
  let rj ← ex (Json.parse (← IO.FS.readFile (dir / "record.json")))
  let ij ← ex (Json.parse (← IO.FS.readFile (dir / "image.json")))
  let mem ← IO.FS.readBinFile (dir / "mem.bin")
  let sj ← ex (arr rj "stops")
  let stops ← sj.mapM (readStop dir mem)
  let ids ← ex (sj.mapM fun s ↦ str s "id")
  let imports ← ex ((← ex (arr rj "imports")).mapM fun i ↦ do return (← str i "sym", ← num i "slot", ← num? i "addr"))
  let missed ← ex (match field? rj "missed" with
    | some (.arr xs) => xs.toList.mapM fun x ↦ x.getStr?
    | _ => pure [])
  let stds ← ex ((← ex (arr rj "libs")).flatMapM fun l ↦ do
    match field? l "df_sites" with
    | some (.arr xs) => (xs.toList.filter fun x ↦ (str x "op").toOption == some "std").mapM fun x ↦ num x "addr"
    | _ => pure [])
  return { ids, rcd := {
    trace := (str rj "trace").toOption.getD ""
    base := ← ex (num rj "base")
    madeUp := flag rj "made_up"
    image := ← ex (readImage ij)
    imports, missed, stds, stops := stops.toArray } }

/-- The check's context of a loaded record. -/
def Loaded.ctx (L : Loaded) : Ctx := ⟨L.rcd, L.rcd.host, fun id ↦ ((L.ids.zip L.rcd.stops.toList).lookup id)⟩

end

end ProverX64V3Clmul.Runtime.RealRun
