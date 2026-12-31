module

public import ProverX64V3Clmul.Runtime.RealRun.Check
public import ProverX64V3Clmul.Runtime.RealRun.Cache
public import Bridge.Elf.Binary.DecodeX64
public import Kraken.X64.LabelSet

/-!
# The record's code against the pinned code

`Rec.host` is built of the pinned code, so `Placed` holds on it by construction. What ties it to the process is
`codeB`: the bytes of each pinned function in the record's memory, at its address, decode with main's checker
(`matchX64Program`, as `verifyX64ElfBytes` runs it) to the function's directives, under the host's labels, with the
image's sizes. The bytes are read from the stop's executable regions, not from its data memory.

There is no lemma: the premise it supports, that the process runs the host's program, is no premise of a theorem but the
reading of the record.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 NativeRustcX64.BinaryBridge NativeRustc.Binary.X64

@[expose] public section

/-- The regions that can be read and executed. -/
def Stop.codeRegions (s : Stop) : List Region :=
  s.regions.filter fun g ↦ g.perms.startsWith "r" && (g.perms.drop 2).startsWith "x"

/-- The `n` bytes from `a` of the regions, none if one is absent. -/
def bytesOf (rs : List Region) (a n : Nat) : Option ByteArray :=
  (List.range n).foldlM (fun b i ↦ (byteAt rs (a + i)).map b.push) (ByteArray.emptyWithCapacity n)

/-- The labels of the host and their addresses: the layout's (`labelTable`) and those of the further sections. -/
def Rec.labelTab (R : Rec) : List (Label × Nat) :=
  R.layout.labelTable R.spec ++ R.extra.flatMap fun s ↦ x64ProgramLabels s.vaddr s.prog s.dirSizes

/-- The linker's relaxed form of a local-dynamic thread-local pair (`leaq x@TLSLD(%rip), %rdi` and `callq
__tls_get_addr@PLT`, 12 bytes): `data16 data16 data16 mov %fs:0, %rax`. -/
def relaxedPair : List UInt8 := [0x66, 0x66, 0x66, 0x64, 0x48, 0x8b, 0x04, 0x25, 0, 0, 0, 0]

/-- The pair's first directive: an instruction on a `@TLSLD` operand. -/
def isTlsLd : Directive → Bool
  | .instr i => i.usedLabels.any (·.endsWith "@TLSLD")
  | _ => false

/-- The pair's second directive: the call of `__tls_get_addr`. -/
def isTlsCall : Directive → Bool
  | .instr i => i.usedLabels.any (· == "__tls_get_addr@PLT")
  | _ => false

/-- A segment of a function between relaxed pairs: its directives, its byte offset, its byte count, its sizes. -/
structure Seg where
  prog : Program
  off : Nat
  len : Nat
  sizes : List Nat

/-- The function cut at its relaxed thread-local pairs, with the number of pairs: the bytes `bs` from the function's
start decide whether a pair is relaxed. -/
def segments (bs : ByteArray) : Program → List Nat → Nat → Program → List Nat → Nat → List Seg → Nat → List Seg × Nat
  | [], _, off, cur, cs, o0, acc, n => ((⟨cur.reverse, o0, off - o0, cs.reverse⟩ :: acc).reverse, n)
  | d1 :: d2 :: ds, s1 :: s2 :: ss, off, cur, cs, o0, acc, n =>
    if isTlsLd d1 && isTlsCall d2 && s1 + s2 == 12 &&
        (List.range 12).all (fun i ↦ bs.get! (off + i) == relaxedPair[i]!) then
      segments bs ds ss (off + 12) [] [] (off + 12) (⟨cur.reverse, o0, off - o0, cs.reverse⟩ :: acc) (n + 1)
    else if NativeRustc.ElfWitness.sizedByLayout d1 then
      segments bs (d2 :: ds) (s2 :: ss) (off + s1) (d1 :: cur) (s1 :: cs) o0 acc n
    else segments bs (d2 :: ds) (s1 :: s2 :: ss) off (d1 :: cur) cs o0 acc n
  | d :: ds, s :: ss, off, cur, cs, o0, acc, n =>
    if NativeRustc.ElfWitness.sizedByLayout d then segments bs ds ss (off + s) (d :: cur) (s :: cs) o0 acc n
    else segments bs ds (s :: ss) off (d :: cur) cs o0 acc n
  | d :: ds, [], off, cur, cs, o0, acc, n => segments bs ds [] off (d :: cur) cs o0 acc n

/-- A function's code in the record. -/
inductive CodeRes where
  /-- Its bytes decode to its directives. -/
  | ok
  /-- They do, but for `n` thread-local pairs the linker relaxed, which are its bytes but not its directives. -/
  | pairs (n : Nat)
  /-- They do not. -/
  | bad (e : String)

/-- **One function's code in the record**, as main's checker decodes it, segment by segment between the relaxed
thread-local pairs. -/
def codeRes (R : Rec) (s : Stop) (lookup : Label → Option Nat) (fn : (String × Program) × Nat × List Nat) : CodeRes :=
  let ((sym, F), va, szs) := fn
  let a := R.base + va
  let n := szs.foldl (· + ·) 0
  match bytesOf s.codeRegions a n with
  | none => .bad s!"{sym}: {n} bytes at {a} not in an executable region"
  | some bs =>
    let (segs, np) := segments bs F szs 0 [] [] 0 [] 0
    let errs := segs.filterMap fun g ↦
      match matchX64Program (bs.extract g.off (g.off + g.len)) (a + g.off) g.prog lookup with
      | .error e => some e
      | .ok d => if d == g.sizes then none else some s!"decoded sizes differ from the image's at offset {g.off}"
    match errs with
    | e :: _ => .bad s!"{sym}: {e}"
    | [] => if np == 0 then .ok else .pairs np

/-- **One function's code in the record**: an error, or none (also for a function with relaxed pairs). -/
def codeErr (R : Rec) (s : Stop) (lookup : Label → Option Nat) (fn : (String × Program) × Nat × List Nat) :
    Option String :=
  match codeRes R s lookup fn with
  | .bad e => some e
  | _ => none

/-- One function's code as a verdict: relaxed pairs are `not checked`, the rest of the function compared. -/
def codeVerdict (R : Rec) (s : Stop) (lookup : Label → Option Nat) (fn : (String × Program) × Nat × List Nat) :
    Verdict :=
  match codeRes R s lookup fn with
  | .ok => .holds
  | .pairs n => .notChecked s!"{n} thread-local pairs the linker relaxed; the rest of the function compared"
  | .bad e => .fails e

def Rec.makeMap (R : Rec) : Std.HashMap Label Nat :=
  R.labelTab.foldl (fun m (l, a) ↦ if m.contains l then m else m.insert l a) {}

initialize mapRef : IO.Ref (Option (Rec × Std.HashMap Label Nat)) ← IO.mkRef none

unsafe def Rec.mapCached (R : Rec) : Std.HashMap Label Nat := cached mapRef Rec.makeMap R

/-- The host's labels as a table; compiled code makes it once for a record. -/
@[implemented_by Rec.mapCached] def Rec.labelMap (R : Rec) : Std.HashMap Label Nat := R.makeMap

/-- **The code check** at the stop: each pinned function of the image, by name. -/
def codeB (R : Rec) (s : Stop) : List (String × CodeRes) :=
  let tab := R.labelMap
  R.fns.map fun fn ↦ (fn.1.1, codeRes R s (fun l ↦ tab.get? l) fn)

/-- **The relaxed thread-local pairs** at the stop: each function's pairs, by their byte offset in it (the end of each segment
but the last). -/
def tlsPairs (R : Rec) (s : Stop) : List (String × Nat) :=
  R.fns.flatMap fun ((sym, F), va, szs) ↦
    match bytesOf s.codeRegions (R.base + va) (szs.foldl (· + ·) 0) with
    | none => []
    | some bs =>
      let (segs, _) := segments bs F szs 0 [] [] 0 [] 0
      (segs.dropLast.map fun g ↦ (sym, g.off + g.len))

/-- A list of errors, the first five. -/
def firstFive (es : List String) : String :=
  "; ".intercalate (es.take 5) ++ (if es.length > 5 then s!" (+{es.length - 5})" else "")

/-- The premise of the code check, at the record's first stop: `FAILS` for a function whose bytes are not its code,
`not checked` for one with thread-local pairs that the linker relaxed (the rest of it compared). -/
def codePremise : Premise :=
  ⟨"code of the pinned functions", [], fun c ↦
    match c.rcd.stops[0]? with
    | none => (.notChecked "the record has no stop", "")
    | some s =>
      let rs := codeB c.rcd s
      let bad := rs.filterMap fun | (_, .bad e) => some e | _ => none
      let pr := rs.filterMap fun | (f, .pairs n) => some (f, n) | _ => none
      let n := c.rcd.fns.length
      if !bad.isEmpty then (.fails (firstFive bad), s!"{n} functions")
      else if !pr.isEmpty then
        (.notChecked s!"{pr.length} of {n} functions hold {(pr.map (·.2)).sum} thread-local pairs the linker relaxed; \
          the rest of them compared", "")
      else (.holds, s!"{n} functions")⟩

end

end ProverX64V3Clmul.Runtime.RealRun
