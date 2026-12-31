module

public import ProverX64V3Clmul.Runtime.RealRun.Check
public import Bridge.Elf.Binary.DecodeX64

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

/-- **One function's code in the record**, as main's checker decodes it: an error, or none. -/
def codeErr (R : Rec) (s : Stop) (lookup : Label → Option Nat) (fn : (String × Program) × Nat × List Nat) :
    Option String :=
  let ((sym, F), va, szs) := fn
  let a := R.base + va
  let n := szs.foldl (· + ·) 0
  match bytesOf s.codeRegions a n with
  | none => some s!"{sym}: {n} bytes at {a} not in an executable region"
  | some bs =>
    match matchX64Program bs a F lookup with
    | .error e => some s!"{sym}: {e}"
    | .ok d => if d == szs then none else some s!"{sym}: decoded sizes differ from the image's"

/-- **The code check** at the stop: each pinned function of the image decodes to its directives. -/
def codeB (R : Rec) (s : Stop) : List String :=
  let tab : Std.HashMap Label Nat :=
    R.labelTab.foldl (fun m (l, a) ↦ if m.contains l then m else m.insert l a) {}
  let lookup := fun (l : Label) ↦ tab.get? l
  R.fns.filterMap (codeErr R s lookup)

/-- An error of main's decoder itself (a byte it does not decode, the linker's thread-local pair), not a mismatch with
the pinned code. -/
def undecided (e : String) : Bool :=
  (e.splitOn "decode error").length > 1 || (e.splitOn "TLS").length > 1 || (e.splitOn "tls").length > 1

/-- A list of errors, the first five. -/
def firstFive (es : List String) : String :=
  "; ".intercalate (es.take 5) ++ (if es.length > 5 then s!" (+{es.length - 5})" else "")

/-- The premise of the code check, at the record's first stop: `FAILS` for a function whose bytes are not its code,
`not checked` for one that main's decoder does not read. -/
def codePremise : Premise :=
  ⟨"code of the pinned functions", [], fun c ↦
    match c.rcd.stops[0]? with
    | none => (.notChecked "the record has no stop", "")
    | some s =>
      let (und, bad) := (codeB c.rcd s).partition undecided
      let n := c.rcd.fns.length
      if !bad.isEmpty then (.fails (firstFive bad), s!"{n} functions")
      else if !und.isEmpty then
        (.notChecked s!"main's decoder does not read {und.length} of {n} functions: {firstFive und}", "")
      else (.holds, s!"{n} functions")⟩

end

end ProverX64V3Clmul.Runtime.RealRun
