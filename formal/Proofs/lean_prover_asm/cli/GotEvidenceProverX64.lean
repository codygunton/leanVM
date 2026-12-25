module

import Bridge.ProverAsm.StatementX64.BinaryX64
import Kraken.X64.LabelSet
import Std.Data.HashMap

/-!
# GOT evidence of the x86-64 prover pin (`got-evidence-prover-x64`)

A test harness for `x64GotEvidenceCheck` (`Bridge/Elf/X64/BinaryBridge.lean`), not a check of the
statement. It finds the GOT slot of each `sym@GOTPCREL(%rip)` operand of the ingested functions in a
linked ELF (from the decoded displacement, as `scanX64Func` does: an indirect call or jump, a `mov`
source, or a `cmp` destination), walking each function as `ext-edges-prover-x64` does, and runs `x64GotEvidenceCheck`
with `proverX64ElfSpec` on a layout of these slots. It prints each slot, the instructions naming a
GOT label whose slot it does not find, and the check's result. It also looks for the loader's slot of each of
`proverLoaderSyms` (`x64LoaderSlot`), the setups' functions among them, as `LoaderBounds` asks. Exit 0 iff the check
passes, every such instruction is found and every loader slot is there.

Usage: `got-evidence-prover-x64 ELF`.
-/

namespace GotEvidenceProverX64

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustcX64.BinaryBridge

/-- The linker's local-dynamic to local-exec rewrite at `off`. -/
def tlsRewriteAt (slice : ByteArray) (off : Nat) : Bool :=
  (slice.extract off (off + 12)).data.toList ==
    [0x66, 0x66, 0x66, 0x64, 0x48, 0x8b, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00]

/-- The GOT slot that the matched pair `(expected, decoded)` reads, as `scanX64Func` finds it. -/
def gotRef (nextPc : Nat) : Instr → Instr → Option (Label × Nat)
  | .regular _ _ (.call (.mem a1)), .regular _ _ (.call (.mem a2))
  | .regular _ _ (.jmp (.mem a1)), .regular _ _ (.jmp (.mem a2)) => extractGotAddrRef nextPc a1 a2
  | .regular _ _ (.mov _ (.regOrMem (.mem a1))), .regular _ _ (.mov _ (.regOrMem (.mem a2)))
  | .regular _ _ (.cmp (.mem a1) _), .regular _ _ (.cmp (.mem a2) _) =>
    extractGotAddrRef nextPc a1 a2
  | _, _ => none

end GotEvidenceProverX64

open GotEvidenceProverX64 NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustcX64.BinaryBridge in
public def main (args : List String) : IO UInt32 := do
  let [elfPath] := args | IO.eprintln "usage: got-evidence-prover-x64 ELF"; return 2
  let bytes ← IO.FS.readBinFile elfPath
  let elf ← match NativeRustc.Binary.Elf64.parse bytes with
    | .ok f => pure f
    | .error e => IO.eprintln s!"FAIL {elfPath}: {e}"; return 1
  let spec := ProverAsm.Statement.X64.proverX64ElfSpec
  let mut slots : Std.HashMap Label Nat := {}
  let mut unfound := 0
  let mut conflicts := 0
  for (name, prog) in spec.codeFns do
    let some sym := elf.findSym name | IO.println s!"UNWALKED\t{name}"; unfound := unfound + 1; continue
    let some slice := elf.vaddrToSlice sym.value sym.size | IO.println s!"UNWALKED\t{name}"; unfound := unfound + 1; continue
    let va := sym.value
    let mut off := 0
    let mut tlsCall := false
    let mut stopped := false
    for d in prog do
      if stopped then break
      match d with
      | .label _ => pure ()
      | .align a _ => off := off + (if a == 0 then 0 else (a - (va + off) % a) % a)
      | .instr e =>
        if tlsCall then tlsCall := false; continue
        if tlsRewriteAt slice off then off := off + 12; tlsCall := true; continue
        match decodeX64Instr slice off (va + off) with
        | .error err => IO.println s!"UNWALKED\t{name}\t{err}"; unfound := unfound + 1; stopped := true
        | .ok (dec, n) =>
          let named := e.usedLabels.filterMap gotSymOf?
          if !named.isEmpty then
            match gotRef (va + off + n) e dec with
            | some (s, slot) =>
              match slots[s]? with
              | some old =>
                if old != slot then
                  IO.println s!"CONFLICT\t{s}\t{hexNat old}\t{hexNat slot}"; conflicts := conflicts + 1
              | none => slots := slots.insert s slot
            | none =>
              IO.println s!"UNFOUND\t{hexNat (va + off)}\t{name}\t{named}"; unfound := unfound + 1
          off := off + n
      | _ => stopped := true
  let gotAddrs := slots.toList.mergeSort (fun a b => a.2 ≤ b.2)
  for (s, slot) in gotAddrs do
    IO.println s!"SLOT\t{s}\t{hexNat slot}\t{(x64LoaderSlot bytes s).map hexNat}"
  let mut missing := 0
  for s in ProverAsm.Statement.X64.proverLoaderSyms do
    IO.println s!"LOADER\t{s}\t{(x64LoaderSlot bytes s).map hexNat}\t{match elf.loaderSlotCheck s with | .ok _ => "ok" | .error e => e}"
    if (x64LoaderSlot bytes s).isNone then missing := missing + 1
  let s := "__tls_get_addr"
  IO.println s!"MODEL\t{s}\t{(x64LoaderSlot bytes s).map hexNat}"
  let lay : X64ElfLayout :=
    { codeAddrs := [], instrSizes := [], rodataAddrs := [], gotAddrs, relroAddrs := [], dataAddrs := [] }
  let res := x64GotEvidenceCheck spec elf lay
  match res with
  | .ok () => IO.println s!"CHECK OK ({gotAddrs.length} slots, {spec.extGotSyms.length} extGotSyms)"
  | .error e => IO.println s!"CHECK FAIL {e}"
  IO.println s!"TOTAL slots={gotAddrs.length} unfound={unfound} conflicts={conflicts} ok={x64GotEvidenceOk spec bytes lay}"
  IO.println s!"LOADER SLOTS {ProverAsm.Statement.X64.proverLoaderSyms.length - missing} of {ProverAsm.Statement.X64.proverLoaderSyms.length}"
  return if res.toBool && unfound + conflicts + missing == 0 then 0 else 1
