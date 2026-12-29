module

public import Bridge.Elf.X64.BinaryBridge

/-!
# The split of `verifyX64ElfBytes` changes nothing

`verifyX64ElfBytesOld` is `verifyX64ElfBytes`'s body before it was split into `x64HeaderCheck`,
`x64CodeSecsCheck` and `x64CodeSecCheck` (at 001e850883), verbatim. `verifyX64ElfBytesOld_eq`
proves the two functions equal.
-/

namespace NativeRustcX64.BinaryBridge

open NativeRustc.Binary.Elf64
open NativeRustc.Binary.X64
open NativeRustc.ElfWitness
open NativeRustcX64

@[expose] public section

/-- Check ELF bytes, segment permissions, decoded x86-64 instructions, `.rodata` bytes, and GOT slots. -/
def verifyX64ElfBytesOld (spec : X64ElfSpec) (elfBytes : ByteArray) (lay : X64ElfLayout) :
    Except String Unit := do
  let elf ← NativeRustc.Binary.Elf64.parse elfBytes
  if elf.ehdr.eMachine != EM_X86_64 then
    throw s!"expected EM_X86_64 (0x3E), got {hexNat elf.ehdr.eMachine.toNat}"
  if !elf.loadSegmentsDisjoint then
    throw "PT_LOAD segments are overlapping or out of bounds"
  if !elf.hasNonExecStack then
    throw "PT_GNU_STACK requests executable stack"
  for sym in spec.hiddenSyms do
    if !elf.notExportedInDynsym sym then
      throw s!"symbol `{sym}` is exported in .dynsym"
  let labels := lay.labelTable spec ++ (← x64PltTable spec elf)
  let lookupLabel (l : Label) : Option Nat := (labels.find? (fun p => p.1 == l)).map (·.2)
  for (((name, prog), vaddr), expectedSzs) in (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes do
    let totalSize := expectedSzs.foldl (· + ·) 0
    if vaddr % functionAlign != 0 then
      throw s!"code section `{name}` at {hexNat vaddr} is not {functionAlign}-byte aligned"
    if !elf.isExecNonWritable vaddr totalSize then
      throw s!"code section `{name}` at {hexNat vaddr} ({totalSize} B) is not PF_X && !PF_W"
    if !elf.noRelasInRange vaddr totalSize then
      throw s!"dynamic relocation overlaps verified code section `{name}` at {hexNat vaddr}"
    let some slice := elf.vaddrToSlice vaddr totalSize
      | throw s!"code section `{name}` at {hexNat vaddr} ({totalSize} B) not in any PT_LOAD segment"
    let decodedSzs ← matchX64Program slice vaddr prog lookupLabel spec.allowExt
    if decodedSzs != expectedSzs then
      throw s!"instruction-size mismatch in `{name}` at {hexNat vaddr}"
  if spec.checkExtTargets then
    x64ExtEdgesCheck spec elf lay
  for ((lbl, expectedBytes), vaddr) in spec.rodataSecs.zip lay.rodataAddrs do
    if !elf.isReadOnly vaddr expectedBytes.length then
      throw s!"rodata section `{lbl}` at {hexNat vaddr} ({expectedBytes.length} B) is not PF_R && !PF_W"
    if !elf.noRelasInRange vaddr expectedBytes.length then
      throw s!"dynamic relocation overlaps verified rodata section `{lbl}` at {hexNat vaddr}"
    let some slice := elf.vaddrToSlice vaddr expectedBytes.length
      | throw s!"rodata section `{lbl}` at {hexNat vaddr} ({expectedBytes.length} B) not in any PT_LOAD segment"
    if slice.data.toList != expectedBytes then
      throw s!"rodata byte mismatch for `{lbl}` at {hexNat vaddr}"
  for ((lbl, items), vaddr) in spec.relroSecs.zip lay.relroAddrs do
    let size := (items.map RelroItem.size).sum
    let some flags := elf.vaddrFlags vaddr size
      | throw s!"relocated table `{lbl}` at {hexNat vaddr} ({size} B) not in any PT_LOAD segment"
    if (flags &&& PF_R) == 0 || (flags &&& PF_X) != 0 then
      throw s!"relocated table `{lbl}` at {hexNat vaddr} is not PF_R && !PF_X"
    if (flags &&& PF_W) != 0 then
      if elf.runsWithoutLoader then
        throw s!"relocated table `{lbl}` of an executable without PT_INTERP is in a writable PT_LOAD segment"
      if !elf.inRelro vaddr size then
        throw s!"writable relocated table `{lbl}` at {hexNat vaddr} is not covered by PT_GNU_RELRO"
      if elf.lazyBindWords.any fun w => !decide (w + 8 ≤ vaddr ∨ vaddr + size ≤ w) then
        throw s!"relocated table `{lbl}` at {hexNat vaddr} overlaps a word that lazy binding writes"
    let mut off := vaddr
    for item in items do
      match item with
      | .bytes bs =>
        if !elf.noRelasInRange off bs.length then
          throw s!"dynamic relocation overlaps the bytes of relocated table `{lbl}` at {hexNat off}"
        let some slice := elf.vaddrToSlice off bs.length
          | throw s!"failed to read relocated table `{lbl}` at {hexNat off}"
        if slice.data.toList != bs then
          throw s!"byte mismatch in relocated table `{lbl}` at {hexNat off}"
      | .sym sym =>
        let resolved ← elf.resolveGotSlot off
        match lookupLabel sym with
        | some target =>
          if resolved != target then
            throw s!"word {hexNat off} of relocated table `{lbl}` resolves to {hexNat resolved}, expected `{sym}` at {hexNat target}"
        | none =>
          if !spec.allowExt sym then
            throw s!"word {hexNat off} of relocated table `{lbl}` names `{sym}`, neither placed nor allowed external"
          if let some target := elf.definedSymAddr? sym then
            if resolved != target then
              throw s!"word {hexNat off} of relocated table `{lbl}` resolves to {hexNat resolved}, but .symtab has the \
                external `{sym}` at {hexNat target}"
      | .rel32 sym =>
        let some target := lookupLabel sym
          | throw s!"word {hexNat off} of relocated table `{lbl}` names `{sym}`, which is not placed"
        if !elf.noRelasInRange off 4 then
          throw s!"dynamic relocation overlaps word {hexNat off} of relocated table `{lbl}`"
        let some slice := elf.vaddrToSlice off 4
          | throw s!"failed to read relocated table `{lbl}` at {hexNat off}"
        if slice.data.toList != le32Bytes (BitVec.ofInt 32 ((target : Int) - vaddr)) then
          throw s!"word {hexNat off} of relocated table `{lbl}` is not `{sym}` at {hexNat target} minus the table at {hexNat vaddr}"
      off := off + item.size
  for ((lbl, items), vaddr) in spec.dataSecs.zip lay.dataAddrs do
    let size := (items.map RelroItem.size).sum
    let some (flags, loaded) := loadedBytes elf vaddr size
      | throw s!"static `{lbl}` at {hexNat vaddr} ({size} B) not in any PT_LOAD segment's memory image"
    if (flags &&& PF_R) == 0 || (flags &&& PF_W) == 0 || (flags &&& PF_X) != 0 then
      throw s!"static `{lbl}` at {hexNat vaddr} is not PF_R && PF_W && !PF_X"
    if elf.phdrs.any fun p => (p.pType == PT_GNU_RELRO || p.pType == PT_DYNAMIC) &&
        !decide (p.pVaddr + p.pMemsz ≤ vaddr ∨ vaddr + size ≤ p.pVaddr) then
      throw s!"static `{lbl}` at {hexNat vaddr} overlaps PT_GNU_RELRO or PT_DYNAMIC"
    if elf.lazyBindWords.any fun w => !decide (w + 8 ≤ vaddr ∨ vaddr + size ≤ w) then
      throw s!"static `{lbl}` at {hexNat vaddr} overlaps a word that lazy binding writes"
    let mut off := vaddr
    for item in items do
      let held := (loaded.drop (off - vaddr)).take item.size
      match item with
      | .bytes bs =>
        if !elf.noRelasInRange off bs.length then
          throw s!"dynamic relocation overlaps the bytes of static `{lbl}` at {hexNat off}"
        if held != bs then
          throw s!"byte mismatch in static `{lbl}` at {hexNat off}"
      | .sym sym =>
        let some target := lookupLabel sym <|> x64StaticExtAddr spec elf lbl (off - vaddr) sym
          | throw s!"word {hexNat off} of static `{lbl}` names `{sym}`, neither placed nor its word in `staticExtWords`"
        match elf.relas.filter (elf.relaTouches off 8) with
        | [r] =>
          if elf.runsWithoutLoader then
            throw s!"relocation at word {hexNat off} of static `{lbl}` of an executable without PT_INTERP"
          let resolved ← validateRelativeRela off r
          if resolved != target then
            throw s!"word {hexNat off} of static `{lbl}` resolves to {hexNat resolved}, expected `{sym}` at {hexNat target}"
        | [] =>
          if elf.ehdr.eType == ET_DYN || held != (List.range 8).map fun i => (target / 256 ^ i % 256).toUInt8 then
            throw s!"word {hexNat off} of static `{lbl}` is not `{sym}` at {hexNat target}"
        | _ => throw s!"multiple relocations touching word {hexNat off} of static `{lbl}`"
      | .rel32 sym =>
        let some target := lookupLabel sym
          | throw s!"word {hexNat off} of static `{lbl}` names `{sym}`, which is not placed"
        if !elf.noRelasInRange off 4 then
          throw s!"dynamic relocation overlaps word {hexNat off} of static `{lbl}`"
        if held != le32Bytes (BitVec.ofInt 32 ((target : Int) - vaddr)) then
          throw s!"word {hexNat off} of static `{lbl}` is not `{sym}` at {hexNat target} minus the static at {hexNat vaddr}"
      off := off + item.size
  for sym in spec.gotSyms do
    let some slotVaddr := lay.lookupGot sym
      | throw s!"missing GOT slot address for `{sym}`"
    let some targetVaddr := lookupLabel sym
      | throw s!"missing target label address for GOT symbol `{sym}`"
    let resolved ← elf.resolveGotSlot slotVaddr
    if resolved != targetVaddr then
      throw s!"GOT slot {hexNat slotVaddr} for `{sym}` resolves to {hexNat resolved}, expected {hexNat targetVaddr}"
  x64GotEvidenceCheck spec elf lay


private theorem ite_bind' {ε α β : Type} (c : Prop) [Decidable c] (a b : Except ε α) (f : α → Except ε β) :
    (if c then a else b) >>= f = if c then a >>= f else b >>= f := by
  split <;> rfl

private theorem throw_bind' {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (throw e : Except ε α) >>= f = throw e := rfl

/-- **The split of `verifyX64ElfBytes` changes nothing.** The two functions are equal: on every input
they return the same `Except` value, each error and its message included. After the monad laws, the
two sides differ only in the code loop's body, where the split puts the final `pure` after the
code slice's `match` (`vaddrToSlice`) and the old body puts it inside; a case on that slice closes it. -/
theorem verifyX64ElfBytesOld_eq : verifyX64ElfBytesOld = verifyX64ElfBytes := by
  funext spec elfBytes lay
  simp only [verifyX64ElfBytesOld, verifyX64ElfBytes, x64HeaderCheck, x64CodeSecsCheck, x64CodeSecCheck,
    bind_assoc, pure_bind, ite_bind', throw_bind']
  -- the ELF, then the three header conditions
  congr 1; funext elf; congr 1; congr 1; congr 1
  -- the hidden-symbol loop, then the PLT table
  congr 1; funext u; congr 1; funext t
  -- the code loop's body, then its three conditions
  congr 1; congr 1; funext x s; congr 1; congr 1; congr 1
  generalize elf.vaddrToSlice x.1.snd (List.foldl (fun x1 x2 => x1 + x2) 0 x.snd) = o
  cases o <;> simp only [bind_assoc, ite_bind', throw_bind', pure_bind]

end

end NativeRustcX64.BinaryBridge
