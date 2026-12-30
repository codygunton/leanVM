import Elf.X64.SharedTables

/-! With the flag off, the checker is the one of main at ee3ac64876b9. `Main` holds main's text of each definition
the change touches or that reads one, to `verifyX64Elf`. -/

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

namespace Main

def rawSections (spec : X64ElfSpec) (lay : X64ElfLayout) : List (FlatSec Instr ConstExpr) :=
  ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).map
    (fun ((fn, va), szs) => x64CodeFlatSec va fn.2 szs) ++
  ((spec.rodataSecs.zip lay.rodataAddrs).map
    (fun (rd, va) => x64RodataFlatSec rd.1 rd.2 va) ++
  lay.gotAddrs.map (fun (sym, va) => x64GotFlatSec sym va))

def sortedSections (spec : X64ElfSpec) (lay : X64ElfLayout) : List (FlatSec Instr ConstExpr) :=
  sortByVaddr (rawSections spec lay)

def flatProg (spec : X64ElfSpec) (lay : X64ElfLayout) : Program :=
  flattenProg (.int64 0) (sortedSections spec lay)

def flatLayout (spec : X64ElfSpec) (lay : X64ElfLayout) : Sizes :=
  let secs := sortedSections spec lay
  let tree := NatTree.ofList (flattenDirSizes secs)
  { start := flatStartAddr secs
    instrSize := fun i => max 1 (tree.get i)
    instrSize_pos := fun _ => by omega
    alignSize := fun i => max 1 (tree.get i) }

def structuralOk (spec : X64ElfSpec) (lay : X64ElfLayout) : Bool :=
  let secs := sortedSections spec lay
  let l := flatLayout spec lay
  let prog := flatProg spec lay
  decide (lay.codeAddrs.length = spec.codeFns.length) &&
  decide (lay.instrSizes.length = spec.codeFns.length) &&
  decide (lay.rodataAddrs.length = spec.rodataSecs.length) &&
  decide ((flattenDirSizes secs).length ≤ 1048576) &&
  flatSecsOk l secs 0 &&
  allDistinct ((progLabels prog).map labelKey)

def verifyX64Elf (spec : X64ElfSpec) (elfBytes : ByteArray) (lay : X64ElfLayout) : Except String Unit :=
  if !structuralOk spec lay then
    .error "x86-64 ELF section bounds or label uniqueness check failed"
  else
    verifyX64ElfBytes spec elfBytes lay

end Main

variable {spec : X64ElfSpec} (h : spec.shareRodata = false) (lay : X64ElfLayout)
include h

theorem rawSections_eq : lay.rawSections spec = Main.rawSections spec lay := by
  rw [X64ElfLayout.rawSections, X64ElfLayout.rodataSections_off h, Main.rawSections]

theorem flatProg_eq : lay.flatProg spec = Main.flatProg spec lay := by
  simp only [X64ElfLayout.flatProg, X64ElfLayout.sortedSections, rawSections_eq h, Main.flatProg, Main.sortedSections]

theorem flatLayout_eq : lay.flatLayout spec = Main.flatLayout spec lay := by
  simp only [X64ElfLayout.flatLayout, X64ElfLayout.sortedSections, rawSections_eq h, Main.flatLayout,
    Main.sortedSections]

theorem structuralOk_eq : lay.structuralOk spec = Main.structuralOk spec lay := by
  simp only [X64ElfLayout.structuralOk, flatProg_eq h, flatLayout_eq h, X64ElfLayout.sortedSections, rawSections_eq h,
    Main.structuralOk, Main.sortedSections]
  rfl

/-- The verdict on each file and layout, with its message, is main's. -/
theorem verifyX64Elf_eq (bs : ByteArray) : verifyX64Elf spec bs lay = Main.verifyX64Elf spec bs lay := by
  simp only [verifyX64Elf, Main.verifyX64Elf, structuralOk_eq h]

#print axioms verifyX64Elf_eq
#print axioms X64ElfLayout.structuralOkExt_table_byte
#print axioms X64ElfLayout.structuralOkExt_tablesAgree
#print axioms X64ElfLayout.structuralOkExt_table_apart
#print axioms verifyX64Elf_table_bytes
