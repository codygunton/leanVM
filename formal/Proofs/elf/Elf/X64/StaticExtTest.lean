module

public import Bridge.Elf.X64.BinaryBridge

/-!
# Kernel-checked tests of the statics' external words (`x64StaticExtWordCheck`)

A parsed x86-64 file (`File`, its fields given): code at `0x1000`, writable data at `0x2000`, and the static `s` there,
16 bytes whose second word names the function `f` at `0x1010`. The tests change the file's kind (with a dynamic loader,
`ET_DYN` or `ET_EXEC`; without one), the relocation, the symbol table and the listed word.
-/

namespace NativeRustcX64.StaticExtTest

open NativeRustc.Binary.Elf64
open NativeRustcX64.BinaryBridge
open NativeRustcX64

private def sym (name : String) (value : Nat) (type : UInt8 := STT_FUNC) (shndx : UInt16 := 1) : Sym :=
  { name, nameBytes := name.toUTF8.data.toList, info := type, other := 0, shndx, value, size := 4 }

private def rela (addend : Int64) (offset : Nat := 0x2008) (rType : UInt32 := R_X86_64_RELATIVE) : Rela :=
  { offset, symIdx := 0, rType, addend }

/-- The file: `loader` with a `PT_INTERP`; `held` the word's bytes in the file. -/
private def file (eType : UInt16) (loader : Bool) (relas : List Rela) (held : UInt8 := 0)
    (symtab : List Sym := [sym "g" 0x1000, sym "f" 0x1010]) : File :=
  { bytes := ⟨((List.replicate 0x2008 0) ++ [held, 0x10] ++ List.replicate 6 0).toArray⟩
    ehdr := { eType, eMachine := EM_X86_64, eEntry := 0x1000, ePhoff := 64, eShoff := 0, ePhentsize := 56, ePhnum := 3,
              eShentsize := 64, eShnum := 0, eShstrndx := 0 }
    phdrs := (if loader then [{ pType := PT_INTERP, pFlags := PF_R, pOffset := 0, pVaddr := 0, pFilesz := 1,
                                pMemsz := 1 }] else []) ++
      [{ pType := PT_LOAD, pFlags := PF_R ||| PF_X, pOffset := 0x1000, pVaddr := 0x1000, pFilesz := 0x100,
         pMemsz := 0x100 },
       { pType := PT_LOAD, pFlags := PF_R ||| PF_W, pOffset := 0x2000, pVaddr := 0x2000, pFilesz := 16, pMemsz := 16 }]
    shdrs := [], symtab, dynsym := [], relas }

private def word : X64StaticExtWord :=
  { static := "s", offset := 8, target := "f", symType := STT_FUNC, segFlags := PF_R ||| PF_X }

private def spec : X64ElfSpec :=
  { codeFns := [], rodataSecs := [], gotSyms := [], hiddenSyms := [],
    dataSecs := [("s", [.bytes (List.replicate 8 0), .sym "f"])] }

private def lay : X64ElfLayout :=
  { codeAddrs := [], instrSizes := [], rodataAddrs := [], gotAddrs := [], dataAddrs := [0x2000] }

private def ok (f : File) (w : X64StaticExtWord := word) (s : X64ElfSpec := spec) (l : X64ElfLayout := lay) : Bool :=
  (x64StaticExtWordCheck s f l w).isOk

/-- With a loader: the relocation to `f`, on `ET_DYN` and `ET_EXEC`; on `ET_EXEC` also the file's bytes alone. -/
theorem loader_accepts :
    ok (file ET_DYN true [rela 0x1010]) = true ∧ ok (file ET_EXEC true [rela 0x1010]) = true ∧
    ok (file ET_EXEC true [] (held := 0x10)) = true := by
  decide +kernel

/-- Without one: the file's bytes of an `ET_EXEC`; a relocation is refused, and so is every `ET_DYN`. -/
theorem no_loader :
    ok (file ET_EXEC false [] (held := 0x10)) = true ∧ ok (file ET_EXEC false [rela 0x1010] (held := 0x10)) = false ∧
    ok (file ET_DYN false [rela 0x1010]) = false ∧ ok (file ET_DYN false [] (held := 0x10)) = false := by
  decide +kernel

/-- A changed word: another address, another function, no relocation, two, another type, bytes that differ. -/
theorem refuses_word :
    ok (file ET_DYN true [rela 0x1011]) = false ∧ ok (file ET_DYN true [rela 0x1000]) = false ∧
    ok (file ET_DYN true [] (held := 0x10)) = false ∧ ok (file ET_DYN true [rela 0x1010, rela 0x1010]) = false ∧
    ok (file ET_DYN true [rela 0x1010 0x2004]) = false ∧
    ok (file ET_DYN true [rela 0x1010 (rType := R_X86_64_64)]) = false ∧
    ok (file ET_EXEC true [] (held := 0x11)) = false := by
  decide +kernel

/-- A wrong target: `f` missing from `.symtab`, there twice (at one address too), undefined, of another type, or in the
writable segment. -/
theorem refuses_target :
    ok (file ET_DYN true [rela 0x1010] (symtab := [])) = false ∧
    ok (file ET_DYN true [rela 0x1010] (symtab := [sym "f" 0x1010, sym "f" 0x1010])) = false ∧
    ok (file ET_DYN true [rela 0x1010] (symtab := [sym "f" 0x1010 (shndx := SHN_UNDEF)])) = false ∧
    ok (file ET_DYN true [rela 0x1010] (symtab := [sym "f" 0x1010 STT_OBJECT])) = false ∧
    ok (file ET_DYN true [rela 0x2000] (symtab := [sym "f" 0x2000])) = false := by
  decide +kernel

/-- A listed word that is not the static's: another static, offset or symbol; and a target that a checked
section defines. -/
theorem refuses_entry :
    ok (file ET_DYN true [rela 0x1010]) { word with static := "t" } = false ∧
    ok (file ET_DYN true [rela 0x1010]) { word with offset := 0 } = false ∧
    ok (file ET_DYN true [rela 0x1010]) { word with offset := 9 } = false ∧
    ok (file ET_DYN true [rela 0x1010]) { word with target := "g" } = false ∧
    ok (file ET_DYN true [rela 0x1010]) word { spec with rodataSecs := [("f", [0])] }
      { lay with rodataAddrs := [0x1010] } = false := by
  decide +kernel

/-- `verifyX64ElfBytes` finds an address for a listed word alone: `allowExt` does not count. -/
theorem listed_only :
    x64StaticExtAddr { spec with staticExtWords := [word] } (file ET_DYN true []) "s" 8 "f" = some 0x1010 ∧
    x64StaticExtAddr { spec with staticExtWords := [word] } (file ET_DYN true []) "s" 0 "f" = none ∧
    x64StaticExtAddr { spec with allowExt := fun _ => true } (file ET_DYN true []) "s" 8 "f" = none := by
  decide +kernel

end NativeRustcX64.StaticExtTest
