import ProverAsm.Wave0.Cert.ElfDyn

/-!
# `parse` of the image, by the kernel

`parse0`: the trusted parser returns `elf0` on the image's bytes. `sym0_key`, `dyn0_key`: its symbols are the literal ones.
`img0`: what the data checks need of it. These certificates use the image alone, no pinned list.
-/

namespace Wave0.Cert

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness

theorem sh0_def : sh0 = named r0 raw0 str0 := rfl
theorem sec0_def : sec0 = sh0.getD symAt0 str0 := rfl
theorem strs0_def : strs0 = sh0.getD sec0.shLink str0 := rfl
theorem st0_def : st0 = val (P.parseSymsAux r0 sec0.shOffset strs0.shOffset strs0.shSize (sec0.shSize / 24) 0 []) [] := rfl
theorem rd0 : Rd.of wave0 = r0 := img_rd imgTree imgSize
theorem size0 : r0.size = wave0.size := (congrArg Rd.size rd0).symm

-- The elaborator shall not evaluate the image: these names stay closed for it (the kernel is not affected).
attribute [local irreducible] imgTree r0 wave0 sh0 sec0 strs0 st0 dy0 relT dynW P.parseSymsAux P.parseDynamic
  P.collectSymtab P.parseShdrsAux P.parsePhdrsAux P.parseEhdr P.parseDynEntriesAux symAt0 raw0 rl0 dy0K

theorem getD_get {α : Type} {l : List α} {i : Nat} {d : α} (h : Nat.blt i l.length = true) : l[i]? = some (l.getD i d) := by
  rw [Nat.blt_eq] at h
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem dyn0_key : elf0.dynsym.map symK = dy0K := dyn_keys

/-! ## What the data checks need -/

noncomputable def dynPh : Phdr := (ph0.find? (·.pType == PT_DYNAMIC)).getD ⟨0, 0, 0, 0, 0, 0⟩
noncomputable def es0 : List (UInt64 × UInt64) := val (P.parseDynEntriesAux r0 dynPh.pOffset (dynPh.pFilesz / 16) 0 []) []

#kernel_true pEs : isOk (P.parseDynEntriesAux r0 dynPh.pOffset (dynPh.pFilesz / 16) 0 []) &&
  (ph0.find? (·.pType == PT_DYNAMIC)).isSome
#kernel_true pNow : es0.any fun (tag, val) => tag == DT_BIND_NOW || (tag == DT_FLAGS && (val &&& DF_BIND_NOW) != 0) ||
  (tag == DT_FLAGS_1 && (val &&& DF_1_NOW) != 0)
#kernel_true pDyn : eh0.eType == ET_DYN
#kernel_true pInt : ph0.any (·.pType == PT_INTERP)


end Wave0.Cert
