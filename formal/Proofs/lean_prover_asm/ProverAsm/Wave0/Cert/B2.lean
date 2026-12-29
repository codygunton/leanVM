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

theorem collect1 (syms0 : parseSymsAux wave0 sec0.shOffset strs0.shOffset strs0.shSize (sec0.shSize / 24) 0 [] = .ok st0) : P.collectSymtab r0 sh0 = .ok st0 := by
  obtain ⟨h, h5⟩ := and_split pS3
  obtain ⟨h, h4⟩ := and_split h
  obtain ⟨h, h3⟩ := and_split h
  obtain ⟨h1, h2⟩ := and_split h
  have h4 := Nat.le_of_ble_eq_true h4
  have h5 := Nat.le_of_ble_eq_true h5
  rw [size0] at h4 h5
  have hs : sh0 = sh0.take symAt0 ++ sec0 :: sh0.drop (symAt0 + 1) := by
    have h2' := (Nat.le_of_ble_eq_true h2 : symAt0 < sh0.length)
    have e : sec0 = sh0[symAt0] := by
      have := getD_get (d := str0) h2
      rw [List.getElem?_eq_getElem h2', ← sec0_def] at this
      exact (Option.some.inj this).symm
    rw [e, List.cons_getElem_drop_succ, List.take_append_drop]
  rw [← rd0, ← P.collectSymtab_eq, hs]
  refine collect_of pS1 pS2 ?_ ?_ h4 h5 syms0
  · simp only [bne, h1, Bool.not_true]
  · rw [← hs, strs0_def]
    exact getD_get h3


end Wave0.Cert
