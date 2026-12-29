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
theorem wave0_def : wave0 = img imgTree imgSize := rfl
theorem of_size (bs : ByteArray) : (Rd.of bs).size = bs.size := rfl
theorem size0 : r0.size = wave0.size := by rw [← rd0, of_size]

-- The elaborator shall not evaluate the image: these names stay closed for it (the kernel is not affected).
attribute [local irreducible] imgTree r0 wave0 sh0 sec0 strs0 st0 dy0 relT dynW P.parseSymsAux P.parseDynamic
  P.collectSymtab P.parseShdrsAux P.parsePhdrsAux P.parseEhdr P.parseDynEntriesAux symAt0 raw0 rl0 dy0K

theorem getD_get {α : Type} {l : List α} {i : Nat} {d : α} (h : Nat.blt i l.length = true) : l[i]? = some (l.getD i d) := by
  rw [Nat.blt_eq] at h
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem syms0 : parseSymsAux wave0 sec0.shOffset strs0.shOffset strs0.shSize (sec0.shSize / 24) 0 [] = .ok st0 := by
  rw [P.parseSymsAux_eq, rd0, st0_def]
  exact isOk_eq pSt

theorem collect0 : P.collectSymtab r0 sh0 = .ok st0 := by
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

/-- **What the trusted parser returns on the image.** -/
theorem parse0 : NativeRustc.Binary.Elf64.parse wave0 = .ok elf0 := by
  have h6 := collect0
  have h7 := (dyn_eq eh0 ph0 sh0).trans dyn_ok
  unfold elf0
  rw [sh0_def] at h6 h7 ⊢
  refine parse_of rd0 (okEq_eq pEh) pHd (okEq_eq pPh) (okEq_eq pSh) (of_decide_eq_true pStr) h6 h7 ?_
  rw [List.all_eq_true]
  intro x hx
  have := List.all_eq_true.mp pW x hx
  rw [eq_of_beq (and_split this).1]
  rfl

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

theorem es0_def : es0 = val (P.parseDynEntriesAux r0 dynPh.pOffset (dynPh.pFilesz / 16) 0 []) [] := rfl

theorem entries_of {f : File} {ph : Phdr} {es : List (UInt64 × UInt64)}
    (h1 : f.phdrs.find? (·.pType == PT_DYNAMIC) = some ph)
    (h2 : parseDynEntriesAux f.bytes ph.pOffset (ph.pFilesz / 16) 0 [] = .ok es) : f.dynEntries = some es := by
  unfold File.dynEntries
  rw [h1]
  dsimp only
  rw [h2]

theorem now_of {f : File} {es : List (UInt64 × UInt64)} (h : f.dynEntries = some es) :
    f.bindsNow = es.any fun (tag, val) => tag == DT_BIND_NOW || (tag == DT_FLAGS && (val &&& DF_BIND_NOW) != 0) ||
      (tag == DT_FLAGS_1 && (val &&& DF_1_NOW) != 0) := by
  unfold File.bindsNow
  rw [h]

attribute [local irreducible] es0 dynPh

theorem entries0 : elf0.dynEntries = some es0 := by
  have h := and_split pEs
  have hf : elf0.phdrs.find? (·.pType == PT_DYNAMIC) = some dynPh := by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h.2
    exact hp.trans (congrArg some (by unfold dynPh; rw [hp]; rfl))
  refine entries_of hf ?_
  change parseDynEntriesAux wave0 _ _ _ _ = _
  rw [P.parseDynEntriesAux_eq, rd0, es0_def]
  exact isOk_eq h.1

theorem now0 : elf0.bindsNow = true := by
  rw [now_of entries0]
  exact pNow

theorem img0 : Img elf0 imgTree imgSize B0 where
  bytes := wave0_def
  width r (hr : r ∈ rl0) := by
    have := List.all_eq_true.mp pW r hr
    exact eq_of_beq (and_split this).1
  above r (hr : r ∈ rl0) := by
    have := List.all_eq_true.mp pW r hr
    exact Nat.le_of_ble_eq_true (and_split this).2
  dyn := pDyn
  loader := by
    unfold File.runsWithoutLoader
    rw [show elf0.phdrs.any (·.pType == PT_INTERP) = true from pInt]
    rfl
  now := now0

#print axioms parse0
#print axioms img0

end Wave0.Cert
