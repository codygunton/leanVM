import ProverAsm.Wave0.Cert.FinPlt

/-!
# `p02Check` from its parts, for any image
-/

namespace Wave0.Cert

noncomputable section

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host W0P02

/-- A parsed symbol's name is its bytes, decoded. -/
def NameOk (s : ESym) : Prop := s.name = (match String.fromUTF8? (ByteArray.mk s.nameBytes.toArray) with
  | some x => x
  | none => "")

theorem syms_name {bs : ByteArray} {sec str sz : Nat} : ∀ (rem idx : Nat) (acc l : List ESym), (∀ s ∈ acc, NameOk s) →
    parseSymsAux bs sec str sz rem idx acc = .ok l → ∀ s ∈ l, NameOk s
  | 0, idx, acc, l, ha, h => by
    simp only [parseSymsAux, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact fun s hs => ha s (List.mem_reverse.mp hs)
  | rem + 1, idx, acc, l, ha, h => by
    unfold parseSymsAux at h
    dsimp only at h
    cases e1 : readU32LE bs (sec + idx * 24) with
    | none => rw [e1] at h; cases h
    | some nm =>
    cases e2 : readU8 bs (sec + idx * 24 + 4) with
    | none => rw [e1, e2] at h; cases h
    | some info =>
    cases e3 : readU8 bs (sec + idx * 24 + 5) with
    | none => rw [e1, e2, e3] at h; cases h
    | some other =>
    cases e4 : readU16LE bs (sec + idx * 24 + 6) with
    | none => rw [e1, e2, e3, e4] at h; cases h
    | some shndx =>
    cases e5 : readU64LE bs (sec + idx * 24 + 8) with
    | none => rw [e1, e2, e3, e4, e5] at h; cases h
    | some value =>
    cases e6 : readU64LE bs (sec + idx * 24 + 16) with
    | none => rw [e1, e2, e3, e4, e5, e6] at h; cases h
    | some size =>
      rw [e1, e2, e3, e4, e5, e6] at h
      dsimp only at h
      refine syms_name rem (idx + 1) _ l (fun s hs => ?_) h
      rcases List.mem_cons.mp hs with rfl | hs
      · rfl
      · exact ha s hs

theorem name_of {s : ESym} {l : Label} (h : NameOk s) (hb : s.nameBytes = l.toUTF8.data.toList) : s.name = l := by
  unfold NameOk at h
  rw [h, hb, Array.toArray_toList]
  have e : String.fromUTF8? l.toByteArray = some l := by
    unfold String.fromUTF8?
    rw [dite_eq_left l.isValidUTF8]
    rfl
  rw [show ByteArray.mk l.toUTF8.data = l.toByteArray from rfl, e]

/-- The symbol `k` is the function `caller`, and holds the 5 bytes at `pc`. -/
def symOk (k : Option SymK) (caller : Label) (pc : Nat) : Bool :=
  k.any fun k => Nat.beq k.key (labelKey caller) && !Nat.beq k.shndx 0 && Nat.beq (k.info % 16) 2 && Nat.ble k.value pc &&
    Nat.ble (pc + 5) (k.value + k.size)

theorem sym_of {st : List ESym} {i : Nat} {caller : Label} {pc : Nat} (hn : ∀ s ∈ st, NameOk s)
    (h : symOk (st.map symK)[i]? caller pc = true) : ∃ s ∈ st, s.name = caller ∧ s.shndx ≠ SHN_UNDEF ∧
      s.info &&& 0xF = STT_FUNC ∧ s.value ≤ pc ∧ pc + 5 ≤ s.value + s.size := by
  rw [List.getElem?_map] at h
  cases e : st[i]? with
  | none => rw [e] at h; cases h
  | some s =>
    rw [e] at h
    simp only [symOk, Option.map_some, Option.any_some, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have hs := List.mem_of_getElem? e
    refine ⟨s, hs, name_of (hn s hs) (eq_of_beq ((name_key s caller).trans h1)), fun e => ?_, ?_, h4, h5⟩
    · have : (symK s).shndx = 0 := by
        change s.shndx.toNat = 0
        rw [e]
        rfl
      rw [this] at h2
      cases h2
    · apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_and]
      exact (Nat.and_two_pow_sub_one_eq_mod s.info.toNat 4).trans (Nat.eq_of_beq_eq_true h3)

noncomputable def callT (t : NatTree) (pc v : Nat) : Bool :=
  match P.decodeX64Instr (win t pc 5) 0 pc with
  | .ok (.regular .W64 .W64 (.call (.rel (.int64 x))), 5) => x == Int64.ofNat v
  | _ => false

variable {spec : X64ElfSpec} {elf : File} {lay : X64ElfLayout} {t : NatTree} {n B : Nat}

/-- One call: the entry's address in the label table, the caller's symbol, the bytes at `pc`. -/
theorem entry_of (hi : Img elf t n B) {plt : List (Label × Nat)} {T : KTree}
    (hl : (fun l => ((lay.labelTable spec ++ plt).find? (fun p => p.1 == l)).map (·.2)) = lkT T) {ks : List SymK}
    (hk : elf.symtab.map symK = ks) (hn : ∀ s ∈ elf.symtab, NameOk s) {entry caller : Label} {pc v i : Nat}
    (h1 : (lkT T entry == some v && (plt.find? fun p => p.1 == entry).isNone) = true)
    (h3 : symOk ks[i]? caller pc = true) (h4 : rxK (Nat.beq pc) elf.phdrs n pc 5 = true)
    (h5 : freeOf elf.relas B pc 5 = true) (h6 : callT t pc v = true) : entryCallOk spec elf lay entry caller pc = true := by
  obtain ⟨h1, h2⟩ := and_split h1
  have h := (congrFun hl entry).trans (eq_of_beq h1)
  rw [List.find?_append, Option.isNone_iff_eq_none.mp h2, Option.or_none] at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold entryCallOk
  rw [hp]
  dsimp only
  unfold rxK at h4
  split at h4
  swap
  · cases h4
  rename_i o f hq
  simp only [Bool.and_eq_true] at h4
  have ho := Nat.eq_of_beq_eq_true h4.1
  rw [← ho] at hq
  obtain ⟨hf, s, hs, hs'⟩ := place_facts hi hq
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, free_eq hi h5⟩, ?_⟩
  · subst hk
    obtain ⟨s, hs, h⟩ := sym_of hn h3
    exact List.any_eq_true.mpr ⟨s, hs, decide_eq_true h⟩
  · unfold File.isExecNonWritable
    rw [hf]
    dsimp only
    rw [h4.2.1, h4.2.2]
    rfl
  · unfold callAt
    rw [hs]
    dsimp only
    rw [P.decodeX64Instr_eq, slice_rd hs']
    exact h6

theorem image_of (hi : Img elf t n B) (h1 : (elf.phdrs.any (·.pType == PT_INTERP)) = true)
    (l1 : lay.codeAddrs.length = spec.codeFns.length) (l2 : lay.instrSizes.length = spec.codeFns.length)
    (hc : ∀ x ∈ (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes, aliasOk elf x.1.2 x.2.sum = true ∧
      tlsWalk elf x.1.2 x.1.1.2 x.2 = true)
    (hr : ∀ x ∈ spec.rodataSecs.zip lay.rodataAddrs, aliasK elf.phdrs n x.2 x.1.2.length = true)
    (hl : ∀ x ∈ spec.relroSecs.zip lay.relroAddrs, aliasK elf.phdrs n x.2 (sizeOf x.1.2) = true) :
    imageCheck spec elf lay = true := by
  unfold imageCheck
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨hi.dyn, hi.now⟩, h1⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [List.all_eq_true]
    intro i hx
    exact (hc _ (zip3_mem l1 l2 ("", []) 0 [] (List.mem_range.mp hx))).1
  · rw [List.all_eq_true]
    exact fun x hx => alias_eq hi (hr x hx)
  · rw [List.all_eq_true]
    exact fun x hx => alias_eq hi (hl x hx)
  · rw [List.all_eq_true]
    exact fun x hx => (hc x hx).2

theorem check_of {bs : ByteArray} {calls : Entry → CallSite} (hp : NativeRustc.Binary.Elf64.parse bs = .ok elf)
    (h1 : imageCheck pinnedSpec elf lay = true)
    (h2 : entryCallOk pinnedSpec elf lay Entry.prove.label (calls .prove).caller (calls .prove).pc = true)
    (h3 : entryCallOk pinnedSpec elf lay Entry.execute.label (calls .execute).caller (calls .execute).pc = true)
    (h4 : (calls .prove).pc ≠ (calls .execute).pc) (h5 : staticOk pinnedSpec lay ExecuteTableLabel 664 8 = true) :
    p02Check bs lay calls = true := by
  unfold p02Check
  rw [hp]
  dsimp only
  rw [h1, h2, h3, h5, decide_eq_false h4]
  rfl

end

end Wave0.Cert
