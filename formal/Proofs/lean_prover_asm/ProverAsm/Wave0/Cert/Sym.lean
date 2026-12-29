import ProverAsm.Wave0.Cert.Parse

/-!
# The symbol table on numbers

`symK` is a symbol with its name's key in place of the name. `syms_key`: the parsed table is a literal list of these, from
certificates of a few hundred symbols each (`symsOk`). `filter_key`: the checker's search for a name in the table is a
search for a key in the list; `defined_key`, `tlsValue_key`, `staticTarget_key`: the three searches it makes.
-/

namespace Wave0.Cert

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

abbrev ESym := NativeRustc.Binary.Elf64.Sym

structure SymK where
  key : Nat
  info : Nat
  shndx : Nat
  value : Nat
  size : Nat

def symK (s : ESym) : SymK := ⟨encBytes s.nameBytes, s.info.toNat, s.shndx.toNat, s.value, s.size⟩

/-! ## A name's key, read forwards -/

/-- The bytes that `readCStrBytesAux` adds. -/
noncomputable def cstrF (r : Rd) (pos : Nat) : Nat → List UInt8
  | 0 => []
  | fuel + 1 => if h : pos < r.size then
      if r.get pos h == 0 then [] else r.get pos h :: cstrF r (pos + 1) fuel else []

theorem cstr_eq {bs : ByteArray} : ∀ (fuel pos : Nat) (acc : List UInt8),
    readCStrBytesAux bs pos fuel acc = acc.reverse ++ cstrF (Rd.of bs) pos fuel
  | 0, _, _ => by simp [readCStrBytesAux, cstrF]
  | fuel + 1, pos, acc => by
    have hs : (Rd.of bs).size = bs.size := rfl
    unfold readCStrBytesAux cstrF
    by_cases h : pos < bs.size
    · have h' : pos < (Rd.of bs).size := h
      rw [dite_eq_left h, dite_eq_left h']
      have hg : (Rd.of bs).get pos h' = bs.get pos h := rfl
      rw [hg]
      dsimp only
      split
      · simp
      · rw [cstr_eq fuel (pos + 1), List.reverse_cons, List.append_assoc]
        rfl
    · have h' : ¬ pos < (Rd.of bs).size := h
      rw [dite_eq_right h, dite_eq_right h', List.append_nil]

/-- The key of the name at `pos`. -/
noncomputable def keyAt (r : Rd) (pos : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 => if h : pos < r.size then
      if Nat.beq (r.get pos h).toNat 0 then 0 else (r.get pos h).toNat + 1 + 257 * keyAt r (pos + 1) fuel else 0

theorem keyAt_eq (r : Rd) : ∀ fuel pos, keyAt r pos fuel = encBytes (cstrF r pos fuel)
  | 0, _ => rfl
  | fuel + 1, pos => by
    unfold keyAt cstrF
    split
    · rename_i h
      by_cases hb : r.get pos h = 0
      · rw [ite_eq_left (by rw [hb]; rfl), ite_eq_left (by simpa using hb)]
        rfl
      · have h1 : ¬ (Nat.beq (r.get pos h).toNat 0 = true) := fun e =>
          hb (UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true e))
        rw [ite_eq_right h1, ite_eq_right (by simpa using hb), keyAt_eq r fuel (pos + 1)]
        rfl
    · rfl

/-! ## The table, symbol by symbol -/

/-- What `parseSymsAux` reads for the symbol at `base`, with its name's key. -/
noncomputable def symAt (r : Rd) (base strOff strSize : Nat) : Option SymK :=
  match r.u32 base, r.u8 (base + 4), r.u16 (base + 6), r.u64 (base + 8), r.u64 (base + 16) with
  | some nm, some info, some shndx, some value, some size =>
    some ⟨if nm.toNat < strSize && strOff + nm.toNat < r.size then keyAt r (strOff + nm.toNat) (strSize - nm.toNat) else 0,
      info.toNat, shndx.toNat, value.toNat, size.toNat⟩
  | _, _, _, _, _ => none

theorem syms_at {bs : ByteArray} {sec str sz : Nat} : ∀ (rem idx : Nat) (acc l : List ESym),
    parseSymsAux bs sec str sz rem idx acc = .ok l → ∃ m, l = acc.reverse ++ m ∧ m.length = rem ∧
      ∀ i (hi : i < m.length), symAt (Rd.of bs) (sec + (idx + i) * 24) str sz = some (symK m[i])
  | 0, idx, acc, l, h => by
    simp only [parseSymsAux, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨[], by simp [h], rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | rem + 1, idx, acc, l, h => by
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
      obtain ⟨m, rfl, hm, hs⟩ := syms_at rem (idx + 1) _ l h
      refine ⟨_ :: m, by rw [List.reverse_cons, List.append_assoc]; rfl, by simp [hm], fun i hi => ?_⟩
      cases i with
      | zero =>
        rw [Nat.add_zero, List.getElem_cons_zero]
        have f1 : (Rd.of bs).u32 (sec + idx * 24) = some nm := e1
        have f2 : (Rd.of bs).u8 (sec + idx * 24 + 4) = some info := e2
        have f4 : (Rd.of bs).u16 (sec + idx * 24 + 6) = some shndx := e4
        have f5 : (Rd.of bs).u64 (sec + idx * 24 + 8) = some value := e5
        have f6 : (Rd.of bs).u64 (sec + idx * 24 + 16) = some size := e6
        unfold symAt
        rw [f1, f2, f4, f5, f6]
        have hk : (if nm.toNat < sz && str + nm.toNat < (Rd.of bs).size then
            keyAt (Rd.of bs) (str + nm.toNat) (sz - nm.toNat) else 0) = encBytes (readCStrBytes bs str sz nm.toNat) := by
          unfold readCStrBytes
          have hz : (Rd.of bs).size = bs.size := rfl
          rw [hz]
          split
          · rw [keyAt_eq, cstr_eq]
            rfl
          · rfl
        dsimp only
        rw [hk]
        rfl
      | succ i =>
        have := hs i (by simpa using hi)
        rw [List.getElem_cons_succ, ← this]
        congr 2
        omega

def SymK.beq (a b : SymK) : Bool :=
  Nat.beq a.key b.key && Nat.beq a.info b.info && Nat.beq a.shndx b.shndx && Nat.beq a.value b.value && Nat.beq a.size b.size

theorem SymK.beq_eq {a b : SymK} (h : a.beq b = true) : a = b := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  simp only [SymK.beq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4,
    Nat.eq_of_beq_eq_true h5]

/-- The symbols from the index `idx` on are `ks`. -/
noncomputable def symsOk (r : Rd) (sec str sz : Nat) : Nat → List SymK → Bool
  | _, [] => true
  | idx, k :: ks => (match symAt r (sec + idx * 24) str sz with
      | some s => s.beq k
      | none => false) && symsOk r sec str sz (idx + 1) ks

theorem symsOk_get {r : Rd} {sec str sz : Nat} : ∀ {ks : List SymK} {idx : Nat}, symsOk r sec str sz idx ks = true →
    ∀ i (hi : i < ks.length), symAt r (sec + (idx + i) * 24) str sz = some ks[i]
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | k :: ks, idx, h, i, hi => by
    simp only [symsOk, Bool.and_eq_true] at h
    cases i with
    | zero =>
      have h1 := h.1
      split at h1
      · rename_i s e
        rw [Nat.add_zero, e, SymK.beq_eq h1]
        rfl
      · cases h1
    | succ i =>
      rw [List.getElem_cons_succ, ← symsOk_get h.2 i (by simpa using hi)]
      congr 2
      omega

theorem symsOk_append {r : Rd} {sec str sz : Nat} : ∀ {a b : List SymK} {idx : Nat}, symsOk r sec str sz idx a = true →
    symsOk r sec str sz (idx + a.length) b = true → symsOk r sec str sz idx (a ++ b) = true
  | [], _, _, _, h => h
  | k :: a, b, idx, h1, h2 => by
    simp only [symsOk, Bool.and_eq_true] at h1
    simp only [List.cons_append, symsOk, Bool.and_eq_true]
    exact ⟨h1.1, symsOk_append h1.2 (by rw [List.length_cons] at h2; rwa [Nat.add_right_comm])⟩

/-- **The parsed symbols are the literal ones.** -/
theorem syms_key {bs : ByteArray} {r : Rd} (hr : Rd.of bs = r) {sec str sz cnt : Nat} {l : List ESym} {ks : List SymK}
    (h : parseSymsAux bs sec str sz cnt 0 [] = .ok l) (hk : symsOk r sec str sz 0 ks = true) (hc : ks.length = cnt) :
    l.map symK = ks := by
  subst hr
  obtain ⟨m, rfl, hm, hs⟩ := syms_at cnt 0 [] l h
  apply List.ext_getElem
  · rw [List.length_map, hm, hc]
  · intro i h1 h2
    rw [List.length_map] at h1
    rw [List.getElem_map]
    exact Option.some.inj ((hs i h1).symm.trans (symsOk_get hk i h2))

/-! ## The checker's searches -/

theorem natBeq {a b : Nat} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem name_key (s : ESym) (l : Label) : (s.nameBytes == l.toUTF8.data.toList) = Nat.beq (symK s).key (labelKey l) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, natBeq]
  exact ⟨fun h => congrArg encBytes h, fun h => encBytes_inj h⟩

variable {st : List ESym} {ks : List SymK}

theorem filter_key (h : st.map symK = ks) (l : Label) :
    (st.filter fun s => s.nameBytes == l.toUTF8.data.toList).map symK = ks.filter fun k => Nat.beq k.key (labelKey l) := by
  subst h
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro s _
  exact name_key s l

/-- The address of a name that the table defines once, or at one address. -/
def definedK (ks : List SymK) (key : Nat) : Option Nat :=
  match (ks.filter fun k => Nat.beq k.key key && !Nat.beq k.shndx 0 && Nat.blt k.shndx 0xFF00 &&
      !Nat.beq (k.info % 16) 6).map (·.value) with
  | [] => none
  | v :: vs => if vs.all (Nat.beq · v) then some v else none

theorem and15 (x : UInt8) : (x &&& 0xF).toNat = x.toNat % 16 := by
  rw [UInt8.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

theorem info_key (s : ESym) : ((s.info &&& 0xF) != STT_TLS) = !Nat.beq ((symK s).info % 16) 6 := by
  rw [Bool.eq_iff_iff, bne_iff_ne, Bool.not_eq_true', ← Bool.not_eq_true, natBeq]
  refine not_congr ?_
  rw [← UInt8.toNat_inj, and15]
  rfl

theorem shndx_key (s : ESym) : (s.shndx != SHN_UNDEF) = !Nat.beq (symK s).shndx 0 := by
  rw [Bool.eq_iff_iff, bne_iff_ne, Bool.not_eq_true', ← Bool.not_eq_true, natBeq]
  refine not_congr ?_
  rw [← UInt16.toNat_inj]
  rfl

theorem reserve_key (s : ESym) : decide (s.shndx < SHN_LORESERVE) = Nat.blt (symK s).shndx 0xFF00 := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq, UInt16.lt_iff_toNat_lt]
  rfl

theorem defined_key {f : File} (h : f.symtab.map symK = ks) (l : Label) :
    f.definedSymAddr? l = definedK ks (labelKey l) := by
  have e : (f.symtab.filter fun s => s.nameBytes == l.toUTF8.data.toList && s.shndx != SHN_UNDEF &&
      s.shndx < SHN_LORESERVE && (s.info &&& 0xF) != STT_TLS).map (·.value) =
      (ks.filter fun k => Nat.beq k.key (labelKey l) && !Nat.beq k.shndx 0 && Nat.blt k.shndx 0xFF00 &&
        !Nat.beq (k.info % 16) 6).map (·.value) := by
    subst h
    rw [List.filter_map, List.map_map]
    congr 1
    apply List.filter_congr
    intro s _
    simp only [Function.comp_apply]
    rw [name_key, shndx_key, reserve_key, info_key]
  unfold File.definedSymAddr? definedK
  dsimp only
  rw [e]
  cases (ks.filter fun k => Nat.beq k.key (labelKey l) && !Nat.beq k.shndx 0 && Nat.blt k.shndx 0xFF00 &&
      !Nat.beq (k.info % 16) 6).map (·.value) with
  | nil => rfl
  | cons v vs =>
    have : vs.all (· == v) = vs.all (Nat.beq · v) := by
      congr 1
    simp only [this]

/-- The one symbol of a name. -/
theorem single_key (h : st.map symK = ks) (l : Label) {k : SymK}
    (hk : (ks.filter fun k => Nat.beq k.key (labelKey l)) = [k]) :
    ∃ s, (st.filter fun s => s.nameBytes == l.toUTF8.data.toList) = [s] ∧ symK s = k := by
  have e := filter_key h l
  rw [hk] at e
  exact List.map_eq_singleton_iff.mp e

/-- The value of the thread-local with this key. -/
def tlsK (ks : List SymK) (key : Nat) : Option Nat :=
  match ks.filter fun k => Nat.beq k.key key with
  | [k] => if Nat.beq (k.info % 16) 6 && !Nat.beq k.shndx 0 && Nat.blt k.shndx 0xFF00 then some k.value else none
  | _ => none

theorem tlsValue_key {bs : ByteArray} {f : File} (hp : NativeRustc.Binary.Elf64.parse bs = .ok f)
    (h : f.symtab.map symK = ks) (l : Label) {v : Nat} (hv : tlsK ks (labelKey l) = some v) :
    x64TlsSymValue bs l = some v := by
  unfold tlsK at hv
  split at hv
  · rename_i k hk
    obtain ⟨s, hs, rfl⟩ := single_key h l hk
    unfold x64TlsSymValue
    rw [hp]
    dsimp only
    rw [hs]
    dsimp only
    split at hv
    · rename_i hc
      cases hv
      have : x64SymIsDefinedTls s = true := by
        unfold x64SymIsDefinedTls
        rw [shndx_key, reserve_key]
        have hi := info_key s
        simp only [Bool.and_eq_true] at hc ⊢
        refine ⟨⟨?_, hc.1.2⟩, hc.2⟩
        rw [hc.1.1, Bool.not_true] at hi
        simpa using hi
      rw [this]
      rfl
    · cases hv
  · cases hv

end Wave0.Cert
