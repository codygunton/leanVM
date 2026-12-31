module

public import ProverAsm.Runtime.X64.WordFast
public import ProverAsm.P02CertSrc.NamesFast
public import ProverAsm.Runtime.X64.Decoder.Reader
import ProverAsm.Heavy

/-!
# The symbols and the relocations of a file, by numbers

One entry of `.symtab`, `.dynsym` or a relocation table is 24 bytes: here one number `E`, whose parts are the entry's fields (`fld`). A name is
the number of its bytes, and `keyN` makes the number of the name from it, digit by digit.

- `symT`: the entries of `.symtab` are in the tree `M` of all symbols (`syms_of`: the parser accepts the table, and `M` has its rows).
- `dynT`: the entries of `.dynsym` have the literal names and sections (`dyns_of`).
- `relT`: the entries of a relocation table are the literal relocations (`rels_of`).

Each test goes from an index on, so a table can be cut (`symT_append`, `relT_append`).
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64

@[expose] public section

/-- The `b` bytes at the place `a` of `E`. -/
def fld (E a b : Nat) : Nat := E / 256 ^ a % 256 ^ b

/-- More than the number of any name of 1,024 characters. -/
def bigK : Nat := 1 <<< 9000

/-- The number of the ASCII name with the bytes `x`, up to the first zero byte. With no zero byte in the first `f`, or with another byte: at
least `bigK`. -/
def keyN : Nat → Nat → Nat
  | 0, _ => bigK
  | f + 1, x => bif Nat.beq (x % 256) 0 then 0 else bif Nat.ble 128 (x % 256) then bigK else
      x % 256 + 1 + 257 * force (x / 256) (keyN f)

/-- The same for the bytes `x` of a piece: past its `f` bytes, the number `c`. -/
def keyC (c : Nat) : Nat → Nat → Nat
  | 0, _ => c
  | f + 1, x => bif Nat.beq (x % 256) 0 then 0 else bif Nat.ble 128 (x % 256) then bigK else
      x % 256 + 1 + 257 * force (x / 256) (keyC c f)

/-- `keyN` of the `32 * m + e` bytes from `pos`, 32 bytes at a time: the kernel works on small numbers. -/
def keyP (t : NatTree) (e : Nat) : Nat → Nat → Nat
  | 0, pos => keyN e (numN t pos e)
  | m + 1, pos => keyC (keyP t e m (pos + 32)) 32 (numN t pos 32)

/-- The number of the name at `nm` in the string table `[str, str + sz)`. -/
def nameN (t : NatTree) (n str sz nm : Nat) : Nat :=
  bif Nat.blt nm sz && Nat.blt (str + nm) n then
    force (Nat.min 1024 (Nat.min (sz - nm) (n - (str + nm)))) fun f ↦ keyP t (f % 32) (f / 32) (str + nm)
  else 0

/-- The entry `E` of `.symtab` with the index `i` is in the tree. -/
def symRow (t : NatTree) (n str sz : Nat) (M : KTree) (i E : Nat) : Bool :=
  force (nameN t n str sz (fld E 0 4)) fun k ↦ Nat.blt k bigK && match M.get (k * 65536 + i) with
    | some (j, b) => Nat.beq j i && Nat.beq b (fld E 4 1 + 256 * (fld E 6 2 + 65536 * (fld E 16 8 + 2 ^ 64 * fld E 8 8)))
    | none => false

/-- The symbols from the index on, `r` of them, of the table at `sec`. -/
def symT (t : NatTree) (n sec str sz : Nat) (M : KTree) : Nat → Nat → Bool
  | 0, _ => true
  | r + 1, i => force (numN t (sec + i * 24) 24) (symRow t n str sz M i) && force (i + 1) (symT t n sec str sz M r)

/-- A symbol of `.dynsym`: the number of the name, and the section. -/
structure DSym where
  key : Nat
  shndx : Nat

def dynRow (t : NatTree) (n str sz : Nat) (d : DSym) (E : Nat) : Bool :=
  Nat.beq (nameN t n str sz (fld E 0 4)) d.key && Nat.blt d.key bigK && Nat.beq (fld E 6 2) d.shndx

def dynT (t : NatTree) (n sec str sz : Nat) : List DSym → Nat → Bool
  | [], _ => true
  | d :: ds, i => force (numN t (sec + i * 24) 24) (dynRow t n str sz d) && force (i + 1) (dynT t n sec str sz ds)

def relRow (r : Rela) (E : Nat) : Bool :=
  Nat.beq (fld E 0 8) r.offset && Nat.beq (fld E 8 4) r.rType.toNat && Nat.beq (fld E 12 4) r.symIdx.toNat &&
    Nat.beq (fld E 16 8) r.addend.toBitVec.toNat

/-- The relocations from the index on, of the table at `sec`. -/
def relT (t : NatTree) (sec : Nat) : List Rela → Nat → Bool
  | [], _ => true
  | r :: rs, i => force (numN t (sec + i * 24) 24) (relRow r) && force (i + 1) (relT t sec rs)

/-- What the tests keep of a symbol of `.dynsym`. -/
def dsymOf (s : NativeRustc.Binary.Elf64.Sym) : DSym := ⟨labelKey s.name, s.shndx.toNat⟩

end

public section

variable {t : NatTree} {n sec str sz : Nat} {M : KTree}

/-! ## Names -/

/-- A chain of ASCII bytes is a string. -/
theorem ascii_str {l : List UInt8} (h : ∀ b ∈ l, b.toNat < 128) :
    ∃ s : String, String.fromUTF8? (ByteArray.mk l.toArray) = some s ∧ labelKey s = encBytes l := by
  have enc : ∀ {l : List UInt8}, (∀ b ∈ l, b.toNat < 128) →
      (List.utf8Encode (l.map fun b ↦ Char.ofNat b.toNat)).data.toList = l := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons b l ih =>
      intro h
      have hb := h b List.mem_cons_self
      have key : ∀ m < 128, (Char.ofNat m).utf8Size = 1 ∧ (Char.ofNat m).val.toUInt8.toNat = m := by decide
      obtain ⟨c1, c2⟩ := key _ hb
      rw [List.map_cons, List.utf8Encode_cons, List.utf8Encode_singleton, String.utf8EncodeChar_eq_singleton c1]
      have ih := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
      simp only [ByteArray.data_append, Array.toList_append, List.data_toByteArray, List.cons_append, List.nil_append, ih]
      rw [UInt8.toNat_inj.mp c2]
  let s := String.ofList (l.map fun b ↦ Char.ofNat b.toNat)
  have e : s.toByteArray.data.toList = l := by
    rw [String.toByteArray_ofList]
    exact enc h
  have e' : s.toByteArray = ByteArray.mk l.toArray := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [e]
  refine ⟨s, ?_, by rw [labelKey, e]⟩
  rw [← e']
  unfold String.fromUTF8?
  rw [dite_eq_left s.isValidUTF8]
  rfl

theorem cstr_key : ∀ {f fuel pos : Nat} {acc : List UInt8}, f ≤ fuel → pos + f ≤ n → keyN f (wordF t f pos) < bigK →
    ∃ l, readCStrBytesAux (img t n) pos fuel acc = acc.reverse ++ l ∧ encBytes l = keyN f (wordF t f pos) ∧ ∀ b ∈ l, b.toNat < 128
  | 0, _, _, _, _, _, h => absurd h (Nat.lt_irrefl _)
  | f + 1, 0, _, _, hf, _, _ => absurd hf (Nat.not_succ_le_zero _)
  | f + 1, fuel + 1, pos, acc, hf, hn, h => by
    have hb := byteN_lt t pos
    have hm : wordF t (f + 1) pos % 256 = byteN t pos := by rw [wordF]; omega
    have hd : wordF t (f + 1) pos / 256 = wordF t f (pos + 1) := by rw [wordF]; omega
    unfold keyN at h ⊢
    rw [hm, hd, force_eq] at h ⊢
    unfold readCStrBytesAux
    rw [dite_eq_left (by rw [img_size]; omega)]
    dsimp only
    rw [get_img]
    cases h0 : Nat.beq (byteN t pos) 0 with
    | true =>
      have : imgByte t pos = 0 := UInt8.toNat_inj.mp (by rw [imgByte_toNat, Nat.eq_of_beq_eq_true h0]; rfl)
      rw [this]
      exact ⟨[], by simp, rfl, by simp⟩
    | false =>
      have hne : ¬ imgByte t pos = 0 := fun e ↦ by
        have : byteN t pos = 0 := by rw [← imgByte_toNat, e]; rfl
        rw [this] at h0
        cases h0
      rw [h0, Bool.cond_false] at h
      rw [Bool.cond_false]
      cases h1 : Nat.ble 128 (byteN t pos) with
      | true =>
        rw [h1, Bool.cond_true] at h
        exact absurd h (Nat.lt_irrefl _)
      | false =>
        rw [h1, Bool.cond_false] at h
        rw [Bool.cond_false]
        obtain ⟨l, h2, h3, h4⟩ := cstr_key (acc := imgByte t pos :: acc) (Nat.le_of_succ_le_succ hf) (by omega)
          (show keyN f (wordF t f (pos + 1)) < bigK by omega)
        rw [ite_eq_right (by simpa using hne), h2]
        refine ⟨imgByte t pos :: l, by simp, by rw [encBytes, h3, imgByte_toNat], fun b hb ↦ ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · rw [imgByte_toNat]
          exact Nat.lt_of_not_le fun hc ↦ by
            rw [Nat.ble_eq.mpr hc] at h1
            cases h1
        · exact h4 b hb

private theorem keyC_eq {f : Nat} : ∀ {a pos : Nat},
    keyC (keyN f (wordF t f (pos + a))) a (wordF t a pos) = keyN (a + f) (wordF t (a + f) pos)
  | 0, pos => by rw [keyC, Nat.zero_add, Nat.add_zero]
  | a + 1, pos => by
    have hb := byteN_lt t pos
    have hm : ∀ k, wordF t (k + 1) pos % 256 = byteN t pos := fun k ↦ by rw [wordF]; omega
    have hd : ∀ k, wordF t (k + 1) pos / 256 = wordF t k (pos + 1) := fun k ↦ by rw [wordF]; omega
    rw [show a + 1 + f = (a + f) + 1 by omega, keyC, keyN, hm, hm, hd, hd, force_eq, force_eq, ← keyC_eq (a := a) (pos := pos + 1),
      show pos + (a + 1) = pos + 1 + a by omega]

theorem keyP_eq {e : Nat} (he : e < 32) : ∀ {m pos : Nat}, keyP t e m pos = keyN (32 * m + e) (wordF t (32 * m + e) pos)
  | 0, pos => by rw [keyP, num_word t _ (by omega), Nat.mul_zero, Nat.zero_add]
  | m + 1, pos => by
    rw [keyP, keyP_eq he, num_word t _ (by decide), keyC_eq, show 32 * (m + 1) + e = 32 + (32 * m + e) by omega]

theorem name_of {nm : Nat} (h : nameN t n str sz nm < bigK) :
    ∃ s, String.fromUTF8? (ByteArray.mk (readCStrBytes (img t n) str sz nm).toArray) = some s ∧ labelKey s = nameN t n str sz nm := by
  unfold nameN at h ⊢
  unfold readCStrBytes
  rw [img_size]
  cases hc : Nat.blt nm sz && Nat.blt (str + nm) n with
  | false =>
    have : ¬ ((decide (nm < sz) && decide (str + nm < n)) = true) := fun hd ↦ by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      rw [Nat.blt_eq.mpr hd.1, Nat.blt_eq.mpr hd.2] at hc
      cases hc
    rw [ite_eq_right this]
    obtain ⟨s, h1, h2⟩ := ascii_str (l := []) (by simp)
    exact ⟨s, h1, h2⟩
  | true =>
    rw [hc, Bool.cond_true, force_eq] at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at hc
    rw [Bool.cond_true, force_eq]
    rw [ite_eq_left (by simp [hc.1, hc.2])]
    rw [keyP_eq (Nat.mod_lt _ (by decide)), Nat.div_add_mod] at h ⊢
    have h1 : Nat.min 1024 (Nat.min (sz - nm) (n - (str + nm))) ≤ sz - nm :=
      Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
    have h2 : Nat.min 1024 (Nat.min (sz - nm) (n - (str + nm))) ≤ n - (str + nm) :=
      Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    obtain ⟨l, h3, h4, h5⟩ := cstr_key (n := n) (acc := []) h1 (Nat.le_trans (Nat.add_le_add_left h2 _) (by omega)) h
    obtain ⟨s, h6, h7⟩ := ascii_str h5
    rw [h3, List.reverse_nil, List.nil_append]
    exact ⟨s, h6, h7.trans h4⟩

/-! ## Entries -/

theorem fld_num {o a b : Nat} (h : a + b ≤ 24) : numN t (o + a) b = fld (numN t o 24) a b := num_field t o h (by decide)

/-- **One step of the symbols' parser.** -/
theorem sym_step {i r : Nat} {acc : List NativeRustc.Binary.Elf64.Sym} (hb : sec + i * 24 + 24 ≤ n) {E : Nat}
    (hE : numN t (sec + i * 24) 24 = E) (hk : nameN t n str sz (fld E 0 4) < bigK) :
    ∃ s : NativeRustc.Binary.Elf64.Sym,
      parseSymsAux (img t n) sec str sz (r + 1) i acc = parseSymsAux (img t n) sec str sz r (i + 1) (s :: acc) ∧
      labelKey s.name = nameN t n str sz (fld E 0 4) ∧ s.info.toNat = fld E 4 1 ∧ s.shndx.toNat = fld E 6 2 ∧
      s.value = fld E 8 8 ∧ s.size = fld E 16 8 := by
  subst hE
  obtain ⟨v0, r0, e0⟩ := read32 (t := t) (n := n) (o := sec + i * 24) (by omega)
  obtain ⟨v6, r6, e6⟩ := read16 (t := t) (n := n) (o := sec + i * 24 + 6) (by omega)
  obtain ⟨v8, r8, e8⟩ := read64 (t := t) (n := n) (o := sec + i * 24 + 8) (by omega)
  obtain ⟨v16, r16, e16⟩ := read64 (t := t) (n := n) (o := sec + i * 24 + 16) (by omega)
  have r4 := read8 (t := t) (n := n) (o := sec + i * 24 + 4) (by omega)
  have r5 := read8 (t := t) (n := n) (o := sec + i * 24 + 5) (by omega)
  have e0 : v0.toNat = fld (numN t (sec + i * 24) 24) 0 4 := e0.trans (fld_num (o := sec + i * 24) (a := 0) (by decide))
  rw [← e0] at hk ⊢
  obtain ⟨s, h1, h2⟩ := name_of hk
  refine ⟨_, by rw [parseSymsAux]; dsimp only; rw [r0, r4, r5, r6, r8, r16], ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [h1]
    exact h2
  · exact (byte_num _).trans (fld_num (by decide))
  · exact e6.trans (fld_num (by decide))
  · exact e8.trans (fld_num (by decide))
  · exact e16.trans (fld_num (by decide))

/-- **The parser accepts the table, and the tree has its rows.** -/
theorem syms_of : ∀ {r i : Nat} {acc : List NativeRustc.Binary.Elf64.Sym}, sec + (i + r) * 24 ≤ n → symT t n sec str sz M r i = true →
    ∃ l, parseSymsAux (img t n) sec str sz r i acc = .ok (acc.reverse ++ l) ∧ l.length = r ∧ passOk M i (symRows i l) = true ∧
      ∀ s ∈ l, s.size < 2 ^ 64
  | 0, i, acc, _, _ => ⟨[], by rw [parseSymsAux, List.append_nil]; rfl, rfl, rfl, by simp⟩
  | r + 1, i, acc, hn, h => by
    unfold symT at h
    rw [force_eq, force_eq, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    unfold symRow at h1
    rw [force_eq, Bool.and_eq_true, Nat.blt_eq] at h1
    obtain ⟨h1, h3⟩ := h1
    obtain ⟨s, p1, p2, p3, p4, p5, p6⟩ := sym_step (acc := acc) (r := r) (by omega) rfl h1
    obtain ⟨l, q1, q2, q3, q4⟩ := syms_of (acc := s :: acc) (by omega) h2
    refine ⟨s :: l, by rw [p1, q1, List.reverse_cons, List.append_assoc]; rfl, by rw [List.length_cons, q2], ?_, fun x hx ↦ ?_⟩
    · unfold symRows passOk
      rw [q3, Bool.and_true, p2]
      unfold packS
      rw [p3, p4, p5, p6]
      exact h3
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [p6]
        exact Nat.mod_lt _ (by decide)
      · exact q4 x hx

theorem symT_append : ∀ {a b i : Nat}, symT t n sec str sz M a i = true → symT t n sec str sz M b (i + a) = true →
    symT t n sec str sz M (a + b) i = true
  | 0, b, i, _, h => by rwa [Nat.zero_add]
  | a + 1, b, i, h, h' => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    unfold symT at h ⊢
    rw [force_eq, force_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, symT_append h.2 (by rwa [show i + 1 + a = i + (a + 1) by omega])⟩

theorem dyns_of : ∀ {ds : List DSym} {i : Nat} {acc : List NativeRustc.Binary.Elf64.Sym}, sec + (i + ds.length) * 24 ≤ n →
    dynT t n sec str sz ds i = true →
    ∃ l, parseSymsAux (img t n) sec str sz ds.length i acc = .ok (acc.reverse ++ l) ∧ l.map dsymOf = ds
  | [], i, acc, _, _ => ⟨[], by rw [List.length_nil, parseSymsAux, List.append_nil]; rfl, rfl⟩
  | d :: ds, i, acc, hn, h => by
    unfold dynT at h
    rw [force_eq, force_eq, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    simp only [dynRow, Bool.and_eq_true, Nat.blt_eq] at h1
    obtain ⟨⟨h1, h3⟩, h4⟩ := h1
    have h1 := Nat.eq_of_beq_eq_true h1
    rw [List.length_cons] at hn ⊢
    obtain ⟨s, p1, p2, -, p4, -⟩ := sym_step (acc := acc) (r := ds.length) (i := i) (by omega) rfl (h1 ▸ h3)
    obtain ⟨l, q1, q2⟩ := dyns_of (acc := s :: acc) (by omega) h2
    refine ⟨s :: l, by rw [p1, q1, List.reverse_cons, List.append_assoc]; rfl, ?_⟩
    rw [List.map_cons, q2, dsymOf, p2, p4, h1, Nat.eq_of_beq_eq_true h4]

/-- **The parser gives the literal relocations.** -/
theorem rels_of : ∀ {rs : List Rela} {i : Nat} {acc : List Rela}, sec + (i + rs.length) * 24 ≤ n → relT t sec rs i = true →
    parseRelasAux (img t n) sec rs.length i acc = .ok (acc.reverse ++ rs)
  | [], i, acc, _, _ => by rw [List.length_nil, parseRelasAux, List.append_nil]; rfl
  | x :: rs, i, acc, hn, h => by
    unfold relT at h
    rw [force_eq, force_eq, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    simp only [relRow, Bool.and_eq_true] at h1
    obtain ⟨⟨⟨h1, h3⟩, h4⟩, h5⟩ := h1
    rw [List.length_cons] at hn ⊢
    obtain ⟨v0, r0, e0⟩ := read64 (t := t) (n := n) (o := sec + i * 24) (by omega)
    obtain ⟨v8, r8, e8⟩ := read64 (t := t) (n := n) (o := sec + i * 24 + 8) (by omega)
    obtain ⟨v16, r16, e16⟩ := read64 (t := t) (n := n) (o := sec + i * 24 + 16) (by omega)
    have e0 : v0.toNat = x.offset := (e0.trans (fld_num (o := sec + i * 24) (a := 0) (by decide))).trans (Nat.eq_of_beq_eq_true h1)
    have lo : v8.toUInt32 = x.rType := UInt32.toNat_inj.mp (by
      rw [UInt64.toNat_toUInt32, ← Nat.eq_of_beq_eq_true h3, ← fld_num (by decide), e8]
      have k := num_field t (sec + i * 24 + 8) (a := 0) (b := 4) (c := 8) (by decide) (by decide)
      rw [Nat.pow_zero, Nat.div_one, Nat.add_zero] at k
      exact k.symm)
    have hi : (v8 >>> 32).toUInt32 = x.symIdx := UInt32.toNat_inj.mp (by
      rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, ← Nat.eq_of_beq_eq_true h4, ← fld_num (by decide), e8,
        show sec + i * 24 + 12 = sec + i * 24 + 8 + 4 from rfl, num_field t (sec + i * 24 + 8) (a := 4) (b := 4) (c := 8) (by decide) (by decide),
        Nat.shiftRight_eq_div_pow]
      rfl)
    have ad : Int64.ofBitVec v16.toBitVec = x.addend := by
      refine Int64.toBitVec_inj.mp (BitVec.toNat_inj.mp ?_)
      rw [← Nat.eq_of_beq_eq_true h5, ← fld_num (by decide), ← e16]
      rfl
    have r16' : readI64LE (img t n) (sec + i * 24 + 16) = some (Int64.ofBitVec v16.toBitVec) := by
      unfold readI64LE
      rw [r16]
      rfl
    rw [parseRelasAux]
    dsimp only
    rw [r0, r8, r16']
    dsimp only
    rw [e0, lo, hi, ad]
    exact (rels_of (acc := x :: acc) (by omega) h2).trans (by rw [List.reverse_cons, List.append_assoc]; rfl)

theorem relT_append : ∀ {a b : List Rela} {i : Nat}, relT t sec a i = true → relT t sec b (i + a.length) = true →
    relT t sec (a ++ b) i = true
  | [], _, _, _, h => h
  | x :: a, b, i, h, h' => by
    rw [List.cons_append]
    unfold relT at h ⊢
    rw [force_eq, force_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, relT_append h.2 (by rwa [show i + 1 + a.length = i + (x :: a).length by rw [List.length_cons]; omega])⟩

end

#guard_axioms syms_of
#guard_axioms dyns_of
#guard_axioms rels_of

end ProverAsm.Runtime.X64
