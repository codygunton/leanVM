import ProverAsm.Wave0.Disc.Search
import Elf.X64.Low31
import Elf.X64.Ud2Size

/-!
# What an accepted layout gives of the tables' words, for the search

`found_of_verify`: from `verifyX64Elf spec bs lay = .ok ()`, for each word of a relocated table or of a static that names
a checked table: the search reads that table's address from it. No evaluation of the image.
-/

namespace Wave0.Disc

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

theorem ite_jp {ε β γ : Type} {c : Prop} {inst : Decidable c} {x : Except ε γ} {k : Except ε β} {b : β}
    (h : @ite _ c inst (x >>= fun _ => k) k = .ok b) : k = .ok b := by
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok h
    exact h
  · exact h

/-- A loop that returned has passed each element, at the state that the elements before it give. -/
theorem loop_inv {ε α β : Type} {f : α → β → Except ε (ForInStep β)} {g : β → α → β} {P : α → β → Prop}
    (hf : ∀ a b s, f a b = .ok s → s = .yield (g b a) ∧ P a b) : ∀ {l : List α} {b r : β}, forIn l b f = .ok r →
      ∀ p a q, l = p ++ a :: q → P a (p.foldl g b)
  | [], _, _, _, p, a, q, e => by cases p <;> cases e
  | x :: l, b, r, h, p, a, q, e => by
    rw [List.forIn_cons] at h
    obtain ⟨s, h1, h2⟩ := bind_ok h
    obtain ⟨rfl, hp⟩ := hf x b s h1
    cases p with
    | nil =>
      cases e
      exact hp
    | cons y p =>
      cases e
      exact loop_inv hf h2 p a q rfl

theorem fold_size (va : Nat) (p : List RelroItem) : p.foldl (fun o i => o + i.size) va = va + sizeL p := by
  induction p generalizing va with
  | nil => rfl
  | cons i p ih =>
    rw [List.foldl_cons, ih]
    simp [sizeL, Nat.add_assoc]

/-- What the check of an item of the relocated table at `va` gives, under the lookup `lk`. -/
def RelP (elf : File) (lk : Label → Option Nat) (va : Nat) (i : RelroItem) (o : Nat) : Prop :=
  match i with
  | .bytes _ => True
  | .sym l => ∀ a, lk l = some a → elf.resolveGotSlot o = .ok a
  | .rel32 l => ∀ a, lk l = some a →
      ∃ s, elf.vaddrToSlice o 4 = some s ∧ s.data.toList = le32Bytes (BitVec.ofInt 32 ((a : Int) - va))

def DatP (elf : File) (lk : Label → Option Nat) (i : RelroItem) (o : Nat) : Prop :=
  match i with
  | .sym l => ∀ a, lk l = some a → (elf.ehdr.eType == ET_DYN) = true → x64StaticWord elf o = .ok a
  | _ => True

/-- The checker's label lookup. -/
def lkOf (spec : X64ElfSpec) (lay : X64ElfLayout) (plt : List (Label × Nat)) (l : Label) : Option Nat :=
  ((lay.labelTable spec ++ plt).find? (fun p => p.1 == l)).map (·.2)

theorem bytes_words {spec : X64ElfSpec} {bs : ByteArray} {lay : X64ElfLayout} (h : verifyX64ElfBytes spec bs lay = .ok ()) :
    ∃ elf plt, NativeRustc.Binary.Elf64.parse bs = .ok elf ∧ x64PltTable spec elf = .ok plt ∧
      (∀ x ∈ spec.relroSecs.zip lay.relroAddrs, ∀ p i q, x.1.2 = p ++ i :: q →
        RelP elf (lkOf spec lay plt) x.2 i (x.2 + sizeL p)) ∧
      ∀ x ∈ spec.dataSecs.zip lay.dataAddrs, ∀ p i q, x.1.2 = p ++ i :: q → DatP elf (lkOf spec lay plt) i (x.2 + sizeL p) := by
  unfold verifyX64ElfBytes at h
  obtain ⟨elf, hp, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨plt, hplt, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  dsimp only at h
  have h := ite_jp h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, hrel, h⟩ := bind_ok h
  obtain ⟨_, hda, -⟩ := bind_ok h
  clear * - hp hplt hrel hda
  have key : ∀ {items : List RelroItem} {va r : Nat} {P : RelroItem → Nat → Prop} {I : RelroItem → Nat → Except String (ForInStep Nat)},
      forIn items va I = .ok r → (∀ i o s, I i o = .ok s → s = .yield (o + i.size) ∧ P i o) →
      ∀ p i q, items = p ++ i :: q → P i (va + sizeL p) := by
    intro items va r P I h1 hI p i q e
    have := loop_inv (g := fun o i => o + i.size) hI h1 p i q e
    rwa [fold_size] at this
  refine ⟨elf, plt, hp, hplt, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨p, q, e⟩ := List.append_of_mem hx
    refine loop_inv (g := fun _ _ => ()) (P := fun x _ => ∀ p i q, x.1.2 = p ++ i :: q →
      RelP elf (lkOf spec lay plt) x.2 i (x.2 + sizeL p)) (fun x _ s hs => ?_) hrel p x q e
    clear hrel hx e
    generalize hI : (forIn x.1.2 x.2 _ : Except String Nat) = R at hs
    simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hs
    cases R with
    | error _ =>
      exfalso
      (repeat' split at hs) <;> contradiction
    | ok r =>
      refine ⟨by (repeat' split at hs) <;> first | contradiction | (cases hs; rfl), ?_⟩
      clear hs
      refine key hI fun i o s h => ?_
      clear hI
      cases i with
      | bytes b => exact ⟨by simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h; (repeat' split at h) <;> first | contradiction | (cases h; rfl), trivial⟩
      | sym l =>
        dsimp only at h
        obtain ⟨v, hv, h⟩ := bind_ok h
        refine ⟨by simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h; (repeat' split at h) <;> first | contradiction | (cases h; rfl), fun a ha => ?_⟩
        unfold lkOf at ha
        rw [ha] at h
        dsimp only at h
        split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h
          cases ht
        · rename_i hne
          rw [hv]
          congr 1
          simpa using hne
      | rel32 l =>
        dsimp only at h
        refine ⟨by simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h; (repeat' split at h) <;> first | contradiction | (cases h; rfl), fun a ha => ?_⟩
        unfold lkOf at ha
        rw [ha] at h
        have h := ite_jp h
        cases hs : elf.vaddrToSlice o 4 with
        | none =>
          rw [hs] at h
          obtain ⟨_, ht, -⟩ := bind_ok h
          cases ht
        | some b =>
          rw [hs] at h
          dsimp only at h
          split at h
          · obtain ⟨_, ht, -⟩ := bind_ok h
            cases ht
          · rename_i hne
            exact ⟨b, rfl, by simpa using hne⟩
  · obtain ⟨p, q, e⟩ := List.append_of_mem hx
    refine loop_inv (g := fun _ _ => ()) (P := fun x _ => ∀ p i q, x.1.2 = p ++ i :: q →
      DatP elf (lkOf spec lay plt) i (x.2 + sizeL p)) (fun x _ s hs => ?_) hda p x q e
    clear hda hx e
    cases hm : loadedBytes elf x.2 (x.1.2.map RelroItem.size).sum with
    | none =>
      rw [hm] at hs
      obtain ⟨_, ht, -⟩ := bind_ok hs
      cases ht
    | some m =>
      rw [hm] at hs
      dsimp only at hs
      generalize hI : (forIn x.1.2 x.2 _ : Except String Nat) = R at hs
      simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hs
      cases R with
      | error _ =>
        exfalso
        (repeat' split at hs) <;> contradiction
      | ok r =>
        refine ⟨by (repeat' split at hs) <;> first | contradiction | (cases hs; rfl), ?_⟩
        clear hs
        refine key hI fun i o s h => ?_
        clear hI
        cases i with
        | bytes b => exact ⟨by simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h; (repeat' split at h) <;> first | contradiction | (cases h; rfl), trivial⟩
        | rel32 l => exact ⟨by simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h; (repeat' split at h) <;> first | contradiction | (cases h; rfl), trivial⟩
        | sym l =>
          dsimp only at h
          refine ⟨by simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h; (repeat' split at h) <;> first | contradiction | (cases h; rfl), fun a ha hdyn => ?_⟩
          unfold lkOf at ha
          rw [ha] at h
          unfold x64StaticWord
          simp only [Option.orElse_eq_orElse, Option.orElse_some] at h
          split at h
          · split at h
            · obtain ⟨_, ht, -⟩ := bind_ok h
              cases ht
            · rename_i hl
              obtain ⟨v, hv, h⟩ := bind_ok h
              split at h
              · obtain ⟨_, ht, -⟩ := bind_ok h
                cases ht
              · rename_i hne
                rw [ite_eq_right hl, hv]
                congr 1
                simpa using hne
          · rw [hdyn] at h
            obtain ⟨_, ht, -⟩ := bind_ok h
            cases ht
          · obtain ⟨_, ht, -⟩ := bind_ok h
            cases ht

/-! ## The value that a relative word holds -/

theorem digits_sum {n a b c r0 r1 r2 : Nat} (h0 : 256 * a + r0 = n) (h1 : 256 * b + r1 = a) (h2 : 256 * c + r2 = b) :
    0 + r0 * 1 + r1 * 256 + r2 * 65536 + c * 16777216 = n := by omega

theorem digits4 {n p0 p1 p2 p3 : Nat} (hn : n < 256 * 256 * 256 * 256) (h0 : p0 = 1) (h1 : p1 = 256)
    (h2 : p2 = 256 * 256) (h3 : p3 = 256 * 256 * 256) :
    0 + n / p0 % 256 * p0 + n / p1 % 256 * p1 + n / p2 % 256 * p2 + n / p3 % 256 * p3 = n := by
  have e2 : n / p2 = n / 256 / 256 := by rw [h2, Nat.div_div_eq_div_mul]
  have e3 : n / p3 = n / 256 / 256 / 256 := by rw [h3, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have l3 : n / p3 < 256 := by
    rw [h3]
    exact Nat.div_lt_of_lt_mul hn
  have k2 : p2 = 65536 := h2.trans (by decide)
  have k3 : p3 = 16777216 := h3.trans (by decide)
  rw [Nat.mod_eq_of_lt l3, e3, e2, h0, h1, k2, k3, Nat.div_one]
  exact digits_sum (Nat.div_add_mod n 256) (Nat.div_add_mod (n / 256) 256) (Nat.div_add_mod (n / 256 / 256) 256)

theorem byte_val {n : Nat} : (n % 256).toUInt8.toNat = n % 256 := by
  rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']
  exact Nat.mod_mod n 256

theorem fold4 (f : Nat → UInt8) (g : Nat → Nat) : (((List.range 4).map f).zip (List.range 4)).foldl
    (fun acc (b, i) => acc + b.toNat * g i) 0 =
      0 + (f 0).toNat * g 0 + (f 1).toNat * g 1 + (f 2).toNat * g 2 + (f 3).toNat * g 3 := rfl

theorem word32_eq {s : ByteArray} {w : BitVec 32} (h : s.data.toList = le32Bytes w) : word32 s = w.toNat := by
  have hw : w.toNat < 256 * 256 * 256 * 256 := Nat.lt_of_lt_of_eq w.isLt (by decide)
  unfold word32
  rw [h]
  unfold le32Bytes
  refine (fold4 (fun i => (w.toNat / 256 ^ i % 256).toUInt8) (fun i => 256 ^ i)).trans ?_
  rw [byte_val, byte_val, byte_val, byte_val]
  exact digits4 hw (by decide) (by decide) (by decide) (by decide)

theorem rel_value {a va : Nat} (ha : a < 2 ^ 31) (hv : va < 2 ^ 31) {s : ByteArray}
    (h : s.data.toList = le32Bytes (BitVec.ofInt 32 ((a : Int) - va))) :
    ((va : Int) + (BitVec.ofNat 32 (word32 s)).toInt).toNat = a := by
  have hz : ((BitVec.ofInt 32 ((a : Int) - va)).toInt : Int) = a - va := by
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [word32_eq h, BitVec.ofNat_toNat, BitVec.setWidth_eq, hz]
  omega

/-! ## The theorem for an accepted layout -/

theorem find_unique {L M : List (Label × Nat)} (h : (L.map fun p => labelKey p.1).Nodup) {p : Label × Nat} (hp : p ∈ L) :
    (L ++ M).find? (fun q => q.1 == p.1) = some p := by
  induction L with
  | nil => exact absurd hp List.not_mem_nil
  | cons q L ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.cons_append, List.find?_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [beq_self_eq_true]
    · have : (q.1 == p.1) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        exact h.1 (List.mem_map.mpr ⟨p, hp, by rw [e]⟩)
      rw [this]
      exact ih h.2 hp

theorem tabs_label {spec : X64ElfSpec} {lay : X64ElfLayout} {p : Label × Nat} (hp : p ∈ tabs spec lay) :
    p ∈ lay.labelTable spec := by
  unfold X64ElfLayout.labelTable
  simp only [tabs, roTab, relTab, daTab, List.mem_append] at hp ⊢
  rcases hp with hp | hp | hp
  · exact .inl (.inl (.inl (.inl (.inr hp))))
  · exact .inl (.inl (.inr hp))
  · exact .inl (.inr hp)

/-- **The search returns an accepted layout**: for every specification, file and layout `lay` that `verifyX64Elf` accepts,
if

- the file is an `ET_DYN`, the names of the layout's label table are distinct, the statics end below `2 ^ 31` and the
  functions' names are distinct;
- `.symtab` has each function at its address (`syms`);
- `scanX64Func` returns, for each function, its sizes in `lay`, with slots in `lay`'s order (`scans`, `gots`) and table
  references that agree with `lay` (`refs`);
- each table is named by scanned code or by a word of a table (`data`, `relro`, `rodata`).

Then the words of the tables need no check of their own: acceptance gives them. -/
theorem found_of_verify {spec : X64ElfSpec} {bs : ByteArray} {elf : File} {lay : X64ElfLayout}
    {G R : Fns → List (Label × Nat)} (hok : verifyX64Elf spec bs lay = .ok ())
    (hp : NativeRustc.Binary.Elf64.parse bs = .ok elf) (hdyn : (elf.ehdr.eType == ET_DYN) = true)
    (hkeys : ((lay.labelTable spec).map fun p => labelKey p.1).Nodup) (hda : ∀ a ∈ lay.dataAddrs, a < 2 ^ 31)
    (names : (spec.codeFns.map (·.1)).Nodup)
    (syms : ∀ x ∈ spec.codeFns.zip lay.codeAddrs,
      ∃ s, (elf.findSym ("__leanvm_proved_" ++ x.1.1) <|> elf.findSym x.1.1) = some s ∧ s.value = x.2)
    (scans : ∀ x ∈ fnsOf spec lay, ∃ c, scanX64Func elf x.1.2 x.1.1.2 = .ok (x.2, c, G x, R x))
    (gots : ((fnsOf spec lay).flatMap G).foldl addNew [] = lay.gotAddrs.reverse)
    (refs : ∀ x ∈ fnsOf spec lay, Agree (tabs spec lay) (R x)) (data : ∀ t ∈ spec.dataSecs, ByCode spec lay R t.1)
    (relro : ∀ t ∈ spec.relroSecs, Reach spec (fun l => ByCode spec lay R l ∨ ∃ s ∈ spec.dataSecs, .sym l ∈ s.2)
      spec.relroSecs.length t.1)
    (rodata : ∀ x ∈ spec.rodataSecs.zip lay.rodataAddrs, ByCode spec lay R x.1.1 ∨
      (∃ t ∈ spec.relroSecs, .sym x.1.1 ∈ t.2 ∨ .rel32 x.1.1 ∈ t.2) ∨
      ((x64UnreadTables spec).contains x.1.1 = true ∧
        findX64BytesInLoads elf x.1.2 (spec.rodataAlign x.1.1) = some x.2)) : Found spec bs elf lay G R := by
  have hst := verifyX64Elf_structuralOk hok
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, -⟩, -⟩, -⟩ := hst
  obtain ⟨elf', plt, hp', -, hrel, hdat⟩ := bytes_words (verifyX64Elf_bytes hok)
  rw [hp] at hp'
  cases hp'
  have hlk : ∀ {l : Label} {a : Nat}, (l, a) ∈ tabs spec lay → lkOf spec lay plt l = some a := by
    intro l a h
    unfold lkOf
    rw [find_unique hkeys (tabs_label h)]
    rfl
  refine ⟨hp, l1, l2, l3, l4, l5, names, syms, scans, gots, refs, ?_, ?_, ?_, data, relro, rodata, ?_⟩
  · intro x hx p l q e a ha
    exact hdat x hx p _ q e a (hlk ha) hdyn
  · intro x hx p l q e a ha
    exact hrel x hx p _ q e a (hlk ha)
  · intro x hx p l q e a ha
    obtain ⟨s, h1, h2⟩ := hrel x hx p _ q e a (hlk ha)
    refine ⟨s, h1, rel_value ?_ ?_ h2⟩
    all_goals
      have hlow := lowOk_of_verify hok (List.any_eq_true.mpr ⟨x.1, (List.of_mem_zip hx).1, List.any_eq_true.mpr
        ⟨.rel32 l, by rw [e]; simp, rfl⟩⟩)
      simp only [X64ElfLayout.lowOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hlow
    · simp only [tabs, roTab, relTab, daTab, List.mem_append, List.mem_map] at ha
      rcases ha with ⟨y, hy, hh⟩ | ⟨y, hy, hh⟩ | ⟨y, hy, hh⟩ <;> cases hh
      · exact hlow.1.2 _ (List.of_mem_zip hy).2
      · exact hlow.2 _ (List.of_mem_zip hy).2
      · exact hda _ (List.of_mem_zip hy).2
    · exact hlow.2 _ (List.of_mem_zip hx).2
  · have ht := verifyX64Elf_tlsCheck hok
    unfold x64TlsLayoutCheck at ht
    split at ht
    · rename_i h1
      rw [ite_eq_left h1]
      split at ht
      · rename_i h2
        rw [List.isEmpty_iff.mp h2]
        rfl
      · cases ht
    · rename_i h1
      rw [ite_eq_right h1]
      split at ht
      · cases ht
      · rename_i ws hw
        split at ht
        · rename_i h2
          rw [hw, eq_of_beq h2]
        · cases ht

#print axioms found_of_verify

end Wave0.Disc
