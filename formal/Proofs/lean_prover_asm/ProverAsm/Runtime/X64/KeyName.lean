module

public import ProverAsm.Runtime.X64.StructFast
import ProverAsm.Heavy

/-!
# Names by their numbers

`labelKey l` is the number of the name `l`: a digit `b + 1` for each byte `b`, in base 257, the first byte lowest. To compute it from a
literal costs the kernel half a millisecond for each character. Here the number is the witness instead:

- `strK k`: the ASCII name with the number `k` (`key_strK`). `l = strK k` by `rfl` compares a literal with a list of characters, which
  the kernel does fast.
- `joinK S n k`: `k` is the number of a name with the number `n` and then the ending `S` (`key_join`).
- `noEnd S k`: no name with the number `k` ends in `S` (`noEnd_sound`). `dotL k`: the name begins with `.L` (`dotL_sound`).
- `look A n`: the address of a number, from the tree `A` of all labels, for the first `n` of them; `layoutAddr_look`: that is
  `layoutAddr`.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

@[expose] public section

/-- The characters of the digits of `k`, at most `n`. -/
def charsK : Nat → Nat → List Char
  | 0, _ => []
  | n + 1, k => bif Nat.beq k 0 then [] else Char.ofNat (k % 257 - 1) :: charsK n (k / 257)

/-- At most `n` digits, each of an ASCII character. -/
def okK : Nat → Nat → Bool
  | 0, k => Nat.beq k 0
  | n + 1, k => bif Nat.beq k 0 then true else Nat.ble 1 (k % 257) && Nat.ble (k % 257) 128 && okK n (k / 257)

/-- **The name with the number `k`.** -/
def strK (k : Nat) : Label := String.ofList (charsK 4096 k)

/-- `strK k` has the number `k`. -/
def okS (k : Nat) : Bool := okK 4096 k

/-- The number of digits of `n`, from its size in bits. -/
def digs (n : Nat) : Nat := (Nat.log2 n * 1000) / 8005 + 1

/-- `k` is `n`, all its digits, and then `S`. -/
def joinAt (S n k j : Nat) : Bool := Nat.blt n (257 ^ j) && Nat.ble (257 ^ j) (257 * n) && Nat.beq k (n + 257 ^ j * S)

def joinK (S n k : Nat) : Bool := joinAt S n k (digs n) || joinAt S n k (digs n - 1) || joinAt S n k (digs n + 1)

/-- `k` lies between the numbers that end in `S` with `j` digits before it and those with `j + 1`. -/
def gapAt (S k j : Nat) : Bool := Nat.ble ((S + 1) * 257 ^ j) k && Nat.blt k (S * 257 ^ (j + 1))

def noEnd (S k : Nat) : Bool :=
  let j := (Nat.log2 k - Nat.log2 S) / 8
  Nat.blt k S || gapAt S k j || gapAt S k (j - 1) || gapAt S k (j + 1) || gapAt S k (j - 2) || gapAt S k (j - 3)

/-- The name begins with `.L`. -/
def dotL (k : Nat) : Bool := Nat.beq (k % 66049) 19836 && okS (k / 66049)

/-- The address of the label with the number `k`, if it is one of the first `n`. -/
def look (A : KTree) (n k : Nat) : Option Nat :=
  match A.get k with
  | some (i, a) => bif Nat.blt i n && Nat.blt a (2 ^ 64) then some a else none
  | none => none

end

public section

/-! ## Numbers of names -/

private theorem bytes_cons (c : Char) (cs : List Char) (h : c.utf8Size = 1) :
    (List.utf8Encode (c :: cs)).data.toList = c.val.toUInt8 :: (List.utf8Encode cs).data.toList := by
  rw [List.utf8Encode_cons, List.utf8Encode_singleton, String.utf8EncodeChar_eq_singleton h]
  simp

private theorem ofNat_ascii {m : Nat} (h : m < 128) :
    (Char.ofNat m).utf8Size = 1 ∧ (Char.ofNat m).val.toUInt8.toNat = m := by
  have : ∀ m < 128, (Char.ofNat m).utf8Size = 1 ∧ (Char.ofNat m).val.toUInt8.toNat = m := by decide
  exact this m h

private theorem enc_chars : ∀ {n k : Nat}, okK n k = true → encBytes (List.utf8Encode (charsK n k)).data.toList = k
  | 0, k, h => by
    rw [Nat.eq_of_beq_eq_true h]
    simp [charsK, encBytes]
  | n + 1, k, h => by
    unfold okK at h
    unfold charsK
    cases hk : Nat.beq k 0 with
    | true =>
      rw [Nat.eq_of_beq_eq_true hk]
      simp [encBytes]
    | false =>
      rw [hk, Bool.cond_false, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨c1, c2⟩ := ofNat_ascii (m := k % 257 - 1) (by omega)
      rw [Bool.cond_false, bytes_cons _ _ c1, encBytes, c2, enc_chars h3]
      omega

/-- **`strK k` has the number `k`.** -/
theorem key_strK {k : Nat} (h : okS k = true) : labelKey (strK k) = k := by
  unfold labelKey strK
  rw [String.toByteArray_ofList]
  exact enc_chars h

theorem eq_strK {k : Nat} {l : Label} (h : okS k = true) (hl : labelKey l = k) : l = strK k :=
  labelKey_inj (hl.trans (key_strK h).symm)

private theorem enc_append : ∀ a b : List UInt8, encBytes (a ++ b) = encBytes a + 257 ^ a.length * encBytes b
  | [], b => by simp [encBytes]
  | x :: a, b => by
    rw [List.cons_append, encBytes, encBytes, enc_append a b, List.length_cons, Nat.pow_succ, Nat.mul_add,
      Nat.mul_comm (257 ^ a.length) 257, Nat.mul_assoc]
    omega

private theorem enc_lt : ∀ a : List UInt8, encBytes a < 257 ^ a.length ∧ (0 < a.length → 257 ^ a.length ≤ 257 * encBytes a)
  | [] => by simp [encBytes]
  | x :: a => by
    obtain ⟨h1, h2⟩ := enc_lt a
    have := x.toNat_lt
    rw [encBytes, List.length_cons, Nat.pow_succ]
    refine ⟨by omega, fun _ ↦ ?_⟩
    cases a with
    | nil => simp [encBytes]
    | cons y a =>
      have := h2 (Nat.succ_pos _)
      omega

/-- The number of digits. -/
def width (l : Label) : Nat := l.toByteArray.data.toList.length

theorem key_append (s t : Label) : labelKey (s ++ t) = labelKey s + 257 ^ width s * labelKey t := by
  unfold labelKey width
  rw [String.toByteArray_append, ByteArray.data_append, Array.toList_append, enc_append]

private theorem pow_inj {i j n : Nat} (h1 : n < 257 ^ i) (h2 : 257 ^ i ≤ 257 * n) (h3 : n < 257 ^ j)
    (h4 : 257 ^ j ≤ 257 * n) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := Nat.pow_le_pow_right (n := 257) (by decide) (Nat.succ_le_of_lt h)
    rw [Nat.pow_succ] at this
    omega
  · exact h
  · have := Nat.pow_le_pow_right (n := 257) (by decide) (Nat.succ_le_of_lt h)
    rw [Nat.pow_succ] at this
    omega

private theorem join_at {S n k j : Nat} (h : joinAt S n k j = true) {s t : Label} (hs : labelKey s = n)
    (ht : labelKey t = S) : labelKey (s ++ t) = k := by
  simp only [joinAt, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h3 := Nat.eq_of_beq_eq_true h3
  subst hs ht
  obtain ⟨w1, w2⟩ := enc_lt s.toByteArray.data.toList
  have hp : 0 < width s := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have e : labelKey s = 0 := by
      unfold labelKey
      rw [List.length_eq_zero_iff.mp h0, encBytes]
    have : 0 < 257 ^ j := Nat.pow_pos (by decide)
    omega
  have w : width s = j := pow_inj w1 (w2 hp) h1 h2
  rw [key_append, h3, w]

/-- **The number of a name with an ending.** -/
theorem key_join {S n k : Nat} (h : joinK S n k = true) {s t : Label} (hs : labelKey s = n) (ht : labelKey t = S) :
    labelKey (s ++ t) = k := by
  simp only [joinK, Bool.or_eq_true] at h
  exact h.elim (·.elim (join_at · hs ht) (join_at · hs ht)) (join_at · hs ht)

/-! ## Endings and beginnings -/

/-- A string that ends in `t` is a string and then `t`. -/
theorem endsWith_iff {s t : String} : s.endsWith t = true ↔ ∃ r : String, s = r ++ t := by
  rw [← String.endsWith_toSlice, String.Slice.endsWith_string_iff]
  simp only [String.copy_toSlice]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨String.ofList r, String.toList_inj.mp (by simp [hr])⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r.toList, by simp⟩

private theorem gap_sound {S k j : Nat} (h : gapAt S k j = true) {s t : Label} (hs : labelKey s = k)
    (ht : labelKey t = S) : s.endsWith t = false := by
  simp only [gapAt, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  refine Bool.eq_false_iff.mpr fun he ↦ ?_
  obtain ⟨r, rfl⟩ := endsWith_iff.mp he
  rw [key_append, ht] at hs
  have hlt : labelKey r < 257 ^ width r := (enc_lt _).1
  obtain ⟨h1, h2⟩ := h
  rcases Nat.lt_or_ge j (width r) with hj | hj
  · have := Nat.mul_le_mul_left S (Nat.pow_le_pow_right (n := 257) (by decide) (Nat.succ_le_of_lt hj))
    rw [Nat.mul_comm] at hs
    rw [Nat.succ_eq_add_one] at this
    omega
  · have := Nat.mul_le_mul_left (S + 1) (Nat.pow_le_pow_right (n := 257) (by decide) hj)
    rw [Nat.mul_comm] at hs
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- **No name with the number `k` has the ending with the number `S`.** -/
theorem noEnd_sound {S k : Nat} (h : noEnd S k = true) {s t : Label} (hs : labelKey s = k) (ht : labelKey t = S) :
    s.endsWith t = false := by
  simp only [noEnd, Bool.or_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · refine Bool.eq_false_iff.mpr fun he ↦ ?_
    obtain ⟨r, rfl⟩ := endsWith_iff.mp he
    rw [key_append, ht] at hs
    have := Nat.le_mul_of_pos_left S (Nat.pow_pos (n := width r) (show 0 < 257 by decide))
    rw [Nat.blt_eq] at h
    omega
  all_goals exact gap_sound h hs ht

theorem dotL_sound {k : Nat} (h : dotL k = true) {l : Label} (hl : labelKey l = k) : l.startsWith ".L" = true := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have h1 := Nat.eq_of_beq_eq_true h1
  have e : l = ".L" ++ strK (k / 66049) := by
    refine labelKey_inj ?_
    rw [key_append, key_strK h2, hl, show labelKey ".L" = 19836 by decide +kernel,
      show width ".L" = 2 by decide +kernel]
    omega
  rw [e, String.startsWith_string_iff]
  exact ⟨(strK (k / 66049)).toList, by simp⟩

/-! ## The look-up -/

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {P : List (FlatSec Instr ConstExpr)} {A : KTree}

private theorem labelsFrom_sub : ∀ (ds : Program) (ns : List Nat) (a : Nat), labelsFrom ds ns a ⊆ codeLabels ds ns a
  | [], _, _ => by simp [labelsFrom]
  | d :: _, [], _ => by cases d <;> simp [labelsFrom]
  | d :: ds, n :: ns, a => by
    have ih := labelsFrom_sub ds ns
    cases d with
    | label l => exact List.cons_subset_cons _ (ih a)
    | instr i => exact List.nil_subset _
    | _ => exact ih _

private theorem find_append {E L : List (Nat × Nat)} (h : isTab A (E ++ L) = true) (k : Nat) :
    (look A E.length k) = (keyIn E k).bind fun a ↦ if a < 2 ^ 64 then some a else none := by
  have hp := (Bool.and_eq_true_iff.mp h).1
  have hf : ∀ j (hj : j < (E ++ L).length), A.get (E ++ L)[j].1 = some (j, (E ++ L)[j].2) := fun j hj ↦ by
    have := passOk_get hp j hj
    rwa [Nat.zero_add] at this
  unfold look keyIn
  cases e : E.find? fun e ↦ Nat.beq k e.1 with
  | some p =>
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some e)
    have hk : k = E[j].1 := Nat.eq_of_beq_eq_true (List.find?_some (p := fun e : Nat × Nat ↦ Nat.beq k e.1) e)
    have := hf j (by rw [List.length_append]; omega)
    rw [List.getElem_append_left hj] at this
    rw [hk, this]
    dsimp only [Option.map_some, Option.bind_some]
    rw [show Nat.blt j E.length = true from Nat.blt_eq.mpr hj, Bool.true_and]
    by_cases hb : E[j].2 < 2 ^ 64
    · rw [ite_eq_left hb, show Nat.blt E[j].2 (2 ^ 64) = true from Nat.blt_eq.mpr hb]
      rfl
    · rw [ite_eq_right hb, show Nat.blt E[j].2 (2 ^ 64) = false from Bool.eq_false_iff.mpr fun c ↦ hb (Nat.blt_eq.mp c)]
      rfl
  | none =>
    cases e' : A.get k with
    | none => rfl
    | some v =>
      obtain ⟨i, a⟩ := v
      have hm := isTab_entry h (KTree.get_mem e')
      dsimp only at hm ⊢
      cases hi : Nat.blt i E.length with
      | false => rfl
      | true =>
        exfalso
        rcases List.mem_append.mp hm with hm | hm
        · exact List.find?_eq_none.mp e _ hm (Nat.beq_refl k)
        · obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hm
          have := hf (E.length + j) (by rw [List.length_append]; omega)
          rw [List.getElem_append_right (by omega)] at this
          simp only [Nat.add_sub_cancel_left, he] at this
          rw [e'] at this
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj this)
          have := Nat.blt_eq.mp hi
          omega

/-- **`layoutAddr` by the tree of all labels.** `L` are the labels of the library, which the tree may have too. -/
theorem layoutAddr_look {L : List (Nat × Nat)} {n : Nat} (h : isTab A (codeTab (lay.rawSectionsExt spec P) ++ L) = true)
    (hn : Nat.beq (n + L.length) A.count = true) (l : Label) : layoutAddr spec lay P l = look A n (labelKey l) := by
  have hc := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h).2
  have hn := Nat.eq_of_beq_eq_true hn
  rw [List.length_append] at hc
  obtain rfl : n = (codeTab (lay.rawSectionsExt spec P)).length := by omega
  rw [find_append h]
  have hd : ((codeTab (lay.rawSectionsExt spec P)).map (·.1)).Nodup := by
    have := isTab_nodup h
    rw [List.map_append] at this
    exact (List.nodup_append.mp this).1
  have sub : labelTab (dataSecs spec lay P) ⊆ codeTab (lay.rawSectionsExt spec P) := fun x hx ↦ by
    obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
    exact List.mem_flatMap.mpr ⟨s, dataSecs_sub hs, labelsFrom_sub _ _ _ hx⟩
  unfold layoutAddr addrTab
  dsimp only
  generalize codeTab (lay.rawSectionsExt spec P) = E at hd sub ⊢
  cases e : keyIn (labelTab (dataSecs spec lay P)) (labelKey l) with
  | none => cases keyIn E (labelKey l) <;> rfl
  | some a =>
    have mem : ∀ {es : List (Nat × Nat)} {k a}, keyIn es k = some a → (k, a) ∈ es := fun {es k a} h ↦ by
      obtain ⟨⟨k', b⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
      have := Nat.eq_of_beq_eq_true (List.find?_some (p := fun e : Nat × Nat ↦ Nat.beq k e.1) hf)
      dsimp only at this ⊢
      rw [this]
      exact List.mem_of_find?_eq_some hf
    have m1 := sub (mem e)
    have : keyIn E (labelKey l) = some a := by
      cases e' : keyIn E (labelKey l) with
      | none =>
        have := List.find?_eq_none.mp (Option.map_eq_none_iff.mp e') _ m1
        exact absurd (Nat.beq_refl _) this
      | some b =>
        obtain ⟨i, hi, h1⟩ := List.mem_iff_getElem.mp m1
        obtain ⟨j, hj, h2⟩ := List.mem_iff_getElem.mp (mem e')
        have := (List.nodup_iff_injective_getElem.mp hd) (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩)
          (by simp [h1, h2])
        obtain rfl : i = j := congrArg Fin.val this
        rw [h1] at h2
        rw [(Prod.mk.inj h2).2]
    rw [this]
    rfl

end

#guard_axioms key_strK
#guard_axioms key_join
#guard_axioms noEnd_sound
#guard_axioms dotL_sound
#guard_axioms layoutAddr_look

end ProverAsm.Runtime.X64
