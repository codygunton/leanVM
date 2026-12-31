module

public import ProverAsm.Runtime.X64.Topology.Str.Contract

/-!
# UTF-8, as `trim_matches` reads it

`enc cs`: the bytes of the characters `cs`, `len cs` their number. `char_cases`: a character's bytes by their number,
with what tells a first byte from a continuation byte. `char_at`: the bytes of one character of a string.
`strAt_of_valid`: bytes that core's check accepts are a string's.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- The bytes of the characters `cs`. -/
def enc (cs : List Char) : List UInt8 := cs.flatMap String.utf8EncodeChar

/-- Their number. -/
def len (cs : List Char) : Nat := (enc cs).length

/-- The character is one byte, of ink. -/
def InkC (c : Char) : Prop := ∃ b, String.utf8EncodeChar c = [b] ∧ Ink b

/-- The character is the line feed. -/
def LfC (c : Char) : Prop := String.utf8EncodeChar c = [10]

/-- **What the loops found**: no ink in `A` and `Z`, and `N` does not end in a line feed. -/
def Trimmed (A N Z : List Char) : Prop := (∀ c ∈ A, ¬ InkC c) ∧ (∀ c ∈ Z, ¬ InkC c) ∧ ∀ N' c, N = N' ++ [c] → ¬ LfC c

/-- A continuation byte. -/
def Cont (b : UInt8) : Prop := 128 ≤ b.toNat ∧ b.toNat < 192

end

public section

theorem enc_append (A B : List Char) : enc (A ++ B) = enc A ++ enc B := List.flatMap_append

theorem enc_single (c : Char) : enc [c] = String.utf8EncodeChar c := by
  rw [enc, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem len_nil : len [] = 0 := rfl

theorem len_append (A B : List Char) : len (A ++ B) = len A + len B := by
  rw [len, enc_append, List.length_append]
  rfl

theorem len_single (c : Char) : len [c] = (String.utf8EncodeChar c).length := by rw [len, enc_single]

/-- The masks that make a first byte and a continuation byte. -/
theorem mask2 (x : UInt8) : 192 ≤ (x &&& 0x1f ||| 0xc0).toNat ∧ (x &&& 0x1f ||| 0xc0).toNat < 224 := by
  have h : ∀ n < 256, 192 ≤ (UInt8.ofNat n &&& 0x1f ||| 0xc0).toNat ∧
      (UInt8.ofNat n &&& 0x1f ||| 0xc0).toNat < 224 := by decide +kernel
  have := h x.toNat x.toNat_lt
  rwa [UInt8.ofNat_toNat] at this

theorem mask3 (x : UInt8) : 224 ≤ (x &&& 0x0f ||| 0xe0).toNat ∧ (x &&& 0x0f ||| 0xe0).toNat < 240 := by
  have h : ∀ n < 256, 224 ≤ (UInt8.ofNat n &&& 0x0f ||| 0xe0).toNat ∧
      (UInt8.ofNat n &&& 0x0f ||| 0xe0).toNat < 240 := by decide +kernel
  have := h x.toNat x.toNat_lt
  rwa [UInt8.ofNat_toNat] at this

theorem mask4 (x : UInt8) : 240 ≤ (x &&& 0x07 ||| 0xf0).toNat := by
  have h : ∀ n < 256, 240 ≤ (UInt8.ofNat n &&& 0x07 ||| 0xf0).toNat := by decide +kernel
  have := h x.toNat x.toNat_lt
  rwa [UInt8.ofNat_toNat] at this

theorem maskC (x : UInt8) : Cont (x &&& 0x3f ||| 0x80) := by
  have h : ∀ n < 256, 128 ≤ (UInt8.ofNat n &&& 0x3f ||| 0x80).toNat ∧
      (UInt8.ofNat n &&& 0x3f ||| 0x80).toNat < 192 := by decide +kernel
  have := h x.toNat x.toNat_lt
  rwa [UInt8.ofNat_toNat] at this

/-- **A character's bytes**, by their number. -/
theorem char_cases (c : Char) :
    (∃ a, String.utf8EncodeChar c = [a] ∧ a.toNat < 128) ∨
    (∃ a b, String.utf8EncodeChar c = [a, b] ∧ (192 ≤ a.toNat ∧ a.toNat < 224) ∧ Cont b) ∨
    (∃ a b x, String.utf8EncodeChar c = [a, b, x] ∧ (224 ≤ a.toNat ∧ a.toNat < 240) ∧ Cont b ∧ Cont x) ∨
    ∃ a b x y, String.utf8EncodeChar c = [a, b, x, y] ∧ 240 ≤ a.toNat ∧ Cont b ∧ Cont x ∧ Cont y := by
  have h1 := c.utf8Size_pos
  have h2 := c.utf8Size_le_four
  have h : c.utf8Size = 1 ∨ c.utf8Size = 2 ∨ c.utf8Size = 3 ∨ c.utf8Size = 4 := by omega
  rcases h with h | h | h | h
  · refine .inl ⟨_, String.utf8EncodeChar_eq_singleton h, ?_⟩
    have h3 : c.val.toNat ≤ 127 := UInt32.le_iff_toNat_le.mp (Char.utf8Size_eq_one_iff.mp h)
    rw [UInt32.toNat_toUInt8]
    omega
  · exact .inr (.inl ⟨_, _, String.utf8EncodeChar_eq_cons_cons h, mask2 _, maskC _⟩)
  · exact .inr (.inr (.inl ⟨_, _, _, String.utf8EncodeChar_eq_cons_cons_cons h, mask3 _, maskC _, maskC _⟩))
  · exact .inr (.inr (.inr ⟨_, _, _, _, String.utf8EncodeChar_eq_cons_cons_cons_cons h, mask4 _, maskC _, maskC _,
      maskC _⟩))

theorem len_single_pos (c : Char) : 0 < len [c] := by
  rw [len_single, String.length_utf8EncodeChar]
  exact c.utf8Size_pos

/-- **The bytes of one character** `c` of a string at `p`, after the characters `A`. -/
theorem char_at {d : DataMem} {p : BitVec 64} {cs A Z : List Char} {c : Char} (h : BytesAt d p (enc cs))
    (hc : cs = A ++ ([c] ++ Z)) {i : Nat} {b : UInt8} (hb : (String.utf8EncodeChar c)[i]? = some b) :
    d.get? (p + BitVec.ofNat 64 (len A) + BitVec.ofNat 64 i) = some b := by
  have h1 : (enc cs)[len A + i]? = some b := by
    obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hb
    rw [hc, enc_append, enc_append, enc_single, len, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left hi, hb]
  obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.mp h1
  rw [Sym.addr_add, h _ h2, h3]

/-- A part of a string is a string. -/
theorem strAt_part {d : DataMem} {p : BitVec 64} {cs A N Z : List Char} (h : BytesAt d p (enc cs))
    (hc : cs = A ++ (N ++ Z)) : StrAt d (p + BitVec.ofNat 64 (len A)) (len N) := by
  refine ⟨N, fun i hi ↦ ?_, rfl⟩
  have hi : i < (enc N).length := hi
  have h1 : (enc cs)[len A + i]? = some (enc N)[i] := by
    rw [hc, enc_append, enc_append, len, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.mp h1
  rw [Sym.addr_add, h _ h2, h3]
  rfl

/-! ## A line -/

/-- A character's last byte is its only one, or a continuation byte. -/
theorem char_last (c : Char) : (∃ a, String.utf8EncodeChar c = [a]) ∨
    ∃ w t, String.utf8EncodeChar c = w ++ [t] ∧ 128 ≤ t.toNat := by
  rcases char_cases c with ⟨a, h, -⟩ | ⟨a, b, h, -, hb⟩ | ⟨a, b, x, h, -, -, hx⟩ | ⟨a, b, x, y, h, -, -, -, hy⟩
  · exact .inl ⟨a, h⟩
  · exact .inr ⟨[a], b, h, hb.1⟩
  · exact .inr ⟨[a, b], x, h, hx.1⟩
  · exact .inr ⟨[a, b, x], y, h, hy.1⟩

/-- An ASCII byte at the start is a character. -/
theorem first_char {c : Char} {A : List Char} {b : UInt8} {t : List UInt8} (h : enc (c :: A) = b :: t)
    (hb : b.toNat < 128) : String.utf8EncodeChar c = [b] := by
  rw [enc, List.flatMap_cons] at h
  rcases char_cases c with ⟨a, e, -⟩ | ⟨a, x, e, ha, -⟩ | ⟨a, x, y, e, ha, -⟩ | ⟨a, x, y, z, e, ha, -⟩ <;>
    rw [e, List.cons_append] at h <;> obtain ⟨rfl, -⟩ := List.cons.inj h
  · exact e
  · omega
  · omega
  · omega

/-- An ASCII byte at the end is a character. -/
theorem last_char {c : Char} {A : List Char} {b : UInt8} {t : List UInt8} (h : enc (A ++ [c]) = t ++ [b])
    (hb : b.toNat < 128) : String.utf8EncodeChar c = [b] ∧ enc A = t := by
  rw [enc_append, enc_single] at h
  rcases char_last c with ⟨a, e⟩ | ⟨w, x, e, hx⟩
  · rw [e] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    exact ⟨e.trans h2, h1⟩
  · rw [e, ← List.append_assoc] at h
    obtain ⟨-, h2⟩ := List.append_inj' h rfl
    obtain ⟨rfl, -⟩ := List.cons.inj h2
    omega

/-- The bytes at an address, by their number. -/
theorem bytesAt_inj {d : DataMem} {p : BitVec 64} {l l' : List UInt8} (h : BytesAt d p l) (h' : BytesAt d p l')
    (hl : l.length = l'.length) : l = l' :=
  List.ext_getElem hl fun i h1 h2 ↦ Option.some.inj ((h i h1).symm.trans (h' i h2))

theorem split_last {l : List UInt8} {b : UInt8} (h : b ∈ l.getLast?) : ∃ t, l = t ++ [b] := by
  rcases List.eq_nil_or_concat l with rfl | ⟨t, x, rfl⟩
  · exact nomatch h
  · rw [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton] at h
    obtain rfl := Option.some.inj h
    exact ⟨t, List.concat_eq_append⟩

theorem split_head {l : List UInt8} {b : UInt8} (h : b ∈ l.head?) : ∃ t, l = b :: t := by
  cases l with
  | nil => exact nomatch h
  | cons x t =>
    obtain rfl := Option.some.inj h
    exact ⟨t, rfl⟩

/-- **The middle part of a line is its text.** -/
theorem trimLine {d : DataMem} {p : BitVec 64} {cs A N Z : List Char} (h : BytesAt d p (enc cs))
    (hc : cs = A ++ (N ++ Z)) (ht : Trimmed A N Z) :
    TrimLine d p (len cs) (p + BitVec.ofNat 64 (len A)) (len N) := by
  intro l ⟨b0, h0, i0⟩ ⟨b1, h1, i1⟩ hl hn
  obtain ⟨t0, e0⟩ := split_head h0
  obtain ⟨t1, e1⟩ := split_last h1
  obtain ⟨hA, hZ, hN⟩ := ht
  -- The bytes are the line's, or the line's and a line feed.
  have hcs : enc cs = l ∨ enc cs = l ++ [10] := by
    rcases hn with hn | ⟨hn, hlf⟩
    · exact .inl (bytesAt_inj h hl hn)
    · refine .inr (bytesAt_inj h (fun i hi ↦ ?_) (by rw [List.length_append]; exact hn))
      rw [List.length_append, List.length_singleton] at hi
      by_cases hi' : i < l.length
      · rw [List.getElem_append_left hi']
        exact hl i hi'
      · obtain rfl : i = l.length := by omega
        rw [List.getElem_append_right (Nat.le_refl _)]
        simpa using hlf
  have hh : ∃ t, enc cs = b0 :: t := by
    rcases hcs with e | e
    · exact ⟨t0, e.trans e0⟩
    · exact ⟨t0 ++ [10], by rw [e, e0]; rfl⟩
  obtain rfl : A = [] := by
    cases A with
    | nil => rfl
    | cons a A' =>
      obtain ⟨t, e⟩ := hh
      rw [hc, List.cons_append] at e
      exact absurd ⟨b0, first_char e i0.1, i0⟩ (hA a List.mem_cons_self)
  rw [List.nil_append] at hc
  -- What ends in ink does not end in `Z`.
  have ink : ∀ X : List Char, enc (N ++ X) = l → (∀ c ∈ X, ¬ InkC c) → enc N = l := fun X e hX ↦ by
    rcases List.eq_nil_or_concat X with rfl | ⟨X', x, rfl⟩
    · rwa [List.append_nil] at e
    · rw [List.concat_eq_append] at e hX
      rw [← List.append_assoc, e1] at e
      exact absurd ⟨b1, (last_char e i1.1).1, i1⟩ (hX x (List.mem_append_right _ (List.mem_singleton_self _)))
  have key : enc N = l := by
    rcases hcs with e | e
    · exact ink Z (by rw [← hc]; exact e) hZ
    · rcases List.eq_nil_or_concat Z with rfl | ⟨Z', z, rfl⟩
      · rw [List.append_nil] at hc
        subst hc
        rcases List.eq_nil_or_concat cs with hcs | ⟨N', c, hcs⟩
        · rw [hcs] at e
          exact absurd (congrArg List.length e) (by simp [enc])
        · rw [List.concat_eq_append] at hcs
          rw [hcs] at e
          exact absurd (last_char e (by decide)).1 (hN N' c hcs)
      · rw [List.concat_eq_append] at hc hZ
        rw [hc, ← List.append_assoc] at e
        exact ink Z' (last_char e (by decide)).2 fun c hc' ↦ hZ c (List.mem_append_left _ hc')
  exact ⟨BitVec.add_zero _, by rw [len, key]⟩

/-- **Bytes that core's check accepts** are a string's: `from_utf8`'s result gives a callee's precondition. -/
theorem strAt_of_valid {d : DataMem} {p : BitVec 64} {bs : List UInt8} (h : BytesAt d p bs)
    (hv : (String.fromUTF8? ⟨bs.toArray⟩).isSome) : StrAt d p bs.length := by
  have hv : ByteArray.IsValidUTF8 ⟨bs.toArray⟩ := by
    unfold String.fromUTF8? at hv
    split at hv
    · assumption
    · exact nomatch hv
  obtain ⟨m, hm⟩ := hv
  have e : bs = m.flatMap String.utf8EncodeChar := by
    have := congrArg (fun b ↦ b.data.toList) hm
    rwa [List.utf8Encode, List.toList_data_toByteArray] at this
  exact ⟨m, e ▸ h, e ▸ rfl⟩

end

end ProverAsm.Runtime.Topo
