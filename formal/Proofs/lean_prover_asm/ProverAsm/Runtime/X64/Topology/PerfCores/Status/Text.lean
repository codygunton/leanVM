module

public import ProverAsm.Runtime.X64.Topology.Str.Utf8

/-!
# Parts of a UTF-8 text

A text may be cut next to an ASCII byte: such a byte is a character by itself (`Edge`). `strAt_cut`: the part between
two edges is a text. `perf_cores` cuts the process status at line feeds and after the `:` of a key.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **A place `i` where a text of `n` bytes at `a` may be cut**: an end, or an ASCII byte before or after it. -/
def Edge (d : DataMem) (a : BitVec 64) (n i : Nat) : Prop :=
  i = 0 ∨ i = n ∨ (∃ b, d.get? (a + BitVec.ofNat 64 i) = some b ∧ b.toNat < 128) ∨
    (0 < i ∧ ∃ b, d.get? (a + BitVec.ofNat 64 (i - 1)) = some b ∧ b.toNat < 128)

/-- The `n` bytes at `a` are the same in both. -/
def Agr (a : BitVec 64) (n : Nat) (d d' : DataMem) : Prop :=
  ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

end

public section

theorem Edge.agr {d d' : DataMem} {a : BitVec 64} {n i : Nat} (h : Edge d a n i) (hi : i ≤ n) (ha : Agr a n d d') :
    Edge d' a n i := by
  by_cases hn : i = n
  · exact .inr (.inl hn)
  · rcases h with h | h | ⟨b, h1, h2⟩ | ⟨h0, b, h1, h2⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨b, (ha i (by omega)).trans h1, h2⟩))
    · exact .inr (.inr (.inr ⟨h0, b, (ha (i - 1) (by omega)).trans h1, h2⟩))

theorem strAt_agr {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : StrAt d a n) (ha : Agr a n d d') :
    StrAt d' a n := by
  obtain ⟨cs, h1, h2⟩ := h
  exact ⟨cs, fun i hi ↦ (ha i (by omega)).trans (h1 i hi), h2⟩

/-- The bytes of a character of more than one byte are not ASCII. -/
theorem char_high {c : Char} (h : 2 ≤ (String.utf8EncodeChar c).length) :
    ∀ b ∈ String.utf8EncodeChar c, 128 ≤ b.toNat := by
  rcases char_cases c with ⟨a, e, -⟩ | ⟨a, b, e, ha, hb⟩ | ⟨a, b, x, e, ha, hb, hx⟩ | ⟨a, b, x, y, e, ha, hb, hx, hy⟩
  · rw [e, List.length_singleton] at h
    omega
  all_goals
    unfold Cont at *
    intro z hz
    rw [e] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  · rcases hz with rfl | rfl <;> omega
  · rcases hz with rfl | rfl | rfl <;> omega
  · rcases hz with rfl | rfl | rfl | rfl <;> omega

/-- **The characters before an edge.** -/
theorem enc_cut (cs : List Char) : ∀ i ≤ len cs, (i = 0 ∨ i = len cs ∨ (∃ b, (enc cs)[i]? = some b ∧ b.toNat < 128) ∨
    (0 < i ∧ ∃ b, (enc cs)[i - 1]? = some b ∧ b.toNat < 128)) → ∃ A Z, cs = A ++ Z ∧ len A = i := by
  induction cs with
  | nil => exact fun i hi _ ↦ ⟨[], [], rfl, (Nat.le_zero.mp hi).symm⟩
  | cons c cs ih =>
    intro i hi h
    have hw := len_single_pos c
    have hl : len (c :: cs) = len [c] + len cs := len_append [c] cs
    have he : enc (c :: cs) = String.utf8EncodeChar c ++ enc cs := by rw [← enc_single c]; exact enc_append [c] cs
    have hlc : (String.utf8EncodeChar c).length = len [c] := (len_single c).symm
    rw [he, hl] at h
    rw [hl] at hi
    by_cases h0 : i = 0
    · exact ⟨[], c :: cs, rfl, h0.symm⟩
    by_cases hiw : i < len [c]
    · -- Inside the first character.
      have high : ∀ j b, j < len [c] → (String.utf8EncodeChar c ++ enc cs)[j]? = some b → 128 ≤ b.toNat :=
        fun j b hj hb ↦ by
          rw [List.getElem?_append_left (by omega)] at hb
          exact char_high (by omega) b (List.mem_of_getElem? hb)
      rcases h with h | h | ⟨b, hb, hb'⟩ | ⟨-, b, hb, hb'⟩
      · exact absurd h h0
      · omega
      · have := high i b hiw hb
        omega
      · have := high (i - 1) b (by omega) hb
        omega
    · obtain ⟨A, Z, hA, hA'⟩ := ih (i - len [c]) (by omega) (by
        rcases h with h | h | ⟨b, hb, hb'⟩ | ⟨-, b, hb, hb'⟩
        · exact absurd h h0
        · exact .inr (.inl (by omega))
        · rw [List.getElem?_append_right (by omega), hlc] at hb
          exact .inr (.inr (.inl ⟨b, hb, hb'⟩))
        · by_cases hx : i = len [c]
          · exact .inl (by omega)
          · rw [List.getElem?_append_right (by omega), hlc, show i - 1 - len [c] = i - len [c] - 1 by omega] at hb
            exact .inr (.inr (.inr ⟨by omega, b, hb, hb'⟩)))
      refine ⟨c :: A, Z, by rw [hA]; rfl, ?_⟩
      rw [show len (c :: A) = len [c] + len A from len_append [c] A, hA']
      omega

/-- **The part of a text between two edges is a text.** -/
theorem strAt_cut {d : DataMem} {a : BitVec 64} {n i j : Nat} (h : StrAt d a n) (hij : i ≤ j) (hj : j ≤ n)
    (ei : Edge d a n i) (ej : Edge d a n j) : StrAt d (a + BitVec.ofNat 64 i) (j - i) := by
  obtain ⟨cs, hb, hn⟩ := h
  have hb : BytesAt d a (enc cs) := hb
  have hn : len cs = n := hn
  -- A byte in memory is the text's.
  have byte : ∀ x b, x < len cs → d.get? (a + BitVec.ofNat 64 x) = some b → (enc cs)[x]? = some b := fun x b hx hb' ↦ by
    have hx : x < (enc cs).length := hx
    rw [List.getElem?_eq_getElem hx, ← hb', hb x hx]
  subst hn
  obtain ⟨A, Z, hA, hA'⟩ := enc_cut cs j hj (by
    by_cases hx : j = len cs
    · exact .inr (.inl hx)
    · exact ej.imp id (.imp id (.imp (fun ⟨b, g1, g2⟩ ↦ ⟨b, byte _ b (by omega) g1, g2⟩)
        fun ⟨g0, b, g1, g2⟩ ↦ ⟨g0, b, byte _ b (by omega) g1, g2⟩)))
  -- The bytes of the first part.
  have part : ∀ x b, x < j → (enc cs)[x]? = some b → (enc A)[x]? = some b := fun x b hx hb' ↦ by
    have hx : x < (enc A).length := show x < len A by omega
    rwa [hA, enc_append, List.getElem?_append_left hx] at hb'
  obtain ⟨A1, N, hN, hN'⟩ := enc_cut A i (by omega) (by
    by_cases hx : i = j
    · exact .inr (.inl (by omega))
    · rcases ei with e | e | ⟨b, g1, g2⟩ | ⟨g0, b, g1, g2⟩
      · exact .inl e
      · omega
      · exact .inr (.inr (.inl ⟨b, part _ b (by omega) (byte _ b (by omega) g1), g2⟩))
      · exact .inr (.inr (.inr ⟨g0, b, part _ b (by omega) (byte _ b (by omega) g1), g2⟩)))
  have h1 := strAt_part (Z := Z) hb (show cs = A1 ++ (N ++ Z) by rw [hA, hN, List.append_assoc])
  have h2 : len N = j - i := by
    have := len_append A1 N
    rw [← hN] at this
    omega
  rwa [hN', h2] at h1

end

end ProverAsm.Runtime.Topo
