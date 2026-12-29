import Bridge.Elf.X64.BinaryBridge
import Batteries.Data.String.Lemmas

/-!
# The symbol of a GOT slot's label

The search takes `sym` from `sym@GOTPCREL` with `String.splitOn`, which the kernel does not evaluate (it recurses on a
well-founded order). `gotSym_label`: it is `sym` for a name without `@`. `gotSym_some`: a label with a symbol is its slot
label, so a label with another end has none.
-/

namespace Wave0.Disc

open String NativeRustcX64 NativeRustcX64.BinaryBridge

def sepL : List Char := "@GOTPCREL".toList

/-- The pieces of a list between its separators, joined again. -/
def joinL (sep : List Char) : List (List Char) → List Char
  | [] => []
  | [x] => x
  | x :: y :: r => x ++ sep ++ joinL sep (y :: r)

theorem get_at (a b : List Char) (c : Char) : Pos.Raw.get (ofList (a ++ c :: b)) ⟨utf8Len a⟩ = c := get_of_valid a (c :: b)

/-- **What `splitOn` returns, joined, is the text**: at the state where `l` is done, `m` belongs to the next piece and
`p`, a proper prefix of the separator, has matched. -/
theorem split_join (sep : List Char) : ∀ (n : Nat) (l m p d r : List Char) (acc : List String), sep = p ++ d → d ≠ [] →
    (p.length + r.length) * (sep.length + 1) + d.length ≤ n →
    ∃ L : List (List Char), L ≠ [] ∧ joinL sep L = m ++ p ++ r ∧
      splitOnAux (ofList (l ++ m ++ p ++ r)) (ofList sep) ⟨utf8Len l⟩ ⟨utf8Len (l ++ m ++ p)⟩ ⟨utf8Len p⟩ acc =
        acc.reverse ++ L.map ofList := by
  intro n
  induction n with
  | zero =>
    intro l m p d r acc hs hd hn
    have : d.length ≠ 0 := fun h => hd (List.eq_nil_of_length_eq_zero h)
    omega
  | succ n ih =>
    intro l m p d r acc hs hd hn
    unfold splitOnAux
    cases r with
    | nil =>
      have h1 : Pos.Raw.atEnd (ofList (l ++ m ++ p ++ [])) ⟨utf8Len (l ++ m ++ p)⟩ = true := (atEnd_of_valid _ _).mpr rfl
      rw [ite_eq_left h1]
      refine ⟨[m ++ p], by simp, by simp [joinL], ?_⟩
      have h2 := extract_of_valid l (m ++ p) []
      simp only [List.append_assoc, List.append_nil, utf8Len_append] at h2 ⊢
      rw [h2]
      simp
    | cons c r =>
      have h1 : ¬ Pos.Raw.atEnd (ofList (l ++ m ++ p ++ c :: r)) ⟨utf8Len (l ++ m ++ p)⟩ = true := fun h => by
        have := (atEnd_of_valid _ _).mp h
        cases this
      rw [ite_eq_right h1]
      cases d with
      | nil => exact absurd rfl hd
      | cons x d =>
        have h2 : Pos.Raw.get (ofList (l ++ m ++ p ++ c :: r)) ⟨utf8Len (l ++ m ++ p)⟩ = c := get_at _ _ _
        have h3 : Pos.Raw.get (ofList sep) ⟨utf8Len p⟩ = x := by rw [hs]; exact get_at _ _ _
        have h4 : Pos.Raw.next (ofList (l ++ m ++ p ++ c :: r)) ⟨utf8Len (l ++ m ++ p)⟩ = ⟨utf8Len (l ++ m ++ (p ++ [c]))⟩ := by
          rw [next_of_valid]
          simp [utf8Len_append, Nat.add_assoc]
        rw [h2, h3]
        dsimp only
        have hlen : sep.length = p.length + (d.length + 1) := by rw [hs]; simp
        simp only [List.length_cons] at hn
        by_cases hcx : c = x
        · subst hcx
          rw [ite_eq_left (beq_self_eq_true c), h4]
          have h5 : Pos.Raw.next (ofList sep) ⟨utf8Len p⟩ = ⟨utf8Len (p ++ [c])⟩ := by
            rw [hs, next_of_valid]
            simp [utf8Len_append]
          rw [h5]
          have h6 : Pos.Raw.atEnd (ofList sep) ⟨utf8Len (p ++ [c])⟩ = true ↔ d = [] := by
            have := atEnd_of_valid (p ++ [c]) d
            rwa [List.append_assoc, List.singleton_append, ← hs] at this
          cases d with
          | nil =>
            rw [ite_eq_left (h6.mpr rfl)]
            have hsep : sep = p ++ [c] := hs
            have h7 : (⟨utf8Len (l ++ m ++ (p ++ [c]))⟩ : Pos.Raw).unoffsetBy ⟨utf8Len (p ++ [c])⟩ =
                ⟨utf8Len l + utf8Len m⟩ := by
              apply Pos.Raw.ext
              rw [Pos.Raw.byteIdx_unoffsetBy]
              simp only [utf8Len_append]
              omega
            have h8 := extract_of_valid l m (p ++ c :: r)
            obtain ⟨L, hL, hj, he⟩ := ih (l ++ m ++ sep) [] [] sep r (ofList m :: acc) rfl (by rw [hsep]; simp) (by
              simp only [List.length_nil, Nat.zero_add]
              have : (p.length + (r.length + 1)) * (sep.length + 1) =
                r.length * (sep.length + 1) + (p.length + 1) * (sep.length + 1) := by
                rw [← Nat.add_mul]
                congr 1
                omega
              have h9 : sep.length + 1 ≤ (p.length + 1) * (sep.length + 1) := Nat.le_mul_of_pos_left _ (by omega)
              omega)
            refine ⟨m :: L, by simp, ?_, ?_⟩
            · cases L with
              | nil => exact absurd rfl hL
              | cons y L =>
                rw [joinL, hj, hsep]
                simp
            · rw [h7]
              simp only [List.append_assoc, List.singleton_append, List.append_nil, hsep, utf8Len_nil] at he h8 ⊢
              rw [h8]
              refine he.trans ?_
              simp
          | cons y d =>
            rw [ite_eq_right (fun h => by have := h6.mp h; cases this)]
            obtain ⟨L, hL, hj, he⟩ := ih l m (p ++ [c]) (y :: d) r acc (by rw [hs]; simp) (by simp) (by
              simp only [List.length_append, List.length_cons, List.length_nil] at hn ⊢
              have : p.length + (0 + 1) + r.length = p.length + (r.length + 1) := by omega
              rw [this]
              omega)
            refine ⟨L, hL, by rw [hj]; simp, ?_⟩
            simp only [List.append_assoc, List.singleton_append] at he ⊢
            exact he
        · rw [ite_eq_right (by simpa using hcx)]
          -- the failed match gives its first character to the piece
          obtain ⟨z, w, hzw⟩ : ∃ z w, p ++ c :: r = z :: w := by cases p <;> exact ⟨_, _, rfl⟩
          have hun : (⟨utf8Len (l ++ m ++ p)⟩ : Pos.Raw).unoffsetBy ⟨utf8Len p⟩ = ⟨utf8Len (l ++ m)⟩ := by
            apply Pos.Raw.ext
            rw [Pos.Raw.byteIdx_unoffsetBy]
            simp only [utf8Len_append]
            omega
          have hw : w.length = p.length + r.length := by
            have := congrArg List.length hzw
            simp only [List.length_append, List.length_cons] at this
            omega
          have ht : l ++ m ++ p ++ c :: r = (l ++ m) ++ z :: w := by rw [← hzw]; simp
          obtain ⟨L, hL, hj, he⟩ := ih l (m ++ [z]) [] sep w acc rfl (by rw [hs]; simp) (by
            simp only [List.length_nil, Nat.zero_add]
            rw [hw]
            have : (p.length + (r.length + 1)) * (sep.length + 1) =
              (p.length + r.length) * (sep.length + 1) + (sep.length + 1) := by
              rw [← Nat.add_assoc, Nat.succ_mul]
            omega)
          refine ⟨L, hL, ?_, ?_⟩
          · rw [hj, List.append_assoc m p, hzw]
            simp
          · rw [hun, ht, next_of_valid]
            simp only [List.append_assoc, List.singleton_append, List.append_nil, utf8Len_nil,
              utf8Len_append, utf8Len_cons, Nat.zero_add] at he ⊢
            rw [Nat.add_assoc]
            exact he

/-- A label with a symbol is the symbol's slot label. -/
theorem gotSym_some {l s : Label} (h : gotSymOf? l = some s) : l.toList = s.toList ++ sepL := by
  unfold gotSymOf? splitOn at h
  rw [ite_eq_right (by decide)] at h
  obtain ⟨L, -, hj, he⟩ := split_join sepL _ [] [] [] sepL l.toList [] rfl (by decide) (Nat.le_refl _)
  have e0 : splitOnAux l "@GOTPCREL" 0 0 0 [] = L.map ofList := by
    have h1 : ofList l.toList = l := ofList_toList
    have h2 : ofList sepL = "@GOTPCREL" := ofList_toList
    simp only [List.nil_append, List.reverse_nil, h1, h2, utf8Len_nil] at he
    exact he
  rw [e0] at h
  split at h
  · rename_i s' e
    cases h
    match L, e with
    | [a, b], e =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
      obtain ⟨rfl, hb⟩ := e
      have hb : b = [] := by simpa using hb
      subst hb
      simp only [joinL, List.nil_append, List.append_nil] at hj
      rw [toList_ofList, ← hj]
    | [], e => simp at e
    | [_], e => simp at e
    | _ :: _ :: _ :: _, e => simp at e
  · cases h

/-- Text without the separator's first character goes to the piece. -/
theorem split_skip {x : Char} {sep : List Char} : ∀ (a l m r : List Char) (acc : List String), x ∉ a →
    splitOnAux (ofList (l ++ m ++ (a ++ r))) (ofList (x :: sep)) ⟨utf8Len l⟩ ⟨utf8Len (l ++ m)⟩ 0 acc =
      splitOnAux (ofList (l ++ (m ++ a) ++ r)) (ofList (x :: sep)) ⟨utf8Len l⟩ ⟨utf8Len (l ++ (m ++ a))⟩ 0 acc
  | [], l, m, r, acc, _ => by simp
  | c :: a, l, m, r, acc, h => by
    have hc : c ≠ x := fun e => h (by rw [e]; exact List.mem_cons_self)
    have ih := split_skip (sep := sep) a l (m ++ [c]) r acc fun e => h (List.mem_cons_of_mem _ e)
    have e1 : m ++ [c] ++ a = m ++ c :: a := by simp
    rw [e1] at ih
    rw [← ih]
    conv => lhs; unfold splitOnAux
    have h1 : ¬ Pos.Raw.atEnd (ofList (l ++ m ++ (c :: a ++ r))) ⟨utf8Len (l ++ m)⟩ = true := fun h => by
      have := (atEnd_of_valid _ _).mp h
      cases this
    have h2 : Pos.Raw.get (ofList (l ++ m ++ (c :: a ++ r))) ⟨utf8Len (l ++ m)⟩ = c := get_at _ _ _
    have h3 : Pos.Raw.get (ofList (x :: sep)) 0 = x := get_at [] sep x
    have h4 : Pos.Raw.next (ofList (l ++ m ++ (c :: a ++ r))) ⟨utf8Len (l ++ m)⟩ = ⟨utf8Len (l ++ (m ++ [c]))⟩ := by
      rw [List.cons_append, next_of_valid]
      simp [utf8Len_append, Nat.add_assoc]
    rw [ite_eq_right h1, h2, h3, ite_eq_right (by simpa using hc), Pos.Raw.unoffsetBy_zero, h4]
    simp

/-- The rest `d` of the separator matches. -/
theorem split_match {sep : List Char} (l m r : List Char) (acc : List String) : ∀ (d p : List Char), sep = p ++ d → d ≠ [] →
    splitOnAux (ofList (l ++ m ++ p ++ (d ++ r))) (ofList sep) ⟨utf8Len l⟩ ⟨utf8Len (l ++ m ++ p)⟩ ⟨utf8Len p⟩ acc =
      splitOnAux (ofList (l ++ m ++ sep ++ r)) (ofList sep) ⟨utf8Len (l ++ m ++ sep)⟩ ⟨utf8Len (l ++ m ++ sep)⟩ 0
        (ofList m :: acc)
  | [], _, _, h => absurd rfl h
  | c :: d, p, hs, _ => by
    have h1 : ¬ Pos.Raw.atEnd (ofList (l ++ m ++ p ++ (c :: d ++ r))) ⟨utf8Len (l ++ m ++ p)⟩ = true := fun h => by
      have := (atEnd_of_valid _ _).mp h
      cases this
    have h2 : Pos.Raw.get (ofList (l ++ m ++ p ++ (c :: d ++ r))) ⟨utf8Len (l ++ m ++ p)⟩ = c := get_at _ _ _
    have h3 : Pos.Raw.get (ofList sep) ⟨utf8Len p⟩ = c := by rw [hs]; exact get_at _ _ _
    have h4 : Pos.Raw.next (ofList (l ++ m ++ p ++ (c :: d ++ r))) ⟨utf8Len (l ++ m ++ p)⟩ =
        ⟨utf8Len (l ++ m ++ (p ++ [c]))⟩ := by
      rw [List.cons_append, next_of_valid]
      simp [utf8Len_append, Nat.add_assoc]
    have h5 : Pos.Raw.next (ofList sep) ⟨utf8Len p⟩ = ⟨utf8Len (p ++ [c])⟩ := by
      rw [hs, next_of_valid]
      simp [utf8Len_append]
    have h6 : Pos.Raw.atEnd (ofList sep) ⟨utf8Len (p ++ [c])⟩ = true ↔ d = [] := by
      have := atEnd_of_valid (p ++ [c]) d
      rwa [List.append_assoc, List.singleton_append, ← hs] at this
    conv => lhs; unfold splitOnAux
    rw [ite_eq_right h1, h2, h3, ite_eq_left (beq_self_eq_true c), h4, h5]
    dsimp only
    cases d with
    | nil =>
      rw [ite_eq_left (h6.mpr rfl)]
      have h7 : (⟨utf8Len (l ++ m ++ (p ++ [c]))⟩ : Pos.Raw).unoffsetBy ⟨utf8Len (p ++ [c])⟩ =
          ⟨utf8Len l + utf8Len m⟩ := by
        apply Pos.Raw.ext
        rw [Pos.Raw.byteIdx_unoffsetBy]
        simp only [utf8Len_append]
        omega
      have h8 := extract_of_valid l m (p ++ ([c] ++ r))
      have h9 : l ++ m ++ p ++ ([c] ++ r) = l ++ m ++ (p ++ ([c] ++ r)) := by rw [List.append_assoc (l ++ m)]
      rw [h7, h9, h8, hs, ← List.append_assoc p, ← List.append_assoc (l ++ m)]
    | cons y d =>
      rw [ite_eq_right (fun h => by have := h6.mp h; cases this)]
      have ih := split_match (sep := sep) l m r acc (y :: d) (p ++ [c]) (by rw [hs]; simp) (by simp)
      rw [← ih]
      simp

/-- The symbol of a slot's label, for a name without `@`. -/
theorem gotSym_label {s : Label} (h : '@' ∉ s.toList) : gotSymOf? (gotLabel s) = some s := by
  have h2 : ofList sepL = "@GOTPCREL" := ofList_toList
  have hl : gotLabel s = ofList (s.toList ++ sepL) := by
    rw [ofList_append, h2, ofList_toList]
    rfl
  have e1 := split_skip (sep := "GOTPCREL".toList) s.toList [] [] sepL [] h
  have e2 := split_match (sep := sepL) [] s.toList [] [] sepL [] rfl (by decide)
  have e3 : ∀ acc, splitOnAux (ofList ([] ++ s.toList ++ sepL ++ [])) (ofList sepL) ⟨utf8Len ([] ++ s.toList ++ sepL)⟩
      ⟨utf8Len ([] ++ s.toList ++ sepL)⟩ 0 acc = (ofList [] :: acc).reverse := by
    intro acc
    unfold splitOnAux
    have h3 := extract_of_valid ([] ++ s.toList ++ sepL) [] []
    simp only [utf8Len_nil, Nat.add_zero] at h3
    have h4 : Pos.Raw.atEnd (ofList ([] ++ s.toList ++ sepL ++ [])) ⟨utf8Len ([] ++ s.toList ++ sepL)⟩ = true :=
      (atEnd_of_valid _ _).mpr rfl
    rw [ite_eq_left h4]
    simp only [List.append_nil] at h3 ⊢
    rw [h3]
  have hsep : sepL = '@' :: "GOTPCREL".toList := by decide
  unfold gotSymOf? splitOn
  rw [ite_eq_right (by decide)]
  have e : splitOnAux (gotLabel s) "@GOTPCREL" 0 0 0 [] = [s, ""] := by
    rw [hl, ← h2]
    rw [← hsep] at e1
    simp only [List.nil_append, List.append_nil, utf8Len_nil] at e1 e2 e3
    refine e1.trans (e2.trans ((e3 _).trans ?_))
    simp [ofList_toList]
  rw [e]
  rfl

end Wave0.Disc
