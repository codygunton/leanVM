module

public import Bridge.Elf.X64.BinaryBridge
import all Init.Data.String.Legacy
import Batteries.Data.String.Lemmas
import ProverAsm.Heavy

/-!
# `gotSymOf?` is the inverse of `gotLabel`

The old search reads the symbol of an import slot from the label with `String.splitOn`, for which the library has no lemma. `gotSymOf_sound`: a symbol that it returns gives the label back. `gotSymOf_label`: it returns the symbol of `gotLabel s`, for a name `s` without `@`.
-/

namespace ProverAsm.P02CertSrc

open NativeRustcX64 NativeRustcX64.BinaryBridge String

public section

private theorem ofList_len (l : List Char) (p : Pos.Raw) (h : p = ⟨utf8Len l⟩) (l' : List Char) : p.atEnd (ofList (l ++ l')) = decide (l' = []) := by
  subst h
  rw [Bool.eq_iff_iff, atEnd_of_valid, decide_eq_true_iff]

/-- One step of the search for the separator `p ++ d :: q`: `l` is done, `m` is the piece so far, `p` the part of the separator that is matched. -/
private theorem step_end (l m p q : List Char) (r : List String) :
    splitOnAux (ofList (l ++ m ++ p)) (ofList (p ++ q)) ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m + utf8Len p⟩ ⟨utf8Len p⟩ r = r.reverse ++ [ofList (m ++ p)] := by
  rw [splitOnAux, ite_eq_left]
  · have := extract_of_valid l (m ++ p) []
    rw [utf8Len_append, List.append_nil, ← List.append_assoc, ← Nat.add_assoc] at this
    rw [this, List.reverse_cons]
  · rw [show l ++ m ++ p = l ++ m ++ p ++ [] by simp, ofList_len (l ++ m ++ p) _ (by simp [Nat.add_assoc])]
    rfl

private theorem step_eq (l m p q rest : List Char) (c : Char) (r : List String) :
    splitOnAux (ofList (l ++ m ++ p ++ c :: rest)) (ofList (p ++ c :: q)) ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m + utf8Len p⟩ ⟨utf8Len p⟩ r =
      if q = [] then splitOnAux (ofList (l ++ m ++ p ++ c :: rest)) (ofList (p ++ c :: q)) ⟨utf8Len (l ++ m ++ p ++ [c])⟩ ⟨utf8Len (l ++ m ++ p ++ [c])⟩ 0 (ofList m :: r)
      else splitOnAux (ofList (l ++ m ++ p ++ c :: rest)) (ofList (p ++ c :: q)) ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m + utf8Len (p ++ [c])⟩ ⟨utf8Len (p ++ [c])⟩ r := by
  have e : (⟨utf8Len l + utf8Len m + utf8Len p⟩ : Pos.Raw) = ⟨utf8Len (l ++ m ++ p)⟩ := by simp [Nat.add_assoc]
  have e1 : utf8Len p + c.utf8Size = utf8Len (p ++ [c]) := by simp
  have e2 : utf8Len (l ++ m ++ p) + c.utf8Size = utf8Len (l ++ m ++ p ++ [c]) := by simp [Nat.add_assoc]
  have e3 : (⟨utf8Len (l ++ m ++ p ++ [c])⟩ : Pos.Raw).unoffsetBy ⟨utf8Len (p ++ [c])⟩ = ⟨utf8Len l + utf8Len m⟩ := by
    simp only [Pos.Raw.unoffsetBy, utf8Len_append]
    congr 1
    omega
  have e4 : Pos.Raw.extract (ofList (l ++ m ++ p ++ c :: rest)) ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m⟩ = ofList m := by
    have := extract_of_valid l m (p ++ c :: rest)
    rwa [← List.append_assoc] at this
  have e5 : (⟨utf8Len (p ++ [c])⟩ : Pos.Raw).atEnd (ofList (p ++ c :: q)) = decide (q = []) := by
    rw [show p ++ c :: q = (p ++ [c]) ++ q by simp, ofList_len (p ++ [c]) _ rfl]
  rw [splitOnAux, e, ofList_len _ _ rfl, ite_eq_right (by simp), get_of_valid, get_of_valid]
  simp only [List.headD_cons, beq_self_eq_true, ite_true]
  rw [next_of_valid, next_of_valid, e1, e2, e3, e4, e5]
  by_cases hq : q = []
  · simp only [hq, decide_true, ite_true]
  · simp only [hq, decide_false, ite_false, Bool.false_eq_true]
    congr 2
    simp [Nat.add_assoc]

private theorem step_ne (l m p q rest : List Char) (c d : Char) (hc : c ≠ d) (r : List String) :
    splitOnAux (ofList (l ++ m ++ p ++ c :: rest)) (ofList (p ++ d :: q)) ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m + utf8Len p⟩ ⟨utf8Len p⟩ r =
      splitOnAux (ofList (l ++ m ++ p ++ c :: rest)) (ofList (p ++ d :: q)) ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m + ((p ++ c :: rest).headD default).utf8Size⟩ 0 r := by
  have e : (⟨utf8Len l + utf8Len m + utf8Len p⟩ : Pos.Raw) = ⟨utf8Len (l ++ m ++ p)⟩ := by simp [Nat.add_assoc]
  have e3 : (⟨utf8Len (l ++ m ++ p)⟩ : Pos.Raw).unoffsetBy ⟨utf8Len p⟩ = ⟨utf8Len (l ++ m)⟩ := by
    simp only [Pos.Raw.unoffsetBy, utf8Len_append]
    congr 1
    omega
  rw [splitOnAux, e, ofList_len _ _ rfl, ite_eq_right (by simp), get_of_valid, get_of_valid]
  simp only [List.headD_cons, beq_iff_eq, hc, ite_false]
  rw [e3, List.append_assoc (l ++ m) p, next_of_valid', utf8Len_append]

/-- The pieces with the separator between them. -/
private def joined (sep : List Char) : List String → List Char
  | [] => []
  | [x] => x.toList
  | x :: y :: xs => x.toList ++ sep ++ joined sep (y :: xs)

private theorem split_joined (l m p q rest : List Char) (d : Char) (r : List String) :
    ∃ t, t ≠ [] ∧ splitOnAux (ofList (l ++ m ++ p ++ rest)) (ofList (p ++ d :: q)) ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m + utf8Len p⟩ ⟨utf8Len p⟩ r = r.reverse ++ t ∧
      joined (p ++ d :: q) t = m ++ p ++ rest := by
  match rest with
  | [] => exact ⟨[ofList (m ++ p)], by simp, by rw [List.append_nil]; exact step_end l m p (d :: q) r, by simp [joined]⟩
  | c :: rest =>
    by_cases hc : c = d
    · subst hc
      rw [step_eq]
      split
      · next hq =>
        subst hq
        obtain ⟨t, h1, h2, h3⟩ : ∃ t, t ≠ [] ∧ splitOnAux (ofList (l ++ m ++ p ++ c :: rest)) (ofList (p ++ [c])) ⟨utf8Len (l ++ m ++ p ++ [c])⟩ ⟨utf8Len (l ++ m ++ p ++ [c])⟩ 0 (ofList m :: r) =
            (ofList m :: r).reverse ++ t ∧ joined (p ++ [c]) t = rest := by
          have e : l ++ m ++ p ++ c :: rest = (l ++ m ++ p ++ [c]) ++ [] ++ [] ++ rest := by simp
          rw [e]
          cases hp : p ++ [c] with
          | nil => simp at hp
          | cons d' q' =>
            have := split_joined (l ++ m ++ p ++ [c]) [] [] q' rest d' (ofList m :: r)
            simpa using this
        refine ⟨ofList m :: t, by simp, by rw [h2]; simp, ?_⟩
        cases t with
        | nil => exact absurd rfl h1
        | cons x xs => rw [joined, h3]; simp
      · next hq =>
        cases q with
        | nil => exact absurd rfl hq
        | cons d' q' =>
          have := split_joined l m (p ++ [c]) q' rest d' r
          simpa using this
    · rw [step_ne l m p q rest c d hc]
      cases p with
      | nil =>
        have := split_joined l (m ++ [c]) [] q rest d r
        simpa [Nat.add_assoc] using this
      | cons a p' =>
        have := split_joined l (m ++ [a]) [] (p' ++ d :: q) (p' ++ c :: rest) a r
        simpa [Nat.add_assoc] using this
termination_by (p.length + rest.length, q.length)
decreasing_by
  all_goals simp_wf
  all_goals simp_all
  all_goals omega

/-- **A symbol that the search reads from a label gives the label back.** -/
theorem gotSymOf_sound {l s : Label} (h : gotSymOf? l = some s) : l = gotLabel s := by
  unfold gotSymOf? splitOn at h
  rw [ite_eq_right (by decide)] at h
  obtain ⟨t, -, h2, h3⟩ := split_joined [] [] [] "GOTPCREL".toList l.toList '@' []
  have e : splitOnAux l "@GOTPCREL" 0 0 0 [] = t := by simpa using h2
  rw [e] at h
  split at h
  · next sym => 
    cases h
    refine String.toList_inj.mp ?_
    unfold gotLabel
    rw [String.toList_append]
    simpa [joined] using h3.symm
  · cases h

private theorem split_rest (l m p q : List Char) (hq : q ≠ []) (r : List String) :
    splitOnAux (ofList (l ++ m ++ p ++ q)) (ofList (p ++ q)) ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m + utf8Len p⟩ ⟨utf8Len p⟩ r = r.reverse ++ [ofList m, ""] := by
  match q with
  | c :: q =>
    rw [step_eq]
    split
    · next h =>
      subst h
      have := step_end (l ++ m ++ p ++ [c]) [] [] (p ++ [c]) (ofList m :: r)
      simpa using this
    · next h =>
      have := split_rest l m (p ++ [c]) q h r
      simpa using this

private theorem split_at (d : Char) (q : List Char) : ∀ (x m : List Char), d ∉ x →
    splitOnAux (ofList (m ++ x ++ d :: q)) (ofList (d :: q)) 0 ⟨utf8Len m⟩ 0 [] = [ofList (m ++ x), ""]
  | [], m, _ => by
    have := split_rest [] m [] (d :: q) (by simp) []
    simpa using this
  | c :: x, m, h => by
    have h1 := step_ne [] m [] q (x ++ d :: q) c d (fun e ↦ h (e ▸ List.mem_cons_self)) []
    have h2 := split_at d q x (m ++ [c]) fun e ↦ h (List.mem_cons_of_mem _ e)
    simp at h1 h2 ⊢
    exact h1.trans h2

/-- **The search reads the symbol of a slot's label**, for a name without `@`. -/
theorem gotSymOf_label {s : Label} (h : '@' ∉ s.toList) : gotSymOf? (gotLabel s) = some s := by
  have := split_at '@' "GOTPCREL".toList s.toList [] h
  have e : splitOnAux (gotLabel s) "@GOTPCREL" 0 0 0 [] = [s, ""] := by
    have e1 : ofList ([] ++ s.toList ++ '@' :: "GOTPCREL".toList) = gotLabel s := by
      refine String.toList_inj.mp ?_
      unfold gotLabel
      rw [String.toList_append, String.toList_ofList]
      rfl
    rw [e1] at this
    simpa using this
  unfold gotSymOf? splitOn
  rw [ite_eq_right (by decide), e]
  split
  · next h => exact congrArg some (List.cons.inj h).1.symm
  · next h => exact absurd rfl (h s)

end

#guard_axioms gotSymOf_sound
#guard_axioms gotSymOf_label

end ProverAsm.P02CertSrc
