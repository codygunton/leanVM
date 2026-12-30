module

public import ProverAsm.Witness.ImageContent
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.AuxLemma
import ProverAsm.Heavy

/-!
# The checks of an image's pieces, for the kernel

`checkAll` compares each pair of the pieces whose label comes twice. Two things in it are costly in the kernel:

- **pairs**: here the lists are first split by `n` bits of the labels' numbers, so only pieces of one part are compared (`splitAll`, `coverSplit`);
- **the text of a long name**: the kernel makes a string's bytes with one `concat` for each, so a function's name of `n` characters costs `n²` steps. A relocated word holds such a
  name. `repWord` replaces each word by the first word of the list at the same place, and `S.map (repWord S) = S` by `rfl` says that they are equal: there the kernel compares two
  literals and evaluates neither (`kernel_rfl`). So `agreeKey` compares no names (`words_one`).

The meaning is that of `checkAll`: `consistent_of_split`.
-/

public meta section

open Lean Elab Tactic Meta in
/-- Closes `a = b` by `rfl`, which only the kernel checks. -/
elab "kernel_rfl" : tactic => withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  let some (α, a, _) := ty.eq? | throwError "kernel_rfl: not an equality"
  if ty.hasMVar || ty.hasFVar then throwError "kernel_rfl: the statement is not closed"
  g.assign (mkConst (← mkAuxLemma [] ty (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α a)))

end

namespace ProverAsm.Witness.ImageWindows

open NativeRustcX64 ProverAsm.Runtime
open NativeRustc.ElfWitness (labelKey labelKey_inj)
open ProverAsm.Witness.Bits
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-! ## The words at one place -/

/-- The words `a` and `t` are at one offset of one label. -/
def samePlace (a t : Label × Nat × Label) : Bool := Nat.beq (labelKey a.1) (labelKey t.1) && Nat.beq a.2.1 t.2.1

/-- The first word of `S` at the place of `a`. -/
def repWord (S : List (Label × Nat × Label)) (a : Label × Nat × Label) : Label × Nat × Label := (S.find? (samePlace a)).getD a

/-- Two words of `P` at one place hold one address. -/
def WordsOne (P : List Piece) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ l l', p.src = .word l → q.src = .word l' → p.label = q.label → p.off = q.off → l = l'

theorem map_self {α : Type _} {f : α → α} : ∀ {S : List α}, S.map f = S → ∀ a ∈ S, f a = a
  | [], _, _, h => absurd h List.not_mem_nil
  | b :: S, h, a, ha => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h1
    · exact map_self h2 a ha

/-- **The words of an image at one place are equal**, from an equation that the kernel checks without evaluating a name. -/
theorem words_one {I : Image} (h : I.slots.map (repWord I.slots) = I.slots) : WordsOne (pieces I) := by
  have key : ∀ {p l}, p ∈ pieces I → p.src = .word l → (p.label, p.off, l) ∈ I.slots := fun {p l} hp hl ↦ by
    simp only [pieces, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
    · cases hl
    · cases hl
    · cases hl
      exact ht
    · cases hl
    · cases hl
  intro p hp q hq l l' hl hl' e1 e2
  have h1 := map_self h _ (key hp hl)
  have h2 := map_self h _ (key hq hl')
  have e : samePlace (p.label, p.off, l) = samePlace (q.label, q.off, l') := by unfold samePlace; rw [e1, e2]
  unfold repWord at h1 h2
  cases hf : I.slots.find? (samePlace (p.label, p.off, l)) with
  | none =>
    have := List.find?_eq_none.mp hf _ (key hp hl)
    simp [samePlace] at this
  | some t =>
    rw [hf] at h1
    rw [← e, hf] at h2
    exact congrArg (·.2.2) (h1.symm.trans h2)

/-! ## The pairs, split -/

/-- `sameSrc`, where two words agree at one offset. -/
def sameSrcKey (o : Nat) (s : Src) (o' : Nat) (s' : Src) : Bool :=
  match s, s' with
  | .word _, .word _ => Nat.beq o o'
  | .bytes a, .bytes b => sameSrc o (.bytes a) o' (.bytes b)
  | .rel ts, .rel ts' => sameSrc o (.rel ts) o' (.rel ts')
  | _, _ => false

/-- `agree` with `sameSrcKey`. -/
def agreeKey (p q : Piece) : Bool :=
  !(Nat.beq (labelKey p.label) (labelKey q.label)) || (decide (p.off + p.src.len ≤ q.off) ||
    (decide (q.off + q.src.len ≤ p.off) || sameSrcKey p.off p.src q.off q.src))

/-- `checkPairs` with `agreeKey`. -/
def pairsKey : List Piece → Bool
  | [] => true
  | p :: ps => ps.all (agreeKey p) && pairsKey ps

/-- `pairsKey` of each part of `P`, split by the `n` low bits of `pieceBit`. -/
def splitCheck : Nat → List Piece → Bool
  | 0, P => pairsKey P
  | n + 1, P => splitCheck n (P.filter fun p ↦ hasBit (pieceBit p) n) && splitCheck n (P.filter fun p ↦ !(hasBit (pieceBit p) n))

/-- **The check of a list of pieces**, beside `WordsOne`. -/
noncomputable def splitAll (n : Nat) (P : List Piece) : Bool := splitCheck n (P.filter fun p ↦ hasBit (dupBits P) (pieceBit p))

theorem agreeKey_sound {P : List Piece} (H : WordsOne P) {p q : Piece} (hp : p ∈ P) (hq : q ∈ P) (h : agreeKey p q = true) : agree p q = true := by
  unfold agreeKey at h
  unfold agree
  cases hk : Nat.beq (labelKey p.label) (labelKey q.label) with
  | false => rfl
  | true =>
    have hl := labelKey_inj (Nat.eq_of_beq_eq_true hk)
    simp only [Bool.or_eq_true] at h ⊢
    refine h.imp (fun h ↦ by rw [hk] at h; cases h) (·.imp_right (·.imp_right fun h ↦ ?_))
    have hw := H p hp q hq
    generalize p.src = s at h hw ⊢
    generalize q.src = s' at h hw ⊢
    cases s with
    | bytes _ => cases s' with
      | bytes _ => exact h
      | word _ => cases h
      | rel _ => cases h
    | rel _ => cases s' with
      | rel _ => exact h
      | word _ => cases h
      | bytes _ => cases h
    | word l => cases s' with
      | word l' =>
        have he : p.off = q.off := Nat.eq_of_beq_eq_true h
        rw [hw l l' rfl rfl hl he, he]
        simp [sameSrc]
      | bytes _ => cases h
      | rel _ => cases h

theorem pairsKey_sound : ∀ {P : List Piece}, WordsOne P → pairsKey P = true → checkPairs P = true
  | [], _, _ => rfl
  | p :: ps, H, h => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    exact (Bool.and_eq_true _ _).mpr ⟨List.all_eq_true.mpr fun q hq ↦
      agreeKey_sound H List.mem_cons_self (List.mem_cons_of_mem _ hq) (List.all_eq_true.mp h1 q hq),
      pairsKey_sound (fun p hp q hq ↦ H p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)) h2⟩

theorem WordsOne.filter {P : List Piece} (H : WordsOne P) (f : Piece → Bool) : WordsOne (P.filter f) :=
  fun p hp q hq ↦ H p (List.mem_filter.mp hp).1 q (List.mem_filter.mp hq).1

theorem splitCheck_sound [Kraken.Labels] : ∀ {n : Nat} {P : List Piece}, WordsOne P → splitCheck n P = true → Consistent P
  | 0, _, H, h => checkPairs_sound (pairsKey_sound H h)
  | n + 1, P, H, h => fun p hp q hq ↦ by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    by_cases he : labelKey p.label = labelKey q.label
    · have hb : pieceBit p = pieceBit q := congrArg (Nat.mod · 65537) he
      cases hc : hasBit (pieceBit p) n with
      | true => exact splitCheck_sound (H.filter _) h1 p (List.mem_filter.mpr ⟨hp, hc⟩) q (List.mem_filter.mpr ⟨hq, hb ▸ hc⟩)
      | false => exact splitCheck_sound (H.filter _) h2 p (List.mem_filter.mpr ⟨hp, by rw [hc]; rfl⟩) q (List.mem_filter.mpr ⟨hq, by rw [← hb, hc]; rfl⟩)
    · exact agrees_of_key he

theorem consistent_of_split [Kraken.Labels] {n : Nat} {P : List Piece} (H : WordsOne P) (h : splitAll n P = true) : Consistent P := by
  intro p hp q hq
  by_cases he : labelKey p.label = labelKey q.label
  · have hb : pieceBit p = pieceBit q := congrArg (Nat.mod · 65537) he
    cases hd : hasBit (dupBits P) (pieceBit p) with
    | false =>
      rw [dup_unique hp hq hb hd]
      exact Agrees.refl q
    | true => exact splitCheck_sound (H.filter _) h p (List.mem_filter.mpr ⟨hp, hd⟩) q (List.mem_filter.mpr ⟨hq, (congrArg (hasBit (dupBits P)) hb).symm.trans hd⟩)
  · exact agrees_of_key he

/-! ## Numbers in a list, split -/

/-- Each number of `ps` is in `ks`, split by the `n` low bits of the rest modulo `65537`. -/
def coverSplit : Nat → List Nat → List Nat → Bool
  | 0, ps, ks => ps.all fun p ↦ ks.any (Nat.beq p)
  | n + 1, ps, ks => coverSplit n (ps.filter fun k ↦ hasBit (Nat.mod k 65537) n) (ks.filter fun k ↦ hasBit (Nat.mod k 65537) n) &&
      coverSplit n (ps.filter fun k ↦ !(hasBit (Nat.mod k 65537) n)) (ks.filter fun k ↦ !(hasBit (Nat.mod k 65537) n))

theorem coverSplit_sound : ∀ {n : Nat} {ps ks : List Nat}, coverSplit n ps ks = true → ∀ p ∈ ps, p ∈ ks
  | 0, _, _, h => fun p hp ↦ by
    obtain ⟨k, hk, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp h p hp)
    exact Nat.eq_of_beq_eq_true e ▸ hk
  | n + 1, ps, ks, h => fun p hp ↦ by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    cases hc : hasBit (Nat.mod p 65537) n with
    | true => exact (List.mem_filter.mp (coverSplit_sound h1 p (List.mem_filter.mpr ⟨hp, hc⟩))).1
    | false => exact (List.mem_filter.mp (coverSplit_sound h2 p (List.mem_filter.mpr ⟨hp, by rw [hc]; rfl⟩))).1

end

end ProverAsm.Witness.ImageWindows

#guard_axioms ProverAsm.Witness.ImageWindows.words_one
#guard_axioms ProverAsm.Witness.ImageWindows.consistent_of_split
#guard_axioms ProverAsm.Witness.ImageWindows.coverSplit_sound
