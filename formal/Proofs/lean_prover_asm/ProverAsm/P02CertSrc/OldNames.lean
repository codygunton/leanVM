module

public import Bridge.Elf.Binary.Elf64
import ProverAsm.Heavy

/-!
# The two forms of a symbol's name

The parser keeps a symbol's name as bytes (`nameBytes`) and as text (`name`, empty if the bytes are no UTF-8). The old checker compares the bytes, the certificate the text. `parse_named`: for a file that the
parser returns, the text is that of the bytes. `named_beq`: so the two comparisons with a name that is not empty agree.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64

@[expose] public section

/-- The text of the symbol's name is that of its bytes. -/
def Named (s : NativeRustc.Binary.Elf64.Sym) : Prop :=
  s.name = match String.fromUTF8? (ByteArray.mk s.nameBytes.toArray) with
    | some t => t
    | none => ""

end

public section

/-- What an accepted result has. -/
private def Post {α : Type} (x : Except String α) (P : α → Prop) : Prop := ∀ a, x = .ok a → P a

private theorem post_bind {α β : Type} {x : Except String α} {f : α → Except String β} {P : β → Prop} (h : ∀ a, Post (f a) P) : Post (x >>= f) P := fun b hb ↦ by
  cases x with
  | error e => cases hb
  | ok a => exact h a b hb

private theorem post_bind' {α β : Type} {x : Except String α} {f : α → Except String β} {Q : α → Prop} {P : β → Prop} (hx : Post x Q) (h : ∀ a, Q a → Post (f a) P) :
    Post (x >>= f) P := fun b hb ↦ by
  cases x with
  | error e => cases hb
  | ok a => exact h a (hx a rfl) b hb

private theorem post_ok {α : Type} {a : α} {P : α → Prop} (h : P a) : Post (.ok a) P := fun b hb ↦ by cases hb; exact h
private theorem post_pure {α : Type} {a : α} {P : α → Prop} (h : P a) : Post (pure a) P := post_ok h
private theorem post_err {α : Type} {e : String} {P : α → Prop} : Post (.error e) P := fun b hb ↦ by cases hb
private theorem post_throw {α : Type} {e : String} {P : α → Prop} : Post (throw e) P := post_err

private theorem post_ite {α : Type} {c : Prop} [Decidable c] {x y : Except String α} {P : α → Prop} (h1 : Post x P) (h2 : Post y P) : Post (if c then x else y) P := by
  split <;> assumption

private theorem post_throw_bind {α β : Type} {e : String} {f : α → Except String β} {P : β → Prop} : Post (throw e >>= f) P := fun b hb ↦ by cases hb

private theorem syms_named (bs : ByteArray) (o so sz : Nat) : ∀ (n i : Nat) (acc : List NativeRustc.Binary.Elf64.Sym), (∀ s ∈ acc, Named s) →
    Post (parseSymsAux bs o so sz n i acc) fun l ↦ ∀ s ∈ l, Named s
  | 0, _, acc, h => post_pure fun s hs ↦ h s (List.mem_reverse.mp hs)
  | n + 1, i, acc, h => by
    unfold parseSymsAux
    dsimp only
    repeat' first
      | exact post_throw
      | refine syms_named bs o so sz n _ _ fun s hs ↦ ?_
      | split
    rcases List.mem_cons.mp hs with rfl | hs
    · rfl
    · exact h s hs

private theorem collect_named (bs : ByteArray) (sh : List Shdr) : Post (collectSymtab bs sh) fun l ↦ ∀ s ∈ l, Named s := by
  unfold collectSymtab
  suffices H : ∀ (l : List Shdr) (acc : List NativeRustc.Binary.Elf64.Sym), (∀ s ∈ acc, Named s) → Post (l.foldlM (fun acc s => do
      if s.shType != SHT_SYMTAB then pure acc
      else
        if s.shOffset + s.shSize > bs.size then
          throw "symbol section extends past EOF"
        match sh[s.shLink]? with
        | none => throw "symbol section sh_link out of range"
        | some strSec =>
          if strSec.shOffset + strSec.shSize > bs.size then
            throw "string table extends past EOF"
          let syms ← parseSymsAux bs s.shOffset strSec.shOffset strSec.shSize (s.shSize / 24) 0 []
          pure (acc ++ syms)) acc) fun l ↦ ∀ s ∈ l, Named s from H sh [] (by simp)
  intro l
  induction l with
  | nil => exact fun acc h ↦ post_pure h
  | cons x l ih =>
    intro acc h
    rw [List.foldlM_cons]
    refine post_bind' (Q := fun l ↦ ∀ s ∈ l, Named s) ?_ ih
    dsimp only
    repeat' first
      | exact post_pure h
      | exact post_throw
      | refine post_bind' (syms_named bs _ _ _ _ _ _ (by simp)) fun l hl ↦ post_pure fun s hs ↦ (List.mem_append.mp hs).elim (h s) (hl s)
      | refine post_ite ?_ ?_
      | refine post_bind fun _ ↦ ?_
      | split

private theorem dynamic_named (bs : ByteArray) (eh : Ehdr) (ph : List Phdr) (sh : List Shdr) :
    Post (parseDynamic bs eh ph sh) fun l ↦ ∀ s ∈ l.1, Named s := by
  unfold parseDynamic
  repeat' first
    | exact post_throw
    | exact post_throw_bind
    | exact post_pure (by simp)
    | exact post_bind' (syms_named bs _ _ _ _ _ _ (by simp)) fun l hl ↦ post_pure hl
    | exact post_bind' (post_pure (P := fun l : List NativeRustc.Binary.Elf64.Sym ↦ ∀ s ∈ l, Named s) (by simp)) fun l hl ↦ post_pure hl
    | exact syms_named bs _ _ _ _ _ _ (by simp)
    | refine post_bind' (Q := fun l : List NativeRustc.Binary.Elf64.Sym ↦ ∀ s ∈ l, Named s) ?_ fun l hl ↦ post_pure hl
    | refine post_ite ?_ ?_
    | refine post_bind fun _ ↦ ?_
    | split
    | (dsimp only; split)

/-- **Each name of a parsed file is the text of its bytes.** -/
theorem parse_named {bs : ByteArray} {f : File} (h : NativeRustc.Binary.Elf64.parse bs = .ok f) :
    (∀ s ∈ f.symtab, Named s) ∧ ∀ s ∈ f.dynsym, Named s := by
  revert f
  show Post (NativeRustc.Binary.Elf64.parse bs) fun f ↦ (∀ s ∈ f.symtab, Named s) ∧ ∀ s ∈ f.dynsym, Named s
  unfold NativeRustc.Binary.Elf64.parse
  repeat' first
    | exact post_throw
    | refine post_bind' (collect_named bs _) fun st hst ↦ post_bind' (dynamic_named bs _ _ _) fun d hd ↦ post_bind fun _ ↦ post_pure ⟨hst, hd⟩
    | refine post_ite ?_ ?_
    | refine post_bind fun _ ↦ ?_
    | split
    | (dsimp only; split)

/-- **The comparison of the bytes is that of the text**, for a name that is not empty. -/
theorem named_beq {s : NativeRustc.Binary.Elf64.Sym} (h : Named s) {l : String} (hl : l ≠ "") : (s.nameBytes == l.toUTF8.data.toList) = (s.name == l) := by
  unfold Named String.fromUTF8? at h
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro e
    have e' : ByteArray.mk s.nameBytes.toArray = l.toByteArray := by rw [e]; rfl
    rw [h, dite_eq_left (by rw [e']; exact l.isValidUTF8)]
    exact String.toByteArray_inj.mp e'
  · intro e
    rw [e] at h
    split at h
    · next t ht =>
      split at ht
      · next hv =>
        obtain rfl := Option.some.inj ht
        rw [h]
        rfl
      · cases ht
    · exact absurd h hl

end

#guard_axioms parse_named
#guard_axioms named_beq

end ProverAsm.P02CertSrc
