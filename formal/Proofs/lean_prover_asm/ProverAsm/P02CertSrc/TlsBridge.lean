module

public import Bridge.Elf.Binary.Elf64
import ProverAsm.Heavy

/-!
# The program headers that the parser returns are the bytes it read

`parse_phdrs` (bridge a of the TLS clauses): for a file that the parser accepts, `f.bytes = bs`, there is one `Phdr` for each of the `e_phnum` entries, and the entry `i` has the type, the address and the size that
`readU32LE` and `readU64LE` read from the bytes at `e_phoff + i * e_phentsize` (offsets 0, 16, 40). The old checker's `x64PhdrTypeVaMemAlign` reads the same places.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64

public section

/-- What an accepted result has. -/
private def Post' {α : Type} (x : Except String α) (P : α → Prop) : Prop := ∀ a, x = .ok a → P a

private theorem post_bind {α β : Type} {x : Except String α} {f : α → Except String β} {P : β → Prop} (h : ∀ a, Post' (f a) P) : Post' (x >>= f) P := fun b hb ↦ by
  cases x with
  | error e => cases hb
  | ok a => exact h a b hb

private theorem post_bind' {α β : Type} {x : Except String α} {f : α → Except String β} {Q : α → Prop} {P : β → Prop} (hx : Post' x Q) (h : ∀ a, Q a → Post' (f a) P) :
    Post' (x >>= f) P := fun b hb ↦ by
  cases x with
  | error e => cases hb
  | ok a => exact h a (hx a rfl) b hb

private theorem post_pure {α : Type} {a : α} {P : α → Prop} (h : P a) : Post' (pure a) P := fun b hb ↦ by cases hb; exact h
private theorem post_throw {α : Type} {e : String} {P : α → Prop} : Post' (throw e) P := fun b hb ↦ by cases hb
private theorem post_ite {α : Type} {c : Prop} [Decidable c] {x y : Except String α} {P : α → Prop} (h1 : Post' x P) (h2 : Post' y P) : Post' (if c then x else y) P := by
  split <;> assumption

/-- The entries of a list of headers, read from the bytes `bs` at `off + j * ent`. -/
@[expose] def GoodPh (bs : ByteArray) (off ent : Nat) (l : List Phdr) : Prop :=
  ∀ j, j < l.length → ∃ p, l[j]? = some p ∧ readU32LE bs (off + j * ent) = some p.pType ∧
    (readU64LE bs (off + j * ent + 16)).map (·.toNat) = some p.pVaddr ∧ (readU64LE bs (off + j * ent + 40)).map (·.toNat) = some p.pMemsz

private theorem phdrs_aux (bs : ByteArray) (off ent : Nat) : ∀ (n idx : Nat) (acc : List Phdr), idx = acc.length → GoodPh bs off ent acc.reverse →
    Post' (parsePhdrsAux bs off ent n idx acc) fun l ↦ l.length = acc.length + n ∧ GoodPh bs off ent l
  | 0, _, acc, _, h => by
    unfold parsePhdrsAux
    exact post_pure ⟨by simp, h⟩
  | n + 1, idx, acc, hidx, h => by
    unfold parsePhdrsAux
    dsimp only
    cases h1 : readU32LE bs (off + idx * ent) with
    | none => exact post_throw
    | some pType =>
    cases h2 : readU32LE bs (off + idx * ent + 4) with
    | none => exact post_throw
    | some pFlags =>
    cases h3 : readU64LE bs (off + idx * ent + 8) with
    | none => exact post_throw
    | some pOffset =>
    cases h4 : readU64LE bs (off + idx * ent + 16) with
    | none => exact post_throw
    | some pVaddr =>
    cases h5 : readU64LE bs (off + idx * ent + 32) with
    | none => exact post_throw
    | some pFilesz =>
    cases h6 : readU64LE bs (off + idx * ent + 40) with
    | none => exact post_throw
    | some pMemsz =>
    have good : GoodPh bs off ent (({ pType, pFlags, pOffset := pOffset.toNat, pVaddr := pVaddr.toNat, pFilesz := pFilesz.toNat, pMemsz := pMemsz.toNat } : Phdr) :: acc).reverse := by
      intro j hj
      rw [List.reverse_cons] at hj ⊢
      by_cases hlt : j < acc.length
      · obtain ⟨p, hp, r⟩ := h j (by simpa using hlt)
        refine ⟨p, ?_, r⟩
        rw [List.getElem?_append_left (by simpa using hlt)]
        exact hp
      · have hj' : j = acc.length := by simp at hj; omega
        subst hj'
        subst hidx
        refine ⟨{ pType := pType, pFlags := pFlags, pOffset := pOffset.toNat, pVaddr := pVaddr.toNat, pFilesz := pFilesz.toNat, pMemsz := pMemsz.toNat }, ?_, ?_⟩
        · rw [List.getElem?_append_right (by simp)]
          simp
        · simp [h1, h4, h6]
    intro l hl
    have := phdrs_aux bs off ent n (idx + 1) _ (by simp [hidx]) good l hl
    exact ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 n] using this.1, this.2⟩

/-- **Bridge (a): the program headers of a parsed file are the bytes' entries.** -/
theorem parse_phdrs {bs : ByteArray} {f : File} (h : parse bs = .ok f) :
    f.bytes = bs ∧ f.phdrs.length = f.ehdr.ePhnum ∧ GoodPh bs f.ehdr.ePhoff f.ehdr.ePhentsize f.phdrs := by
  revert f
  show Post' (parse bs) fun f ↦ f.bytes = bs ∧ f.phdrs.length = f.ehdr.ePhnum ∧ GoodPh bs f.ehdr.ePhoff f.ehdr.ePhentsize f.phdrs
  unfold parse
  repeat' first
    | exact post_throw
    | refine post_bind' (Q := fun l ↦ l.length = ([] : List Phdr).length + _ ∧ GoodPh bs _ _ l) (phdrs_aux bs _ _ _ 0 [] rfl (fun j hj ↦ by simp at hj)) fun l hl ↦ ?_
    | exact post_pure ⟨rfl, by simpa using hl.1, hl.2⟩
    | refine post_ite ?_ ?_
    | refine post_bind fun _ ↦ ?_
    | split
    | (dsimp only; split)

end

end ProverAsm.P02CertSrc
