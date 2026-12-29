import ProverAsm.Wave0.Cert.TabsRo
import ProverAsm.Wave0.Cert.Ext1
import ProverAsm.Wave0.Cert.RelTree

/-!
# The test of a relocated table (depends on the pinned lists)
-/

namespace Wave0.Cert

noncomputable section

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host

/-- The external address of a name, by the tree. -/
def xK (E : KTree) (l : Label) : Option Nat :=
  match E.get (labelKey l) with
  | some (_, x) => decX x
  | none => none

theorem item_xt {elf : File} {t : NatTree} {n B : Nat} {lk xt : Label → Option Nat} {E : KTree} (hE : ExtOk E xt) {va off : Nat}
    {i : RelroItem} (h : itemOk elf t n B lk (xK E) (aeT E) va off i = true) :
    itemOk elf t n B lk xt (aeT E) va off i = true := by
  cases i with
  | bytes bs => exact h
  | rel32 l => exact h
  | sym l =>
    simp only [itemOk] at h ⊢
    split at h
    · cases h
    rename_i v hv
    cases hl : lk l with
    | some a => rw [hl] at h; exact h
    | none =>
      rw [hl] at h
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, h.2.1, ?_⟩
      have h3 := h.2.2
      have ha := h.2.1
      unfold aeT at ha
      obtain ⟨⟨i, x⟩, hx⟩ := Option.isSome_iff_exists.mp ha
      rw [hE l i x hx]
      unfold xK at h3
      rw [hx] at h3
      exact h3

theorem items_mono {p q : Nat → RelroItem → Bool} (h : ∀ o i, p o i = true → q o i = true) : ∀ {is : List RelroItem} {o : Nat},
    itemsOk p o is = true → itemsOk q o is = true
  | [], _, _ => rfl
  | i :: is, o, hp => by
    simp only [itemsOk, Bool.and_eq_true] at hp ⊢
    exact ⟨h o i hp.1, items_mono h hp.2⟩

abbrev RTab := (Label × List RelroItem) × Nat

def rtT : List RTab := (proverRelro ++ proverStaticTargets).zip relro0

#kernel_eq rel_eq : pinnedSpec.relroSecs.zip lay0.relroAddrs = rtT

def relP (x : RTab) (l : Nat × Nat × Nat) : Bool :=
  Nat.beq (labelKey x.1.1) l.1 && Nat.beq x.2 l.2.1 && Nat.beq (sizeOf x.1.2) l.2.2 &&
    relroG (freeR rt0 B0) (atR rt0) elf0 imgTree imgSize (lkT labels0) (xK ext0) (aeT ext0) x.2 x.1.2 && alignedK (alignK l.1) x.2 &&
    aliasK ph0 imgSize x.2 l.2.2 && Nat.blt 0 x.2 && Nat.blt (x.2 + l.2.2) (2 ^ 31)

open Lean Elab Command in
elab "#rel_chunks " a:num b:num : command => do
  for k in (List.range b.getNat).drop a.getNat do
    let t ← `(chunk2 relP rtT relLit $(quote (10 * k)) 10)
    liftTermElabM do kernelTrue (`Wave0.Cert ++ Name.mkSimple s!"rt_{k}") (← elabBool t)

end

end Wave0.Cert
