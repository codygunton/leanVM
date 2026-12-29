import ProverAsm.Wave0.Cert.Checks
import ProverAsm.Wave0.Cert.Tabs

/-!
# The search's lookup of a function in `.symtab`, on keys

`syms_of`: each function is found at its address, from one pass over the functions (`tableOk`: the tree `F` has each name
with its address) and one over the symbols: each defined symbol of a function's name has the address of the tree
(`symAll`), no defined symbol has the searched prefix, and each function's name is among them (`hits`).
-/

namespace Wave0.Disc

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open Wave0.Cert

/-- A symbol that the search may return. -/
def defK (k : SymK) : Bool := !Nat.beq k.shndx 0 && Nat.blt 0 k.size

theorem find_key {f : File} {ks : List SymK} (h : f.symtab.map symK = ks) (l : Label) :
    (f.findSym l).map symK = ks.find? fun k => Nat.beq k.key (labelKey l) && defK k := by
  subst h
  unfold File.findSym
  rw [List.find?_map]
  congr 1
  refine congrArg (fun p => f.symtab.find? p) (funext fun s => ?_)
  simp only [Function.comp_apply]
  rw [name_key, shndx_key]
  unfold defK
  rw [Bool.and_assoc]
  congr 2

def preS : String := "__leanvm_proved_"

theorem enc_app : ∀ a b : List UInt8, encBytes (a ++ b) = encBytes a + 257 ^ a.length * encBytes b
  | [], b => by simp [encBytes]
  | x :: a, b => by
    rw [List.cons_append, encBytes, encBytes, enc_app a b, List.length_cons, Nat.pow_succ, Nat.mul_add,
      ← Nat.mul_assoc 257, Nat.mul_comm 257 (257 ^ a.length)]
    omega

theorem prefix_key (l : String) : labelKey (preS ++ l) % 257 ^ 16 = labelKey preS := by
  have h : preS.toByteArray.data.toList.length = 16 := by decide +kernel
  have hlt : labelKey preS < 257 ^ 16 := by decide +kernel
  unfold labelKey at hlt ⊢
  rw [String.toByteArray_append, ByteArray.data_append, Array.toList_append, enc_app, h, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hlt

/-- One symbol: not of the prefix, and at the tree's address if it has a function's name. -/
def symOne (F : KTree) (pk : Nat) (k : SymK) : Bool :=
  !defK k || (!Nat.beq (k.key % 257 ^ 16) pk && match F.get k.key with
    | some (_, v) => Nat.beq v k.value
    | none => true)

/-- The names of functions among the symbols, in the table's order. -/
def hits (F : KTree) (ks : List SymK) : List Nat := (ks.filter fun k => defK k && (F.get k.key).isSome).map (·.key)

theorem syms_of {f : File} {ks : List SymK} (h : f.symtab.map symK = ks) {F : KTree} {fns : List (Label × Nat)}
    (hF : tableOk F 0 fns = true) (hs : ks.all (symOne F (labelKey preS)) = true) {H : List Nat} (hH : hits F ks = H)
    (hc : ∀ p ∈ fns, labelKey p.1 ∈ H) : ∀ p ∈ fns,
      ∃ s, (f.findSym ("__leanvm_proved_" ++ p.1) <|> f.findSym p.1) = some s ∧ s.value = p.2 := by
  intro p hp
  rw [List.all_eq_true] at hs
  have h1 : f.findSym ("__leanvm_proved_" ++ p.1) = none := by
    have e := find_key h ("__leanvm_proved_" ++ p.1)
    refine Option.map_eq_none_iff.mp (e.trans ?_)
    rw [List.find?_eq_none]
    intro k hk hh
    simp only [Bool.and_eq_true] at hh
    have h2 := hs k hk
    simp only [symOne, hh.2, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h2
    have h3 : k.key % 257 ^ 16 = labelKey preS := by rw [Nat.eq_of_beq_eq_true hh.1]; exact prefix_key p.1
    rw [h3, Nat.beq_refl] at h2
    cases h2.1
  rw [h1]
  change ∃ s, f.findSym p.1 = some s ∧ s.value = p.2
  have e := find_key h p.1
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
  have hg := tableOk_get hF j hj
  cases e' : f.findSym fns[j].1 with
  | none =>
    exfalso
    rw [e'] at e
    have hm := hc _ hp
    rw [← hH] at hm
    obtain ⟨k, hk, hkey⟩ := List.mem_map.mp hm
    obtain ⟨hk1, hk2⟩ := List.mem_filter.mp hk
    refine List.find?_eq_none.mp e.symm k hk1 ?_
    rw [Bool.and_eq_true] at hk2 ⊢
    exact ⟨by rw [hkey]; exact Nat.beq_refl _, hk2.1⟩
  | some s =>
    rw [e'] at e
    have hk := List.mem_of_find?_eq_some e.symm
    have hq := List.find?_some e.symm
    simp only [Bool.and_eq_true] at hq
    have h2 := hs _ hk
    simp only [symOne, hq.2, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
    have h3 := h2.2
    rw [Nat.eq_of_beq_eq_true hq.1, hg] at h3
    exact ⟨s, rfl, (Nat.eq_of_beq_eq_true h3).symm⟩

theorem names_nodup {F : KTree} {fns : List (Label × Nat)} (hF : tableOk F 0 fns = true) : (fns.map (·.1)).Nodup := by
  have h := keys_nodup hF
  rw [show (fun p : Label × Nat => labelKey p.1) = labelKey ∘ (·.1) from rfl, ← List.map_map] at h
  exact nodup_of_labelKeys h

end Wave0.Disc
