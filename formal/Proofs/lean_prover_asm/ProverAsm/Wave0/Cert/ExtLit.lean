import ProverAsm.Wave0.Cert.Tabs

/-!
# The external names (depends on `proverExtern`)

`ext0`: the tree of the names that `allowExt` lets through, each with the address that `.symtab` defines. The certificates
`ext_k` cover 100 names each: the name is in the tree at its index, and the tree has the table's address.
-/

namespace Wave0.Cert

noncomputable section

open Lean Meta Elab Command NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Statement.X64 Wave0.Host

def encX : Option Nat → Nat
  | none => 0
  | some a => a + 1

theorem dec_enc (x : Option Nat) : decX (encX x) = x := by cases x <;> rfl

run_cmd liftTermElabM do
  let xs := proverExtern.mapIdx fun i l => (labelKey l, i, encX (definedK sy0 (labelKey l)))
  declare `ext0 (mkConst ``KTree) (← treeE xs)
  logInfo m!"{xs.length} external names, {(xs.filter (·.2.2 != 0)).length} defined in .symtab"

/-- The names from the index `i` on. -/
def extOk (E : KTree) (ks : List SymK) : Nat → List Label → Bool
  | _, [] => true
  | i, l :: ls =>
    (match E.get (labelKey l) with
      | some (j, x) => Nat.beq j i && Nat.beq x (encX (definedK ks (labelKey l)))
      | none => false) && extOk E ks (i + 1) ls

theorem extOk_append {E : KTree} {ks : List SymK} : ∀ {a b : List Label} {i : Nat}, extOk E ks i a = true →
    extOk E ks (i + a.length) b = true → extOk E ks i (a ++ b) = true
  | [], _, _, _, h => h
  | l :: a, b, i, h1, h2 => by
    simp only [extOk, Bool.and_eq_true] at h1
    simp only [List.cons_append, extOk, Bool.and_eq_true]
    exact ⟨h1.1, extOk_append h1.2 (by rw [List.length_cons] at h2; rwa [Nat.add_right_comm])⟩

def extTb (ks : List SymK) (ls : List Label) : List (Label × Nat) := ls.map fun l => (l, encX (definedK ks (labelKey l)))

theorem extOk_table {E : KTree} {ks : List SymK} : ∀ {ls : List Label} {i : Nat}, extOk E ks i ls = true →
    tableOk E i (extTb ks ls) = true
  | [], _, _ => rfl
  | l :: ls, i, h => by
    simp only [extOk, Bool.and_eq_true] at h
    simp only [extTb, List.map_cons, tableOk, Bool.and_eq_true]
    exact ⟨h.1, extOk_table h.2⟩

/-- What the certificates give: the tree is `allowExt`, and it has `.symtab`'s addresses. -/
theorem ext_facts {E : KTree} {ks : List SymK} {ls : List Label} (h : extOk E ks 0 ls = true)
    (hc : countOk E (extTb ks ls) = true) : aeT E = ls.contains ∧ ExtOk E fun l => definedK ks (labelKey l) := by
  have ht := extOk_table h
  constructor
  · funext l
    have e := congrArg Option.isSome (lookup_eq ht hc l)
    rw [Option.isSome_map, Option.isSome_map] at e
    refine e.symm.trans ?_
    rw [Bool.eq_iff_iff, List.find?_isSome, List.contains_iff_mem]
    constructor
    · rintro ⟨p, hp, hl⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      rwa [← eq_of_beq hl]
    · intro hl
      exact ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, by simp⟩
  · intro l i x hg
    have e := lookup_eq ht hc l
    rw [hg] at e
    obtain ⟨p, hp, hx⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hp)
    have hl := List.find?_some hp
    have hl : m = l := eq_of_beq hl
    subst hl
    change definedK ks (labelKey m) = decX x
    rw [show x = encX (definedK ks (labelKey m)) from hx.symm, dec_enc]

elab "#ext_chunks " a:num b:num : command => do
  for k in (List.range b.getNat).drop a.getNat do
    let t ← `(extOk ext0 sy0 $(quote (100 * k)) (List.take 100 (List.drop $(quote (100 * k)) proverExtern)))
    liftTermElabM do kernelTrue (`Wave0.Cert ++ Name.mkSimple s!"ext_{k}") (← elabBool t)

theorem ext_step {a b : Nat} (h : extOk ext0 sy0 0 (proverExtern.take a) = true)
    (hc : extOk ext0 sy0 a ((proverExtern.drop a).take 100) = true) (hl : Nat.ble a proverExtern.length = true)
    (hb : a + 100 = b) : extOk ext0 sy0 0 (proverExtern.take b) = true := by
  subst hb
  rw [List.take_add]
  refine extOk_append h ?_
  rw [List.length_take, Nat.min_eq_left (Nat.ble_eq.mp hl), Nat.zero_add]
  exact hc

end

end Wave0.Cert
