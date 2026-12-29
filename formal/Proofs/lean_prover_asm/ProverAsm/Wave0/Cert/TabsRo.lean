import ProverAsm.Wave0.Cert.TabsLit

/-!
# The read-only tables (depends on the pinned lists)

`ro_facts`: each of the 751 tables is at its address with its bytes, its alignment and its key.
-/

namespace Wave0.Cert

noncomputable section

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host

def roD : List Ro := pickM roMarks roRaw
def roT : List Tab := (roD ++ proverRelroLocals).zip rodata0

#kernel_eq ro_raw : proverRodata = roRaw.eraseDups
#kernel_true ro_dd : ddOk roTree roD 0 roRaw
#kernel_eq ro_spec : pinnedSpec.rodataSecs = proverRodata ++ proverRelroLocals

theorem roT_eq : pinnedSpec.rodataSecs.zip lay0.rodataAddrs = roT := by
  rw [ro_spec, ro_raw, eraseDups_eq ro_dd]
  rfl

/-! ## The alignments -/

#kernel_true align_32 : natsEq (align32.map labelKey) alignK32
#kernel_true align_16 : natsEq (align16.map labelKey) alignK16
#kernel_true align_8 : natsEq (align8.map labelKey) alignK8

def alignK (k : Nat) : Nat := bif elemK k alignK32 then 32 else bif elemK k alignK16 then 16 else bif elemK k alignK8 then 8 else 1

theorem align_eq (l : Label) : pinnedSpec.rodataAlign l = alignK (labelKey l) := by
  change (if l ∈ align32 then 32 else if l ∈ align16 then 16 else if l ∈ align8 then 8 else 1) = _
  have key : ∀ {L : List Label} {K : List Nat}, natsEq (L.map labelKey) K = true →
      ∀ (a b : Nat), (if l ∈ L then a else b) = bif elemK (labelKey l) K then a else b := by
    intro L K h a b
    have e := (mem_key (l := l) (natsEq_eq h)).trans elemK_iff.symm
    by_cases hl : l ∈ L
    · rw [ite_eq_left hl, e.mp hl]
      rfl
    · rw [ite_eq_right hl, Bool.eq_false_iff.mpr fun h => hl (e.mpr h)]
      rfl
  unfold alignK
  rw [key align_32, key align_16, key align_8]

/-! ## The tables -/

def roP (x : Tab) (l : Nat × Nat × Nat) : Bool :=
  Nat.beq (labelKey x.1.1) l.1 && Nat.beq x.2 l.2.1 && Nat.beq x.1.2.length l.2.2 &&
    roPart ph0 imgTree imgSize B0 x.2 x.1.2 && alignedK (alignK l.1) x.2 && offForbidden ph0 x.2 l.2.2 &&
    aliasK ph0 imgSize x.2 l.2.2

open Lean Elab Command in
elab "#ro_chunks " a:num b:num : command => do
  for k in (List.range b.getNat).drop a.getNat do
    let t ← `(chunk2 roP roT roLit $(quote (76 * k)) 76)
    liftTermElabM do kernelTrue (`Wave0.Cert ++ Name.mkSimple s!"ro_{k}") (← elabBool t)

#ro_chunks 0 10
#kernel_true ro_len : Nat.ble roT.length 760 && Nat.ble roLit.length 760 && Nat.beq roT.length 751

-- closed for the elaborator
attribute [local irreducible] roT roLit

theorem roAll : all2 roP roT roLit = true := by
  have h := and_split (and_split ro_len).1
  exact all2_done (a := 760) (all2_join (all2_join (all2_join (all2_join (all2_join (all2_join (all2_join (all2_join
    (all2_join (all2_join all2_zero ro_0 rfl) ro_1 rfl) ro_2 rfl) ro_3 rfl) ro_4 rfl) ro_5 rfl) ro_6 rfl) ro_7 rfl)
    ro_8 rfl) ro_9 rfl) (Nat.le_of_ble_eq_true h.1)
    (Nat.le_of_ble_eq_true h.2)

theorem ro_facts {x : Tab} (hx : x ∈ pinnedSpec.rodataSecs.zip lay0.rodataAddrs) :
    roPart elf0.phdrs imgTree imgSize B0 x.2 x.1.2 = true ∧ alignedK (pinnedSpec.rodataAlign x.1.1) x.2 = true ∧
      offForbidden elf0.phdrs x.2 x.1.2.length = true ∧ aliasK elf0.phdrs imgSize x.2 x.1.2.length = true := by
  rw [roT_eq] at hx
  obtain ⟨l, h⟩ := all2_mem roAll x hx
  simp only [roP, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  rw [align_eq, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h3]
  exact ⟨h4, h5, h6, h7⟩

/-- The tables on numbers: key, address, length. -/
theorem ro_lit : (pinnedSpec.rodataSecs.zip lay0.rodataAddrs).map (fun x => (labelKey x.1.1, x.2, x.1.2.length)) = roLit := by
  rw [roT_eq]
  refine all2_eq (fun x l h => ?_) roAll
  simp only [roP, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact Prod.ext (Nat.eq_of_beq_eq_true h1) (Prod.ext (Nat.eq_of_beq_eq_true h2) (Nat.eq_of_beq_eq_true h3))

#print axioms ro_facts

end

end Wave0.Cert
