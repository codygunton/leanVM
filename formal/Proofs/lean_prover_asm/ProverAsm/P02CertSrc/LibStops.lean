module

public import ProverAsm.P02CertSrc.LibPart
public import ProverAsm.Runtime.X64.StopsFast
public import ProverAsm.P02CertSrc.SitesFast
public import ProverAsm.P02CertSrc.NamesPart
public import ProverAsm.Runtime.X64.LabelTable
import all ProverAsm.Runtime.X64.LoadedLayout
import all ProverAsm.Runtime.X64.LayoutShards
import all ProverAsm.Runtime.X64.KeyName
import all ProverAsm.P02CertSrc.NamesFast
import ProverAsm.Heavy

/-!
# The stop entries stay apart with the library

`stops_lib`: if no other label of the prover's part is at the address of a stop entry (`stopsApart` of the layout without the library), the same holds with the library in its gap, given `LibAddrs`: the library's addresses are in the gap, the prover's are not
(`outK`, a test on the tree of labels), and the library's names are none of the prover's (`newK`). `abort` and `_Unwind_Resume` have no address without the library; with it they are at their entries' addresses, and the field `alone` of `LibAddrs` says that no other label of the library is there.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime.X64 ProverAsm.Runtime

@[expose] public section

/-- An address is off the gap. -/
def outK (_ a : Nat) : Bool := Nat.blt a libLo || Nat.ble libHi a

/-- **The labels of the library are closed in the layout with the library**: each label of the layout at the address of one is a label of the library. -/
def LibClosed (fs : List FnAt) (ts : List TabAt) (X lib : List (FlatSec Instr ConstExpr)) : Prop :=
  ∀ l ∈ secLabels lib, ∀ a, layoutAddr (specOf fs ts) (layOf fs ts) (X ++ lib) l = some a →
    ∀ e ∈ labelTab (dataSecs (specOf fs ts) (layOf fs ts) (X ++ lib)) ++ codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) (X ++ lib)),
      e.2 = a → ∃ l' ∈ secLabels lib, labelKey l' = e.1

/-- **What the library's addresses give**: the layout with the library in its gap is structurally right; in the host of that layout each import is at its entry's address; and no other label is at the address of a stop entry. -/
def LibraryFacts (fs : List FnAt) (ts : List TabAt) (X : List (FlatSec Instr ConstExpr)) (E : List (Kraken.Label × Option Nat))
    (lib : List (FlatSec Instr ConstExpr)) : Prop :=
  ∃ hX : (layOf fs ts).structuralOkExt (specOf fs ts) (X ++ lib) = true,
    (∀ Lb Rf tp, letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp
     ∀ l a, (l, some a) ∈ E → (ProverAsm.Runtime.addrOf l).toNat = a) ∧
    stopsApart (specOf fs ts) (layOf fs ts) (X ++ lib) = true ∧ endsApart (specOf fs ts) (layOf fs ts) (X ++ lib) = true ∧
    apartOf topoStd [] (specOf fs ts) (layOf fs ts) (X ++ lib) = true ∧ LibClosed fs ts X lib

end

public section

private theorem keyIn_append_none {t u : List (Nat × Nat)} {k : Nat} (h : ∀ e ∈ u, e.1 ≠ k) : keyIn (t ++ u) k = keyIn t k := by
  unfold keyIn
  rw [List.find?_append]
  cases ht : t.find? fun e ↦ Nat.beq k e.1 with
  | some _ => rfl
  | none =>
    have : (u.find? fun e ↦ Nat.beq k e.1) = none := List.find?_eq_none.mpr fun e he hb ↦ h e he (Nat.eq_of_beq_eq_true hb).symm
    simp [this]

private theorem keyIn_mem {t : List (Nat × Nat)} {k a : Nat} (h : keyIn t k = some a) : (k, a) ∈ t := by
  obtain ⟨⟨k', v⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  have hk := Nat.eq_of_beq_eq_true (List.find?_some (p := fun e : Nat × Nat ↦ Nat.beq k e.1) hf)
  rw [show k = k' from hk]
  exact List.mem_of_find?_eq_some hf

private theorem keyIn_none {t : List (Nat × Nat)} {k : Nat} (h : ∀ e ∈ t, e.1 ≠ k) : keyIn t k = none := by
  unfold keyIn
  rw [List.find?_eq_none.mpr fun e he hb ↦ h e he (Nat.eq_of_beq_eq_true hb).symm]
  rfl

variable {imps wk : List Kraken.Label} {E : List (Kraken.Label × Option Nat)} {lib : List (FlatSec Instr ConstExpr)}
  {fs : List FnAt} {ts : List TabAt} {X : List (FlatSec Instr ConstExpr)} {S A : KTree} {i j n : Nat}

/-- **The labels `ls` are apart in the layout with the library in its gap**, where those without an address are among `imp`, which are imported stop entries. -/
theorem apart_lib {ls imp : List Label} (hP : Part S A (fs.map fnSec ++ (ts.map tabSec ++ X)) 0 i 0 j n)
    (hnew : imps.all (fun l ↦ newK A (labelKey l)) = true) (hout : A.all outK = true) (hst : ∀ s ∈ importedStops, s ∈ imps)
    (hI : ∀ s ∈ imp, s ∈ importedStops)
    (hS : apartOf ls imp (specOf fs ts) (layOf fs ts) X = true) (h : LibAddrs imps wk E lib) :
    apartOf ls imp (specOf fs ts) (layOf fs ts) (X ++ lib) = true := by
  have hr := raw_gap (fs := fs) (ts := ts) (X := X) (Y := lib)
  have hr0 := raw_eq (fs := fs) (ts := ts) (X := X)
  have hr' : (layOf fs ts).rawSectionsExt (specOf fs ts) (X ++ lib) = (layOf fs ts).rawSectionsExt (specOf fs ts) X ++ lib := by
    rw [hr, hr0]
  have hCt : ∀ B : List (FlatSec Instr ConstExpr), codeTab (B ++ lib) = codeTab B ++ codeTab lib := fun B ↦ List.flatMap_append
  have hLt : ∀ B : List (FlatSec Instr ConstExpr), labelTab (B ++ lib) = labelTab B ++ labelTab lib := fun B ↦ List.flatMap_append
  have hD : dataSecs (specOf fs ts) (layOf fs ts) (X ++ lib) = dataSecs (specOf fs ts) (layOf fs ts) X ++ lib := by
    unfold dataSecs
    rw [hr']
    exact List.drop_append_of_le_length (by rw [hr0]; simp [specOf])
  have sub : labelTab (dataSecs (specOf fs ts) (layOf fs ts) X) ⊆ codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) X) := fun x hx ↦ by
    obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
    exact List.mem_flatMap.mpr ⟨s, dataSecs_sub hs, labelsFrom_sub _ _ _ hx⟩
  have subL : labelTab lib ⊆ codeTab lib := fun x hx ↦ by
    obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
    exact List.mem_flatMap.mpr ⟨s, hs, labelsFrom_sub _ _ _ hx⟩
  -- the library's addresses are in the gap
  have L1 : ∀ e ∈ codeTab lib, libLo ≤ e.2 ∧ e.2 < libHi := fun e he ↦ by
    obtain ⟨-, s, hs, h1, h2⟩ := codeTab_entry h.own he
    have := h.place s hs
    omega
  -- the prover's are not
  have L2 : ∀ e ∈ codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) X), outK e.1 e.2 = true := fun e he ↦ by
    rw [hr0] at he
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp he
    exact KTree.all_mem hout _ (KTree.get_mem (passOk_get hP.labels m hm))
  -- the library's names are none of the prover's
  have L3 : ∀ e ∈ codeTab lib, ∀ e' ∈ codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) X), e.1 ≠ e'.1 := fun e he e' he' heq ↦ by
    have h1 := new_entry hnew h he
    rw [hr0] at he'
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp he'
    have h2 := passOk_get hP.labels m hm
    rw [← heq, h1] at h2
    cases h2
  have out_lt : ∀ e ∈ codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) X), ∀ e' ∈ codeTab lib, e.2 ≠ e'.2 := fun e he e' he' heq ↦ by
    have := L2 e he
    have := L1 e' he'
    unfold outK at *
    simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at *
    omega
  have addr_mem : ∀ {t c : List (Nat × Nat)} {l : Label} {a : Nat}, addrTab t c l = some a → (labelKey l, a) ∈ t ++ c := fun {t c l a} hm ↦ by
    unfold addrTab at hm
    dsimp only at hm
    split at hm
    · next b hb =>
      split at hm
      · obtain rfl := Option.some.inj hm
        exact List.mem_append_left _ (keyIn_mem hb)
      · cases hm
    · split at hm
      · next b hb =>
        split at hm
        · obtain rfl := Option.some.inj hm
          exact List.mem_append_right _ (keyIn_mem hb)
        · cases hm
      · cases hm
  unfold apartOf apartIn at hS ⊢
  refine List.all_eq_true.mpr fun s hs ↦ ?_
  have hs0 := List.all_eq_true.mp hS s hs
  have hAdr : layoutAddr (specOf fs ts) (layOf fs ts) (X ++ lib) s = addrTab (labelTab (dataSecs (specOf fs ts) (layOf fs ts) X) ++ labelTab lib)
      (codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) X) ++ codeTab lib) s := by
    unfold layoutAddr
    rw [hD, hr', hCt, hLt]
  have hes : labelTab (dataSecs (specOf fs ts) (layOf fs ts) (X ++ lib)) ++ codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) (X ++ lib)) =
      (labelTab (dataSecs (specOf fs ts) (layOf fs ts) X) ++ labelTab lib) ++ (codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) X) ++ codeTab lib) := by
    rw [hD, hr', hCt, hLt]
  have mem4 : ∀ {x : Nat × Nat}, x ∈ (labelTab (dataSecs (specOf fs ts) (layOf fs ts) X) ++ labelTab lib) ++
      (codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) X) ++ codeTab lib) →
      x ∈ labelTab (dataSecs (specOf fs ts) (layOf fs ts) X) ++ codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) X) ∨ x ∈ codeTab lib := fun {x} hx ↦ by
    simp only [List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (subL hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  rw [hAdr, hes]
  by_cases hk : ∀ e ∈ codeTab lib, e.1 ≠ labelKey s
  · have e : addrTab (labelTab (dataSecs (specOf fs ts) (layOf fs ts) X) ++ labelTab lib)
        (codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) X) ++ codeTab lib) s = layoutAddr (specOf fs ts) (layOf fs ts) X s := by
      unfold layoutAddr addrTab
      dsimp only
      rw [keyIn_append_none (fun e he ↦ hk e (subL he)), keyIn_append_none hk]
    rw [e]
    cases ha : layoutAddr (specOf fs ts) (layOf fs ts) X s with
    | none =>
      rw [ha] at hs0
      exact hs0
    | some a =>
      rw [ha] at hs0
      dsimp only at hs0 ⊢
      unfold aloneAt at hs0 ⊢
      refine List.all_eq_true.mpr fun x hx ↦ ?_
      have haOut : (labelKey s, a) ∈ codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) X) :=
        (List.mem_append.mp (layoutAddr_mem ha)).elim (sub ·) id
      rcases mem4 hx with hx | hx
      · exact List.all_eq_true.mp hs0 x hx
      · have := out_lt _ haOut x hx
        have hb : Nat.beq x.2 a = false := by
          cases hb : Nat.beq x.2 a
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb).symm this
        rw [hb]
        rfl
  · obtain ⟨e0, he0, hk0⟩ : ∃ e ∈ codeTab lib, e.1 = labelKey s := by
      by_contra hc
      exact hk fun e he heq ↦ hc ⟨e, he, heq⟩
    have hnoC : ∀ e ∈ codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) X), e.1 ≠ labelKey s := fun e he heq ↦ L3 e0 he0 e he (hk0.trans heq.symm)
    have hnone : layoutAddr (specOf fs ts) (layOf fs ts) X s = none := by
      unfold layoutAddr addrTab
      dsimp only
      rw [keyIn_none (fun e he ↦ hnoC e (sub he)), keyIn_none hnoC]
    rw [hnone] at hs0
    dsimp only at hs0
    cases ha : addrTab (labelTab (dataSecs (specOf fs ts) (layOf fs ts) X) ++ labelTab lib)
        (codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) X) ++ codeTab lib) s with
    | none => exact hs0
    | some a' =>
      dsimp only
      have hm := addr_mem ha
      have hmL : (labelKey s, a') ∈ codeTab lib := by
        rcases mem4 (List.mem_append.mpr (by simpa [List.mem_append] using (List.mem_append.mp hm))) with h1 | h1
        · rcases List.mem_append.mp h1 with h1 | h1
          · exact absurd rfl (hnoC _ (sub h1))
          · exact absurd rfl (hnoC _ h1)
        · exact h1
      have hsI : s ∈ importedStops := hI s <| by
        simpa using hs0
      obtain ⟨⟨s', w⟩, hE, rfl⟩ := List.mem_map.mp (h.once.mem_iff.mpr (hst s hsI))
      cases w with
      | none =>
        obtain ⟨-, hns⟩ := h.weak _ hE
        obtain ⟨⟨l, hl, e1⟩, -⟩ := codeTab_entry h.own he0
        have el : l = _ := labelKey_eq' (e1.symm.trans hk0)
        have hl' : _ ∈ secLabels lib := el ▸ hl
        exact absurd hl' hns
      | some a =>
        have hc := h.here _ _ hE
        have : a = a' := by
          have := List.inj_on_of_nodup_map h.nodup_keys hc hmL rfl
          exact (Prod.mk.inj this).2
        subst this
        dsimp only
        unfold aloneAt
        refine List.all_eq_true.mpr fun x hx ↦ ?_
        rcases mem4 hx with hx | hx
        · have hb : Nat.beq x.2 a = false := by
            cases hb : Nat.beq x.2 a
            · rfl
            · rcases List.mem_append.mp hx with hx | hx
              · exact absurd (Nat.eq_of_beq_eq_true hb) (out_lt _ (sub hx) _ hmL)
              · exact absurd (Nat.eq_of_beq_eq_true hb) (out_lt _ hx _ hmL)
          rw [hb]
          rfl
        · cases hb : Nat.beq x.2 a
          · rfl
          · have := h.alone _ hsI _ hE x hx (Nat.eq_of_beq_eq_true hb)
            rw [this]
            simp

private theorem namesOk_lib_eq {f : NativeRustc.Binary.Elf64.File} {adr : Label → Option Nat} {secs : List (FlatSec Instr ConstExpr)} :
    namesOk f adr secs lib = (namesOk f adr secs [] && ((secLabels lib).all (fun l ↦ !isTls l) &&
      (secLabels lib).all fun l ↦ (adr l).isNone && !l.contains '@' && !definedIn f l)) := by
  unfold namesOk tlsOk
  simp only [secLabels, List.flatMap_nil, List.all_nil, Bool.true_and, Bool.and_true]
  ac_rfl

/-- **`namesOk` with the library**, from `namesOk` without it: each label of the library is an import, and each import is a label that the prover's part does not have, with no `@`, that `.symtab` does not define. -/
theorem names_with_lib {f : NativeRustc.Binary.Elf64.File} {C : ProverAsm.Runtime.X64.Ctx} {N : ProverAsm.Runtime.X64.Names} (h : NameTab f C N)
    (hP : Part S A (fs.map fnSec ++ (ts.map tabSec ++ X)) 0 i 0 j n) (hl : lastOk S A i j n = true)
    (hi : imps.all (fun l ↦ libK A A.count N (labelKey l)) = true) (hk : ∀ l ∈ secLabels lib, l ∈ imps)
    (hn0 : namesOk f (layoutAddr (specOf fs ts) (layOf fs ts) X) ((layOf fs ts).rawSectionsExt (specOf fs ts) X) [] = true) :
    namesOk f (layoutAddr (specOf fs ts) (layOf fs ts) X) ((layOf fs ts).rawSectionsExt (specOf fs ts) X) lib = true := by
  have ha := layoutAddr_of_parts hP hl
  have hL : ∀ l ∈ secLabels lib, layoutAddr (specOf fs ts) (layOf fs ts) X l = none ∧ l.contains '@' = false ∧ definedIn f l = false := fun l hm ↦ by
    have hk' := List.all_eq_true.mp hi l (hk l hm)
    have hok : okS (labelKey l) = true := by
      simp only [libK, Bool.and_eq_true] at hk'
      exact hk'.1.1.1
    have e : strK (labelKey l) = l := (eq_strK hok rfl).symm
    obtain ⟨h1, h2, h3⟩ := libK_ok h hk'
    rw [e] at h1 h2 h3
    rw [ha]
    exact ⟨h1, h2, h3⟩
  have tls_at : ∀ l : Label, isTls l = true → l.contains '@' = true := fun l ht ↦ by
    obtain ⟨r, rfl⟩ := endsWith_iff.mp ht
    rw [String.contains_char_eq, decide_eq_true_iff, String.toList_append]
    exact List.mem_append_right _ (by decide)
  rw [namesOk_lib_eq, hn0, Bool.true_and]
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun l hm ↦ ?_, List.all_eq_true.mpr fun l hm ↦ ?_⟩
  · rw [Bool.not_eq_true']
    refine Bool.eq_false_iff.mpr fun ht ↦ ?_
    exact absurd (hL l hm).2.1 (by rw [tls_at l ht]; decide)
  · obtain ⟨h1, h2, h3⟩ := hL l hm
    rw [h1, h2, h3]
    rfl

/-- **The labels of the library are closed in the layout with the library in its gap**: the library's addresses are in the gap, the prover's are not, and the library's names are none of the prover's. -/
theorem lib_closed (hP : Part S A (fs.map fnSec ++ (ts.map tabSec ++ X)) 0 i 0 j n)
    (hnew : imps.all (fun l ↦ newK A (labelKey l)) = true) (hout : A.all outK = true) (h : LibAddrs imps wk E lib) :
    LibClosed fs ts X lib := by
  have hr := raw_gap (fs := fs) (ts := ts) (X := X) (Y := lib)
  have hr0 := raw_eq (fs := fs) (ts := ts) (X := X)
  have hr' : (layOf fs ts).rawSectionsExt (specOf fs ts) (X ++ lib) = (layOf fs ts).rawSectionsExt (specOf fs ts) X ++ lib := by
    rw [hr, hr0]
  have hCt : ∀ B : List (FlatSec Instr ConstExpr), codeTab (B ++ lib) = codeTab B ++ codeTab lib := fun B ↦ List.flatMap_append
  have hLt : ∀ B : List (FlatSec Instr ConstExpr), labelTab (B ++ lib) = labelTab B ++ labelTab lib := fun B ↦ List.flatMap_append
  have hD : dataSecs (specOf fs ts) (layOf fs ts) (X ++ lib) = dataSecs (specOf fs ts) (layOf fs ts) X ++ lib := by
    unfold dataSecs
    rw [hr']
    exact List.drop_append_of_le_length (by rw [hr0]; simp [specOf])
  have sub : labelTab (dataSecs (specOf fs ts) (layOf fs ts) X) ⊆ codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) X) := fun x hx ↦ by
    obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
    exact List.mem_flatMap.mpr ⟨s, dataSecs_sub hs, labelsFrom_sub _ _ _ hx⟩
  have subL : labelTab lib ⊆ codeTab lib := fun x hx ↦ by
    obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
    exact List.mem_flatMap.mpr ⟨s, hs, labelsFrom_sub _ _ _ hx⟩
  have L1 : ∀ e ∈ codeTab lib, libLo ≤ e.2 ∧ e.2 < libHi := fun e he ↦ by
    obtain ⟨-, s, hs, h1, h2⟩ := codeTab_entry h.own he
    have := h.place s hs
    omega
  have L2 : ∀ e ∈ codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) X), outK e.1 e.2 = true := fun e he ↦ by
    rw [hr0] at he
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp he
    exact KTree.all_mem hout _ (KTree.get_mem (passOk_get hP.labels m hm))
  have L3 : ∀ e ∈ codeTab lib, ∀ e' ∈ codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) X), e.1 ≠ e'.1 := fun e he e' he' heq ↦ by
    have h1 := new_entry hnew h he
    rw [hr0] at he'
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp he'
    have h2 := passOk_get hP.labels m hm
    rw [← heq, h1] at h2
    cases h2
  intro l hl a ha e he hea
  -- `l` has an entry in the library
  obtain ⟨⟨s', w⟩, hE, rfl⟩ := List.mem_map.mp (h.once.mem_iff.mpr (h.known l hl))
  cases w with
  | none => exact absurd hl (h.weak _ hE).2
  | some a0 =>
    have e0 := h.here _ _ hE
    -- its address `a` is in the gap
    have hgap : libLo ≤ a ∧ a < libHi := by
      have hm := layoutAddr_mem ha
      rw [hD, hr', hCt, hLt] at hm
      rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact absurd rfl (L3 _ e0 (labelKey s', a) (sub hm))
        · exact L1 _ (subL hm)
      · rcases List.mem_append.mp hm with hm | hm
        · exact absurd rfl (L3 _ e0 (labelKey s', a) hm)
        · exact L1 _ hm
    rw [hD, hr', hCt, hLt] at he
    have he' : e ∈ codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) X) ∨ e ∈ codeTab lib := by
      simp only [List.mem_append] at he
      rcases he with (he | he) | he | he
      · exact Or.inl (sub he)
      · exact Or.inr (subL he)
      · exact Or.inl he
      · exact Or.inr he
    rcases he' with he' | he'
    · have := L2 e he'
      unfold outK at this
      simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at this
      omega
    · obtain ⟨⟨l', hl', e1⟩, -⟩ := codeTab_entry h.own he'
      exact ⟨l', hl', e1.symm⟩

/-- **The stop entries are apart in the layout with the library in its gap.** -/
theorem stops_lib (hP : Part S A (fs.map fnSec ++ (ts.map tabSec ++ X)) 0 i 0 j n)
    (hnew : imps.all (fun l ↦ newK A (labelKey l)) = true) (hout : A.all outK = true) (hst : ∀ s ∈ importedStops, s ∈ imps)
    (hS : stopsApart (specOf fs ts) (layOf fs ts) X = true) (h : LibAddrs imps wk E lib) :
    stopsApart (specOf fs ts) (layOf fs ts) (X ++ lib) = true :=
  apart_lib hP hnew hout hst (fun _ hs ↦ hs) hS h

/-- **The functions of `poolEnds` are apart in the layout with the library in its gap**: each has an address in the prover's part and the library has no label at it. -/
theorem ends_lib (hP : Part S A (fs.map fnSec ++ (ts.map tabSec ++ X)) 0 i 0 j n)
    (hnew : imps.all (fun l ↦ newK A (labelKey l)) = true) (hout : A.all outK = true) (hst : ∀ s ∈ importedStops, s ∈ imps)
    (hS : endsApart (specOf fs ts) (layOf fs ts) X = true) (h : LibAddrs imps wk E lib) :
    endsApart (specOf fs ts) (layOf fs ts) (X ++ lib) = true :=
  apart_lib hP hnew hout hst (fun _ hs ↦ absurd hs (List.not_mem_nil)) hS h

/-- **The two functions of std at which `TOPOLOGY`'s setup can end and that the file defines are apart in the layout with the library in its gap.** -/
theorem topo_lib (hP : Part S A (fs.map fnSec ++ (ts.map tabSec ++ X)) 0 i 0 j n)
    (hnew : imps.all (fun l ↦ newK A (labelKey l)) = true) (hout : A.all outK = true) (hst : ∀ s ∈ importedStops, s ∈ imps)
    (hS : apartOf topoStd [] (specOf fs ts) (layOf fs ts) X = true) (h : LibAddrs imps wk E lib) :
    apartOf topoStd [] (specOf fs ts) (layOf fs ts) (X ++ lib) = true :=
  apart_lib hP hnew hout hst (fun _ hs ↦ absurd hs (List.not_mem_nil)) hS h

/-- **A label of the prover's part in the gap is refused**: the test `outK` of the tree of labels. -/
theorem gap_label_refused : outK 0 libLo = false := by decide +kernel

/-- The same for a label at the gap's last address but one. -/
theorem gap_label_refused' : outK 0 (libHi - 1) = false := by decide +kernel

end

#guard_axioms apart_lib
#guard_axioms stops_lib
#guard_axioms ends_lib
#guard_axioms lib_closed
#guard_axioms topo_lib
#guard_axioms gap_label_refused
#guard_axioms gap_label_refused'

end ProverAsm.P02CertSrc
