module

public import ProverAsm.P02CertSrc.LoadedNames
public import ProverAsm.P02CertSrc.GapAddr
public import ProverAsm.Runtime.X64.LoadedStops
public import ProverAsm.Runtime.X64.MaskedCall
import ProverAsm.Heavy

/-!
# A label directive of the host's program is at the address the layout gives it

`label_at_index`: in the host of a checked layout (`mkX64HostExt`), if the program has `.label l` at the index `k`, then `l` is a label of one of the layout's sections, at its place `j`, and `Kraken.label! l` and the address of `k` are
the section's address plus the bytes before `j`. The program's labels are distinct (`structuralOkExt`), so the first occurrence of `l` is the one at `k`.

`labelsAlone_of_stopsApart`: a list `ls` of stop entries that the layout has is `LabelsAlone` in the host, if `stopsApart` holds and each section's own numbers agree (`ownOk`: its bytes sum to `byteLen`, which ends below `2 ^ 64`).
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64

@[expose] public section

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- A label directive of a flattened program is in one of the sections. -/
theorem label_in_flat {z : ConstExpr} {l : Label} : ∀ {secs : List (FlatSec Instr ConstExpr)},
    (Kraken.Directive.label l : Kraken.Directive Instr ConstExpr) ∈ flattenProg z secs → ∃ s ∈ secs, (Kraken.Directive.label l : Kraken.Directive Instr ConstExpr) ∈ s.prog
  | [], h => by simp [flattenProg] at h
  | [s], h => ⟨s, List.mem_singleton_self _, h⟩
  | s₁ :: s₂ :: rest, h => by
    simp only [flattenProg, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact ⟨s₁, List.mem_cons_self, h⟩
    · cases h
    · obtain ⟨s, hs, h⟩ := label_in_flat h
      exact ⟨s, List.mem_cons_of_mem _ hs, h⟩

/-- **A label directive at an index of the host's program**: its section and place, and its address. -/
theorem label_at_index (hX : lay.structuralOkExt spec X = true) {k : Nat} {l : Label}
    {Lb Rf tp} (h : (mkX64HostExt spec lay X hX Lb Rf tp).prog[k]? = some (.label l)) :
    ∃ s ∈ lay.rawSectionsExt spec X, ∃ j, s.prog[j]? = some (.label l) ∧
      @Host.addrOf (mkX64HostExt spec lay X hX Lb Rf tp) k = Int64.ofNat (s.vaddr + secOffset s j) ∧
      @Kraken.Labels.label! (@instLabelsOfHost (mkX64HostExt spec lay X hX Lb Rf tp)) l = @Host.addrOf (mkX64HostExt spec lay X hX Lb Rf tp) k := by
  let host : _root_.Host := mkX64HostExt spec lay X hX Lb Rf tp
  have hnodup : (progLabels host.prog).Nodup := by
    simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true] at hX
    exact nodup_of_labelKeys (allDistinct_sound hX.2)
  obtain ⟨hk, hg⟩ := List.getElem?_eq_some_iff.mp h
  have hmem : (Kraken.Directive.label l : Kraken.Directive Instr ConstExpr) ∈ host.prog := List.mem_of_getElem? h
  obtain ⟨s, hs, hl⟩ := label_in_flat (z := .int64 0) hmem
  have hsr : s ∈ lay.rawSectionsExt spec X := (mem_sortByVaddr _ s).mp hs
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hl
  obtain ⟨k0, hP, ha⟩ := X64ElfLayout.structuralOkExt_addrOf hX hsr
  obtain ⟨hjl, hjg⟩ := List.getElem?_eq_some_iff.mp hj
  have hfirst := hP.2 j hjl
  simp only [hjg, labelFirst] at hfirst
  have hk' := findIdx?_label_of_nodup host.prog hnodup hk hg
  have hkk : k = k0 + j := Option.some.inj (hk'.symm.trans hfirst)
  refine ⟨s, hsr, j, hj, ?_, ?_⟩
  · rw [hkk]
    exact ha j (Nat.le_of_lt hjl)
  · rw [hkk]
    exact hP.label hj

/-- Each label of a program is in `codeLabels`, with its address. -/
theorem mem_codeLabels : ∀ (ds : Program) (ns : List Nat) (a j : Nat) (l : Label), ds[j]? = some (.label l) → ns.length = ds.length →
    (labelKey l, a + ((ds.zipWith directiveBytes ns).take j).sum) ∈ codeLabels ds ns a
  | [], _, _, _, _, h, _ => by simp at h
  | d :: ds, [], _, _, _, _, hn => by simp at hn
  | d :: ds, n :: ns, a, 0, l, h, _ => by
    have hd : d = .label l := Option.some.inj h
    subst hd
    simp [codeLabels]
  | d :: ds, n :: ns, a, j + 1, l, h, hn => by
    have ih := mem_codeLabels ds ns (a + directiveBytes d n) j l (by simpa using h) (by simpa using hn)
    cases d with
    | label l0 =>
      have ih' := mem_codeLabels ds ns a j l (by simpa using h) (by simpa using hn)
      simp only [codeLabels, List.zipWith_cons_cons, List.take_succ_cons, List.sum_cons, directiveBytes, Nat.zero_add]
      exact List.mem_cons_of_mem _ ih'
    | _ =>
      simp only [codeLabels, List.zipWith_cons_cons, List.take_succ_cons, List.sum_cons, ← Nat.add_assoc] at ih ⊢
      exact ih

/-- **The labels `ls` that the layout has are closed in the host**: each has an address, and each label of the layout at that address is one of `ls`. -/
theorem labelsAlone_of_closed {ls : List Label} {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) (hown : ∀ s ∈ lay.rawSectionsExt spec X, ownOk s = true)
    (hls : ∀ l ∈ ls, (layoutAddr spec lay X l).isSome)
    (hc : ∀ l ∈ ls, ∀ a, layoutAddr spec lay X l = some a → ∀ e ∈ labelTab (dataSecs spec lay X) ++ codeTab (lay.rawSectionsExt spec X),
      e.2 = a → ∃ l' ∈ ls, labelKey l' = e.1) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    LabelsAlone ls := by
  let host : _root_.Host := mkX64HostExt spec lay X hX Lb Rf tp
  refine ⟨fun l hl k l' hk he ↦ ?_, fun l hl ↦ ?_⟩
  · have hsome := hls l hl
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨s, hs, j, hj, hak, -⟩ := label_at_index hX hk
    have hja := List.getElem?_eq_some_iff.mp hj
    have hown' := hown s hs
    have hlen : s.dirSizes.length = s.prog.length := by
      simp only [ownOk, Bool.and_eq_true, Nat.beq_eq] at hown'
      exact hown'.1.1.symm
    have hent := mem_codeLabels s.prog s.dirSizes s.vaddr j l' hj hlen
    have hmem : (labelKey l', s.vaddr + secOffset s j) ∈ labelTab (dataSecs spec lay X) ++ codeTab (lay.rawSectionsExt spec X) :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, hent⟩)
    obtain ⟨-, s', hs', -, hb⟩ := codeTab_entry hown (List.mem_flatMap.mpr ⟨s, hs, hent⟩ : (labelKey l', s.vaddr + secOffset s j) ∈ codeTab _)
    have hlt : s.vaddr + secOffset s j < 2 ^ 64 := by
      have := hown s' hs'
      simp only [ownOk, Bool.and_eq_true, Nat.blt_eq] at this
      exact Nat.lt_of_le_of_lt hb this.2
    have hv := layoutAddr_host (Lb := Lb) (Rf := Rf) (tp := tp) hX l a ha
    have e1 : (@Host.addrOf host k).toBitVec.toNat = s.vaddr + secOffset s j := by
      rw [hak]
      show (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have e2 : (@Host.addrOf host k).toBitVec.toNat = a := by rw [he]; exact hv
    have hb' : s.vaddr + secOffset s j = a := e1.symm.trans e2
    obtain ⟨l'', hl'', hk''⟩ := hc l hl a ha _ hmem hb'
    obtain rfl := labelKey_inj hk''
    exact hl''
  · have hsome := hls l hl
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨⟨s, hs, j, hj, -⟩, -⟩ := layoutAddr_at ha
    obtain ⟨k0, hP, -⟩ := X64ElfLayout.structuralOkExt_addrOf hX hs
    refine .inl ⟨k0 + j, ?_, (hP.label hj).symm⟩
    have := List.isInfixAt_iff_getElem?.mp hP.1
    obtain ⟨hjl, hjg⟩ := List.getElem?_eq_some_iff.mp hj
    rw [this j hjl, hjg]

/-- **The labels `ls` of `L` that the layout has are alone at their addresses in the host**, if `apartOf L imp` holds. -/
theorem labelsAlone_of_apart {L imp : List Label} {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) (hown : ∀ s ∈ lay.rawSectionsExt spec X, ownOk s = true)
    (h : apartOf L imp spec lay X = true) {ls : List Label} (hls : ∀ l ∈ ls, l ∈ L ∧ (layoutAddr spec lay X l).isSome) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    LabelsAlone ls :=
  labelsAlone_of_closed hX hown (fun l hl ↦ (hls l hl).2) fun l hl a ha e he hea ↦ by
    have hall := List.all_eq_true.mp h l (hls l hl).1
    rw [ha] at hall
    have := List.all_eq_true.mp hall _ he
    rw [hea, Nat.beq_refl, Bool.not_true, Bool.false_or] at this
    exact ⟨l, hl, (Nat.eq_of_beq_eq_true this).symm⟩

/-- **Two lists of labels that are alone are alone together.** -/
theorem _root_.NativeRustcX64.LabelsAlone.append [Host] {ls ms : List Label} (h : LabelsAlone ls) (h' : LabelsAlone ms) : LabelsAlone (ls ++ ms) :=
  ⟨fun l hl k l' hk he ↦ (List.mem_append.mp hl).elim (fun hl ↦ List.mem_append_left _ (h.alone l hl k l' hk he))
      fun hl ↦ List.mem_append_right _ (h'.alone l hl k l' hk he),
    fun l hl ↦ (List.mem_append.mp hl).elim (h.here l) (h'.here l)⟩

/-- **The stop entries `ls` that the layout has are alone at their addresses in the host.** -/
theorem labelsAlone_of_stopsApart {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) (hown : ∀ s ∈ lay.rawSectionsExt spec X, ownOk s = true)
    (h : stopsApart spec lay X = true) {ls : List Label} (hls : ∀ l ∈ ls, l ∈ stopEntries ∧ (layoutAddr spec lay X l).isSome) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    LabelsAlone ls :=
  labelsAlone_of_apart hX hown h hls

/-- **`LabelsAlone poolEnds`**: the three functions of std at which `POOL`'s setup can end are each alone at their address, with an address. -/
theorem labelsAlone_poolEnds {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) (hown : ∀ s ∈ lay.rawSectionsExt spec X, ownOk s = true)
    (h : endsApart spec lay X = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    LabelsAlone poolEnds := by
  refine labelsAlone_of_apart hX hown h fun l hl ↦ ⟨hl, ?_⟩
  have h1 := List.all_eq_true.mp h l hl
  cases ha : layoutAddr spec lay X l with
  | some _ => rfl
  | none =>
    rw [ha] at h1
    exact absurd h1 (by simp)


/-- The labels that begin a section are labels of it. -/
theorem labelsFrom_sub : ∀ (ds : Program) (ns : List Nat) (a : Nat), ∀ e ∈ labelsFrom ds ns a, e ∈ codeLabels ds ns a
  | [], _, _, e, he => by simp [labelsFrom] at he
  | d :: ds, [], _, e, he => by cases d <;> simp [labelsFrom] at he
  | d :: ds, n :: ns, a, e, he => by
    cases d with
    | instr _ => simp [labelsFrom] at he
    | label l =>
      simp only [labelsFrom, codeLabels, List.mem_cons] at he ⊢
      rcases he with he | he
      · exact .inl he
      · exact .inr (labelsFrom_sub ds ns a e he)
    | _ =>
      simp only [labelsFrom, codeLabels] at he ⊢
      exact labelsFrom_sub ds ns _ e he

private theorem keyIn_append_none' {t u : List (Nat × Nat)} {k : Nat} (h : ∀ e ∈ u, e.1 ≠ k) : keyIn (t ++ u) k = keyIn t k := by
  unfold keyIn
  rw [List.find?_append]
  cases ht : t.find? fun e ↦ Nat.beq k e.1 with
  | some _ => rfl
  | none =>
    simp only [Option.none_or]
    rw [List.find?_eq_none.mpr fun e he hb ↦ h e he (Nat.eq_of_beq_eq_true hb).symm]

/-- **Every address of a table is below `2 ^ 64`**, for sections that agree with themselves. -/
theorem codeTab_lt (hown : ∀ s ∈ lay.rawSectionsExt spec X, ownOk s = true) {e : Nat × Nat} (he : e ∈ codeTab (lay.rawSectionsExt spec X)) : e.2 < 2 ^ 64 := by
  obtain ⟨-, s', hs', -, hb⟩ := codeTab_entry hown he
  have := hown s' hs'
  simp only [ownOk, Bool.and_eq_true, Nat.blt_eq] at this
  exact Nat.lt_of_le_of_lt hb this.2

/-- **A label of a section has an address in the layout**, if the sections agree with themselves. -/
theorem layoutAddr_isSome (hown : ∀ s ∈ lay.rawSectionsExt spec X, ownOk s = true) {l : Label} {a : Nat}
    (he : (labelKey l, a) ∈ codeTab (lay.rawSectionsExt spec X)) : (layoutAddr spec lay X l).isSome = true := by
  unfold layoutAddr addrTab
  dsimp only
  cases hk : keyIn (labelTab (dataSecs spec lay X)) (labelKey l) with
  | some b =>
    have hm : (labelKey l, b) ∈ labelTab (dataSecs spec lay X) := by
      obtain ⟨⟨k', v⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hk
      have hk' := Nat.eq_of_beq_eq_true (List.find?_some (p := fun e : Nat × Nat ↦ Nat.beq (labelKey l) e.1) hf)
      rw [show labelKey l = k' from hk']
      exact List.mem_of_find?_eq_some hf
    obtain ⟨s, hs, hv⟩ := List.mem_flatMap.mp hm
    have hs' : s ∈ lay.rawSectionsExt spec X := dataSecs_sub hs
    have hb := codeTab_lt hown (List.mem_flatMap.mpr ⟨s, hs', labelsFrom_sub _ _ _ _ hv⟩ : (labelKey l, b) ∈ codeTab _)
    have hb' : b < 2 ^ 64 := hb
    simp only [hb', ite_true]
    rfl
  | none =>
    have hsome : (keyIn (codeTab (lay.rawSectionsExt spec X)) (labelKey l)).isSome := by
      unfold keyIn
      rw [Option.isSome_map, List.find?_isSome]
      exact ⟨_, he, by simp⟩
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
    have hm : (labelKey l, b) ∈ codeTab (lay.rawSectionsExt spec X) := by
      obtain ⟨⟨k', v⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hb
      have hk' := Nat.eq_of_beq_eq_true (List.find?_some (p := fun e : Nat × Nat ↦ Nat.beq (labelKey l) e.1) hf)
      rw [show labelKey l = k' from hk']
      exact List.mem_of_find?_eq_some hf
    have hlt : b < 2 ^ 64 := codeTab_lt hown hm
    simp only [hb, hlt, ite_true]
    rfl

/-- **An address stays when sections are appended whose labels are others.** -/
theorem layoutAddr_append {Y : List (FlatSec Instr ConstExpr)} {l : Label} {a : Nat}
    (hD : dataSecs spec lay (X ++ Y) = dataSecs spec lay X ++ Y) (hr : lay.rawSectionsExt spec (X ++ Y) = lay.rawSectionsExt spec X ++ Y)
    (h : layoutAddr spec lay X l = some a) (hy1 : ∀ e ∈ labelTab Y, e.1 ≠ labelKey l) (hy2 : ∀ e ∈ codeTab Y, e.1 ≠ labelKey l) :
    layoutAddr spec lay (X ++ Y) l = some a := by
  unfold layoutAddr addrTab at h ⊢
  have hL : ∀ B : List (FlatSec Instr ConstExpr), labelTab (B ++ Y) = labelTab B ++ labelTab Y := fun B ↦ List.flatMap_append
  have hC : ∀ B : List (FlatSec Instr ConstExpr), codeTab (B ++ Y) = codeTab B ++ codeTab Y := fun B ↦ List.flatMap_append
  dsimp only at h ⊢
  rw [hD, hr, hL, hC, keyIn_append_none' hy1, keyIn_append_none' hy2]
  exact h

end

end ProverAsm.P02CertSrc
