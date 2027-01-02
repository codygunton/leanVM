module

public import Elf.X64.Linear
import all Elf.X64.Linear

/-!
# The host of a checked layout with further sections

The code of a linked ELF calls functions that the checked sections do not hold: the C library, the loader's
`__tls_get_addr`, the stops of std. `mkX64HostExt` builds the `Host` of the checked sections and further sections `X`,
the code and the data at those addresses. The one premise is `structuralOkExt`, the checks of
`X64ElfLayout.structuralOk` over the two lists together.

- `structuralOkExt_addrOf`: each section, checked or of `X`, is placed, each of its directives at the section's address
  plus the bytes before it.
- `structuralOkExt_layout`: the checked functions, and the labels of the read-only tables and of the GOT slots, as
  `X64ElfLayout.structuralOk_layout` gives them without `X`.
- `structuralOkExt_label`: a section of `X` that begins with a label has the label at its address.
- `structuralOkExt_pairwise`: no two sections share a byte.
- `structuralOkExt_nil`, `mkX64HostExt_nil_prog`: with no further section, the check and the program are those of
  `mkX64Host`.
- `mkX64HostLib`: **the host of a linked program**, with the C library beside it as abstract steps at the library's addresses.

Nothing here reads the bytes of an ELF file, for the checked sections or for `X`.
-/

namespace NativeRustcX64.BinaryBridge

open Kraken NativeRustc.ElfWitness NativeRustcX64

@[expose] public section

/-! ## The host -/

/-- `X64ElfLayout.rawSections` and the further sections `X`. -/
def X64ElfLayout.rawSectionsExt (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) :
    List (FlatSec Instr ConstExpr) :=
  lay.rawSections spec ++ X

/-- The sections of `rawSectionsExt`, sorted by address. -/
def X64ElfLayout.sortedSectionsExt (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) :
    List (FlatSec Instr ConstExpr) :=
  sortByVaddr (lay.rawSectionsExt spec X)

/-- The one program of the checked sections and `X`, with `.word` gap fillers. -/
def X64ElfLayout.flatProgExt (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) :
    _root_.Program :=
  flattenProg (.int64 0) (lay.sortedSectionsExt spec X)

/-- The sizes of the layout of `flatProgExt`, as in `X64ElfLayout.flatLayout`. -/
def X64ElfLayout.flatLayoutExt (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) : Sizes :=
  let secs := lay.sortedSectionsExt spec X
  let tree := NatTree.ofList (flattenDirSizes secs)
  { start := flatStartAddr secs
    instrSize := fun i => max 1 (tree.get i)
    instrSize_pos := fun _ => by omega
    alignSize := fun i => max 1 (tree.get i) }

/-- `X64ElfLayout.structuralOk` over the checked sections and `X` together: the lengths, one size for each directive of
`X`, the bound of the size tree, no two sections that overlap and none that wraps around, and each label once. So `X`
changes no checked byte and gives no checked label again. -/
def X64ElfLayout.structuralOkExt (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) : Bool :=
  let secs := lay.sortedSectionsExt spec X
  decide (lay.codeAddrs.length = spec.codeFns.length) &&
  decide (lay.instrSizes.length = spec.codeFns.length) &&
  decide (lay.rodataAddrs.length = spec.rodataSecs.length) &&
  X.all (fun s => s.dirSizes.length == s.prog.length) &&
  decide ((flattenDirSizes secs).length ≤ 1048576) &&
  flatSecsOk (lay.flatLayoutExt spec X) secs 0 &&
  allDistinct ((progLabels (lay.flatProgExt spec X)).map labelKey)

/-- The `Host` of the checked sections and the further sections `X`, beside the C library `library`, in the thread whose FS base is `tp`. `refuses` is what a refused request for memory proves. What the file says
(the places, the addresses) is so for each library, each `refuses` and each `tp`. -/
@[instance_reducible]
def mkX64HostExt (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr))
    (hX : lay.structuralOkExt spec X = true) (library : HostLib (lay.flatProgExt spec X) ((lay.flatLayoutExt spec X).toLayout _)) (refuses : Prop) (tp : UInt64) : Host where
  prog := lay.flatProgExt spec X
  tp := tp
  layout := (lay.flatLayoutExt spec X).toLayout _
  addr_determines_offset := by
    rw [Sizes.toLayout_apply]
    by_cases hne : lay.sortedSectionsExt spec X = []
    · intro j k _
      simp [X64ElfLayout.flatProgExt, hne, flattenProg, Sizes.apply, Kraken.Executable.sizeBefore]
    · simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true] at hX
      exact flatSecsOk_addr_determines_offset (Const := ConstExpr) (lay.flatLayoutExt spec X)
        (.int64 0) (lay.sortedSectionsExt spec X) hne rfl hX.1.2
  library := library
  refuses := refuses
  secs := flatSecRanges (lay.sortedSectionsExt spec X)
  secs_law := by
    rw [Sizes.toLayout_apply]
    have hX' := hX
    simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true] at hX'
    exact flatSecRanges_law (lay.flatLayoutExt spec X) (.int64 0) (lay.sortedSectionsExt spec X) rfl hX'.1.2

/-- The bytes of the first `j` directives of a section. -/
def secOffset (s : FlatSec Instr ConstExpr) (j : Nat) : Nat :=
  ((s.prog.zipWith directiveBytes s.dirSizes).take j).sum

end

public section

/-- The offset in a function's section is `codeOffset`. -/
theorem secOffset_code (a : Nat) (F : _root_.Program) (szs : List Nat) (j : Nat) :
    secOffset (x64CodeFlatSec a F szs) j = codeOffset F szs j := rfl

/-! ## The case with no further section -/

/-- **With no further section, `structuralOkExt` is `structuralOk`.** -/
theorem X64ElfLayout.structuralOkExt_nil (spec : X64ElfSpec) (lay : X64ElfLayout) :
    lay.structuralOkExt spec [] = lay.structuralOk spec := by
  simp [X64ElfLayout.structuralOkExt, X64ElfLayout.structuralOk, X64ElfLayout.sortedSectionsExt,
    X64ElfLayout.rawSectionsExt, X64ElfLayout.flatLayoutExt, X64ElfLayout.flatLayout,
    X64ElfLayout.flatProgExt, X64ElfLayout.flatProg, X64ElfLayout.sortedSections]
  rfl

/-- With no further section, the program is the one of `mkX64Host`. -/
theorem mkX64HostExt_nil_prog (spec : X64ElfSpec) (lay : X64ElfLayout) (hX : lay.structuralOkExt spec [] = true)
    (hst : lay.structuralOk spec = true) (L R tp tp') : (mkX64HostExt spec lay [] hX L R tp).prog = (mkX64Host spec lay hst tp').prog := by
  rw [mkX64Host_prog]
  change flattenProg _ (sortByVaddr (lay.rawSections spec ++ [])) = _
  rw [List.append_nil]
  rfl

/-! ## The sections of the check -/

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}
  {L : HostLib (lay.flatProgExt spec X) ((lay.flatLayoutExt spec X).toLayout _)} {R : Prop} {tp : UInt64}

/-- The parts of `structuralOkExt`. -/
private theorem parts (hX : lay.structuralOkExt spec X = true) :
    lay.codeAddrs.length = spec.codeFns.length ∧ lay.instrSizes.length = spec.codeFns.length ∧
      lay.rodataAddrs.length = spec.rodataSecs.length ∧ (∀ s ∈ X, s.dirSizes.length = s.prog.length) ∧
      (flattenDirSizes (lay.sortedSectionsExt spec X)).length ≤ 1048576 ∧
      flatSecsOk (lay.flatLayoutExt spec X) (lay.sortedSectionsExt spec X) 0 = true ∧
      (progLabels (lay.flatProgExt spec X)).Nodup := by
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hX
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hX
  exact ⟨h1, h2, h3, h4, h5, h6, nodup_of_labelKeys (allDistinct_sound h7)⟩

/-- Each section has one size for each directive. -/
theorem dirSizes_ext (hX : lay.structuralOkExt spec X = true) :
    ∀ s ∈ lay.sortedSectionsExt spec X, s.dirSizes.length = s.prog.length := by
  intro s hs
  rcases List.mem_append.mp ((mem_sortByVaddr _ s).mp hs) with h | h
  · exact length_dirSizes spec lay s ((mem_sortByVaddr _ s).mpr h)
  · exact (parts hX).2.2.2.1 s h

private theorem flatLayoutExt_size (hb : (flattenDirSizes (lay.sortedSectionsExt spec X)).length ≤ 1048576) {i n : Nat}
    (h : (flattenDirSizes (lay.sortedSectionsExt spec X))[i]? = some n) :
    (lay.flatLayoutExt spec X).instrSize i = max 1 n ∧ (lay.flatLayoutExt spec X).alignSize i = max 1 n := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  have hg := get_ofListAux 20 _ i _ h (by omega)
  exact ⟨congrArg (max 1) hg, congrArg (max 1) hg⟩

/-! ## The places and the addresses -/

/-- **Each section is placed, with the address of each directive** (or of the end, at the program's length): the checked
functions, tables and GOT slots, and the sections of `X`. -/
theorem X64ElfLayout.structuralOkExt_addrOf (hX : lay.structuralOkExt spec X = true) {s : FlatSec Instr ConstExpr}
    (hs : s ∈ lay.rawSectionsExt spec X) :
    letI : Host := mkX64HostExt spec lay X hX L R tp
    ∃ k, Placed s.prog k ∧ ∀ j ≤ s.prog.length, Host.addrOf (k + j) = Int64.ofNat (s.vaddr + secOffset s j) := by
  letI host : Host := mkX64HostExt spec lay X hX L R tp
  obtain ⟨-, -, -, -, hb, hflat, hnodup⟩ := parts hX
  have hmem : s ∈ lay.sortedSectionsExt spec X := (mem_sortByVaddr _ _).mpr hs
  obtain ⟨m, hm, hsec⟩ := List.mem_iff_getElem.mp hmem
  have hinf : s.prog.IsInfixAt Host.prog (flatOffsetOf (lay.sortedSectionsExt spec X) m) := by
    have h := flat_isInfixAt (.int64 0) (lay.sortedSectionsExt spec X) m hm
    rw [hsec] at h
    exact h
  have hget := List.isInfixAt_iff_getElem?.mp hinf
  refine ⟨flatOffsetOf (lay.sortedSectionsExt spec X) m, ⟨hinf, fun j hj => ?_⟩, ?_⟩
  · cases hd : s.prog[j] with
    | label l =>
      obtain ⟨hkj, hg⟩ := List.getElem?_eq_some_iff.mp (hget j hj)
      exact findIdx?_label_of_nodup Host.prog hnodup hkj (hg.trans hd)
    | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => trivial
  have hbase : Host.addrOf (flatOffsetOf (lay.sortedSectionsExt spec X) m) = Int64.ofNat s.vaddr := by
    have h := flatSecsOk_addrOf (lay.flatLayoutExt spec X) (.int64 0) (lay.sortedSectionsExt spec X) rfl hflat hm
    rw [← Sizes.toLayout_apply, hsec] at h
    exact h
  have hlen : s.dirSizes.length = s.prog.length := dirSizes_ext hX s hmem
  intro j hj
  induction j with
  | zero => simpa [secOffset] using hbase
  | succ j ih =>
    have hjF : j < s.prog.length := by omega
    have hjd : j < s.dirSizes.length := by omega
    have hprog := hget j hjF
    have hent : (flattenDirSizes (lay.sortedSectionsExt spec X))[flatOffsetOf (lay.sortedSectionsExt spec X) m + j]? =
        some s.dirSizes[j] := by
      have h := flattenDirSizes_offset (lay.sortedSectionsExt spec X) (dirSizes_ext hX) m hm j
        (by rw [hsec]; exact hjd)
      simpa only [hsec] using h
    have hsz := flatLayoutExt_size hb hent
    have hsize : Host.layout.size (flatOffsetOf (lay.sortedSectionsExt spec X) m + j) =
        directiveBytes s.prog[j] s.dirSizes[j] := by
      change ((lay.flatLayoutExt spec X).toLayout (lay.flatProgExt spec X)).size _ = _
      rw [Sizes.toLayout_size _ _ hprog]
      generalize s.prog[j] = d
      cases d <;> first | rfl | exact hsz.1 | exact hsz.2
    have hstep : secOffset s (j + 1) = secOffset s j + directiveBytes s.prog[j] s.dirSizes[j] := by
      unfold secOffset
      rw [List.take_add_one, List.sum_append, List.getElem?_zipWith, List.getElem?_eq_getElem hjF,
        List.getElem?_eq_getElem hjd]
      simp
    rw [← Nat.add_assoc, Host.addrOf_succ hprog, ih (by omega), hsize, ofNat_add_ofNat, hstep, Nat.add_assoc]

/-- **A section that begins with a label has the label at its address**: a checked one, or one of `X`. -/
theorem X64ElfLayout.structuralOkExt_label (hX : lay.structuralOkExt spec X = true) {s : FlatSec Instr ConstExpr}
    (hs : s ∈ lay.rawSectionsExt spec X) {l : _root_.Label} {rest : _root_.Program} (hp : s.prog = .label l :: rest) :
    @Kraken.Labels.label! (@instLabelsOfHost (mkX64HostExt spec lay X hX L R tp)) l = Int64.ofNat s.vaddr := by
  letI : Host := mkX64HostExt spec lay X hX L R tp
  obtain ⟨k, hP, ha⟩ := X64ElfLayout.structuralOkExt_addrOf hX hs
  have h := hP.label (j := 0) (l := l) (by rw [hp]; rfl)
  rw [ha 0 (Nat.zero_le _)] at h
  simpa [secOffset] using h

/-- **The checked functions, tables and GOT slots beside `X`**: function `i` is placed, with the address of each
directive; the label of each read-only table and of each GOT slot is at its address in the layout. -/
theorem X64ElfLayout.structuralOkExt_layout (hX : lay.structuralOkExt spec X = true) :
    letI : Host := mkX64HostExt spec lay X hX L R tp
    (∀ i (hi : i < spec.codeFns.length), ∃ k, Placed spec.codeFns[i].2 k ∧ ∀ j ≤ spec.codeFns[i].2.length,
      Host.addrOf (k + j) =
        Int64.ofNat (lay.codeAddrs.getD i 0 + codeOffset spec.codeFns[i].2 (lay.instrSizes.getD i []) j)) ∧
    (∀ j (hj : j < spec.rodataSecs.length),
      Kraken.label! spec.rodataSecs[j].1 = Int64.ofNat (lay.rodataAddrs.getD j 0)) ∧
    ∀ l a, lay.lookupGot l = some a → Kraken.label! (gotLabel l) = Int64.ofNat a := by
  obtain ⟨hC, hS, hR, -, -, -, -⟩ := parts hX
  refine ⟨fun i hi => ?_, fun j hj => ?_, fun l a hl => ?_⟩
  · have hi' : i < ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).length := by
      simp [List.length_zip, hC, hS, hi]
    have hmem : x64CodeFlatSec lay.codeAddrs[i] spec.codeFns[i].2 lay.instrSizes[i] ∈ lay.rawSectionsExt spec X := by
      refine List.mem_append_left X (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.getElem_mem hi', ?_⟩))
      simp [List.getElem_zip]
    rw [show lay.codeAddrs.getD i 0 = lay.codeAddrs[i] by simp [List.getD, show i < lay.codeAddrs.length by omega],
      show lay.instrSizes.getD i [] = lay.instrSizes[i] by simp [List.getD, show i < lay.instrSizes.length by omega]]
    exact X64ElfLayout.structuralOkExt_addrOf hX hmem
  · have hj' : j < (spec.rodataSecs.zip lay.rodataAddrs).length := by simp [List.length_zip, hR, hj]
    have hmem : x64RodataFlatSec spec.rodataSecs[j].1 spec.rodataSecs[j].2 lay.rodataAddrs[j] ∈
        lay.rawSectionsExt spec X := by
      refine List.mem_append_left X (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨_, List.getElem_mem hj', ?_⟩)))
      simp [List.getElem_zip]
    rw [show lay.rodataAddrs.getD j 0 = lay.rodataAddrs[j] by
      simp [List.getD, show j < lay.rodataAddrs.length by omega]]
    exact X64ElfLayout.structuralOkExt_label hX hmem (rest := [_]) rfl
  · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hl
    have hpl : p.1 = l := by simpa using List.find?_some hp
    have hmem : x64GotFlatSec l p.2 ∈ lay.rawSectionsExt spec X :=
      List.mem_append_left X (List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hp, by rw [← hpl]⟩)))
    exact X64ElfLayout.structuralOkExt_label hX hmem (rest := [_]) rfl

/-! ## The sections are apart -/

private theorem insertByVaddr_perm {I C : Type} (s : FlatSec I C) :
    ∀ xs : List (FlatSec I C), (insertByVaddr s xs).Perm (s :: xs)
  | [] => .refl _
  | x :: xs => by
    unfold insertByVaddr
    split
    · exact .refl _
    · exact ((insertByVaddr_perm s xs).cons x).trans (.swap s x xs)

private theorem sortByVaddr_perm {I C : Type} : ∀ xs : List (FlatSec I C), (sortByVaddr xs).Perm xs
  | [] => .refl _
  | x :: xs => (insertByVaddr_perm x _).trans ((sortByVaddr_perm xs).cons x)

private theorem flatSecsOk_pairwise {I C : Type} (l : Sizes) :
    ∀ (secs : List (FlatSec I C)) (k : Nat), flatSecsOk l secs k = true →
      secs.Pairwise (fun s t => s.vaddr + s.byteLen ≤ t.vaddr)
  | [], _, _ => .nil
  | [_], _, _ => List.pairwise_singleton _ _
  | s₁ :: s₂ :: rest, k, h => by
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := flatSecsOk_pairwise l (s₂ :: rest) _ h.2
    refine .cons (fun t ht => ?_) ih
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h.1.2
    · have := List.rel_of_pairwise_cons ih ht
      omega

/-- **No two sections share a byte**, the checked ones and those of `X`. -/
theorem X64ElfLayout.structuralOkExt_pairwise (hX : lay.structuralOkExt spec X = true) :
    (lay.rawSectionsExt spec X).Pairwise
      (fun s t => s.vaddr + s.byteLen ≤ t.vaddr ∨ t.vaddr + t.byteLen ≤ s.vaddr) :=
  ((flatSecsOk_pairwise _ _ _ (parts hX).2.2.2.2.2.1).imp Or.inl).perm (sortByVaddr_perm _) Or.symm

end

end NativeRustcX64.BinaryBridge

/-! ## The linked program beside its C library -/

namespace NativeRustcX64.BinaryBridge

open NativeRustc.ElfWitness

@[expose] public section

/-- The entries of a library whose sections are `lib`: the address of each. -/
def LibEntry (lib : List (FlatSec Instr ConstExpr)) (a : Int64) : Prop := ∃ s ∈ lib, a = Int64.ofNat s.vaddr

/-- A section of the library beside the program: labels and data, with at least one byte. It has no instruction, as the library is no code of the machine, and its bytes are at addresses that no section of the program
has (`structuralOkExt`). -/
def libSecOk (s : FlatSec Instr ConstExpr) : Bool :=
  s.prog.all (fun | .label _ | .byteArray _ | .word _ _ => true | _ => false) && decide (0 < secOffset s s.prog.length)

end

public section

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- **The program has no code at an entry of `lib`.** -/
theorem libEntry_off {lib : List (FlatSec Instr ConstExpr)} (hX : lay.structuralOkExt spec (X ++ lib) = true) (hlib : lib.all libSecOk = true) :
    ∀ k d, (lay.flatProgExt spec (X ++ lib))[k]? = some d → 0 < ((lay.flatLayoutExt spec (X ++ lib)).toLayout (lay.flatProgExt spec (X ++ lib))).size k →
      LibEntry lib ((((lay.flatLayoutExt spec (X ++ lib)).toLayout (lay.flatProgExt spec (X ++ lib))).apply (lay.flatProgExt spec (X ++ lib))).addrOf k) → IsData d := by
  intro k d hd hk ⟨s, hs, ha⟩
  letI host : Host := mkX64HostExt spec lay (X ++ lib) hX (.none _ _) True 0
  change Host.prog[k]? = some d at hd
  change 0 < Host.layout.size k at hk
  change Host.addrOf k = _ at ha
  obtain ⟨hdata, hpos⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hlib s hs)
  have hpos := of_decide_eq_true hpos
  obtain ⟨k0, hP, hA⟩ := X64ElfLayout.structuralOkExt_addrOf (L := .none _ _) (R := True) (tp := 0) hX
    (show s ∈ lay.rawSectionsExt spec (X ++ lib) from List.mem_append_right _ (List.mem_append_right _ hs))
  -- The first directive of the section that has bytes.
  have key : ∀ n, n ≤ s.prog.length → 0 < secOffset s n → ∃ j < n, secOffset s j = 0 ∧ 0 < secOffset s (j + 1) := by
    intro n
    induction n with
    | zero => intro _ h; simp [secOffset] at h
    | succ n ih =>
      intro hn h
      by_cases h0 : secOffset s n = 0
      · exact ⟨n, n.lt_succ_self, h0, h⟩
      · obtain ⟨j, hj, h1, h2⟩ := ih (by omega) (Nat.pos_of_ne_zero h0)
        exact ⟨j, by omega, h1, h2⟩
  obtain ⟨j, hj, h0, h1⟩ := key _ (Nat.le_refl _) hpos
  have hg := List.isInfixAt_iff_getElem?.mp hP.1 j hj
  have a0 := hA j (Nat.le_of_lt hj)
  rw [h0, Nat.add_zero] at a0
  have hsz : 0 < Host.layout.size (k0 + j) := by
    refine Nat.pos_of_ne_zero fun hz ↦ ?_
    have a1 := hA (j + 1) hj
    rw [← Nat.add_assoc, Host.addrOf_succ hg, hz, a0] at a1
    have hl : s.dirSizes.length = s.prog.length := dirSizes_ext hX s ((mem_sortByVaddr _ _).mpr (List.mem_append_right _ (List.mem_append_right _ hs)))
    have hs1 : secOffset s (j + 1) = secOffset s j + directiveBytes s.prog[j] (s.dirSizes[j]'(by omega)) := by
      unfold secOffset
      rw [List.take_add_one, List.sum_append, List.getElem?_zipWith, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega)]
      simp
    have hb : Host.layout.size (k0 + j) = directiveBytes s.prog[j] (s.dirSizes[j]'(by omega)) := by
      change ((lay.flatLayoutExt spec (X ++ lib)).toLayout (lay.flatProgExt spec (X ++ lib))).size _ = _
      have hd' := List.all_eq_true.mp hdata _ (List.getElem_mem hj)
      rw [Sizes.toLayout_size _ _ hg]
      revert hd'
      generalize s.prog[j] = e
      cases e <;> first | exact fun _ ↦ rfl | (intro h; cases h)
    omega
  -- Two directives with bytes at one address are one.
  have he : Host.exe.sizeBefore k = Host.exe.sizeBefore (k0 + j) := Host.sizeBefore_eq_of_addrOf_eq (ha.trans a0.symm)
  have hne : ∀ {a b : Nat} {c}, Host.prog[a]? = some c → 0 < Host.layout.size a → Host.exe.sizeBefore a = Host.exe.sizeBefore b → ¬ a < b := by
    intro a b c hc hp e hlt
    have h2 := Host.exe.sizeBefore_mono (show a + 1 ≤ b from hlt)
    have h3 : Host.exe.sizeBefore (a + 1) = Host.exe.sizeBefore a + Host.layout.size a :=
      Kraken.Executable.sizeBefore_succ _ (c := {directive := c, size := Host.layout.size a}) (by rw [Host.exe_getElem?, hc]; rfl)
    omega
  have hkj : k = k0 + j := Nat.le_antisymm (Nat.le_of_not_lt (hne hg hsz he.symm)) (Nat.le_of_not_lt (hne hd hk he))
  subst hkj
  have hdj : d = s.prog[j] := Option.some.inj (hd.symm.trans hg)
  have hd' := List.all_eq_true.mp hdata _ (List.getElem_mem hj)
  rw [← hdj] at hd'
  cases d with
  | label l => simp [Kraken.Layout.size, hd] at hk
  | byteArray _ | word _ _ => trivial
  | _ => cases hd'

end

@[expose] public section

/-- **The host of a linked program with its C library beside it**: the program is the checked sections and the further ones `X`, and the library's sections `lib` hold data at the library's addresses. A call entered
at the address of a section of `lib` is one step, to any state that `ans` allows. The constructor refuses a library that meets the program's text: `hX` has no two sections that share a byte, and `hlib` no
instruction in `lib`. It is the host for theorems that speak of the real file: `ans` is then what the real library does, `refuses` what its refusal of memory proves, `tp` the FS base of the thread, and the
statement owes that each function the contracts name is an entry (`ProverAsm.Runtime.TextOk`) and that each call has an answer (`HostLib.Live`). -/
@[instance_reducible]
def mkX64HostLib (spec : X64ElfSpec) (lay : X64ElfLayout) (X lib : List (FlatSec Instr ConstExpr)) (hX : lay.structuralOkExt spec (X ++ lib) = true) (hlib : lib.all libSecOk = true)
    (ans : MachineState → MachineState → Prop) (fs : ∀ s t, ans s t → t.data.fsBase = s.data.fsBase) (refuses : Prop) (tp : UInt64) : Host :=
  mkX64HostExt spec lay (X ++ lib) hX ⟨LibEntry lib, ans, libEntry_off hX hlib, fs⟩ refuses tp

end

public section

/-- The label at the head of a section of the library is an entry. -/
theorem mkX64HostLib_entry {spec : X64ElfSpec} {lay : X64ElfLayout} {X lib : List (FlatSec Instr ConstExpr)} {hX : lay.structuralOkExt spec (X ++ lib) = true}
    {hlib : lib.all libSecOk = true} {ans fs} {R : Prop} {tp : UInt64}
    {s : FlatSec Instr ConstExpr} (hs : s ∈ lib) {l : Label} {rest : Program} (hp : s.prog = .label l :: rest) :
    letI : Host := mkX64HostLib spec lay X lib hX hlib ans fs R tp
    Host.library.entry (Kraken.label! l) :=
  ⟨s, hs, X64ElfLayout.structuralOkExt_label hX (List.mem_append_right _ (List.mem_append_right _ hs)) hp⟩

end

end NativeRustcX64.BinaryBridge
