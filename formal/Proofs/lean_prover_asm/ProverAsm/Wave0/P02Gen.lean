module

public import Elf.X64.ExtLayout
public import Elf.X64.Linear
public import Elf.X64.Ud2Size
import all Bridge.Elf.X64.BinaryBridge
import all Elf.X64.Linear

/-!
# What an accepted linked ELF gives, for any specification

From `verifyX64Elf spec bs lay = .ok ()` and `lay.structuralOkExt spec X = true`, with no evaluation of the image:

- `code_placed`: each code function's place, its directives' addresses and sizes on the host with `X`;
- `labelTable_label?`: every label of the layout's table resolves to its address there;
- `extEdgesOk_of_verify`, `gotEvidenceOk_of_verify`: two checks that acceptance includes.

`imageCheck` is one executable check of what acceptance does not include or no theorem reads from it: the file type,
immediate binding, the interpreter, the writable file aliases, the relaxed thread-local pairs and two direct calls.
Its soundness: `imageCheck_sound`, with `relaxed_of_walk`, `aliasOk_sound` and `entryCallOk_sound`.
-/

namespace W0P02

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64
open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

@[expose] public section

/-! ## Sizes that fit a program -/

/-- `szs` gives one positive size to each instruction and alignment of the program, which has no data directive. -/
def fits : Program → List Nat → Bool
  | [], [] => true
  | .label _ :: ds, szs => fits ds szs
  | .align _ _ :: ds, s :: szs => decide (0 < s) && fits ds szs
  | .instr _ :: ds, s :: szs => decide (0 < s) && fits ds szs
  | _, _ => false

/-! ## The executable check -/

/-- `NoFileAlias`: the file bytes of the `n` bytes at `a` are in no other writable `PT_LOAD`. -/
def aliasOk (elf : File) (a n : Nat) : Bool :=
  match vaddrToFileOff elf.bytes elf.phdrs a n with
  | none => false
  | some o => elf.loadSegments.all fun seg =>
      seg.pFlags &&& PF_W == 0 || decide (elf.findLoadSegment a n = some seg) ||
        decide (o + n ≤ seg.pOffset ∨ seg.pOffset + seg.pFilesz ≤ o)

/-- The 12 bytes at `a` are the linker's relaxed thread-local access. -/
def relaxedAt (elf : File) (a : Nat) : Bool :=
  decide (a < 2 ^ 64) &&
    match elf.vaddrToSlice a 12 with
    | some b => x64RelaxedTlsAt b 0
    | none => false

/-- The next directive is `callq __tls_get_addr@PLT`. -/
def tlsCallNext : Program → Bool
  | .instr c :: _ => x64IsTlsGetAddrCall c
  | _ => false

/-- Each instruction of the function at `a` that a call of `__tls_get_addr` follows is at a relaxed access. -/
def tlsWalk (elf : File) : Nat → Program → List Nat → Bool
  | _, [], _ => true
  | a, .label _ :: ds, szs => tlsWalk elf a ds szs
  | a, .align _ _ :: ds, s :: szs => tlsWalk elf (a + s) ds szs
  | a, .instr _ :: ds, s :: szs => (!tlsCallNext ds || relaxedAt elf a) && tlsWalk elf (a + s) ds szs
  | _, _, _ => false

/-- The 5 bytes at `pc` decode to a direct call of `v`. -/
def callAt (elf : File) (pc v : Nat) : Bool :=
  match elf.vaddrToSlice pc 5 with
  | none => false
  | some b =>
    match decodeX64Instr b 0 pc with
    | .ok (.regular .W64 .W64 (.call (.rel (.int64 x))), 5) => x == Int64.ofNat v
    | _ => false

/-- The function symbol `caller` holds a direct call of the layout's `entry` at `pc`. -/
def entryCallOk (spec : X64ElfSpec) (elf : File) (lay : X64ElfLayout) (entry caller : Label) (pc : Nat) : Bool :=
  match (lay.labelTable spec).find? (fun p => p.1 == entry) with
  | none => false
  | some p =>
    elf.symtab.any (fun s => decide (s.name = caller ∧ s.shndx ≠ SHN_UNDEF ∧ s.info &&& 0xF = STT_FUNC ∧
      s.value ≤ pc ∧ pc + 5 ≤ s.value + s.size)) &&
    elf.isExecNonWritable pc 5 && elf.noRelasInRange pc 5 && callAt elf pc p.2

/-- The static `l` of the layout takes `n` bytes, at a multiple of `al`, and does not wrap around. The checker compares
a static's alignment only for the labels that `spec.dataAlign` names. -/
def staticOk (spec : X64ElfSpec) (lay : X64ElfLayout) (l : Label) (n al : Nat) : Bool :=
  (spec.dataSecs.zip lay.dataAddrs).any fun t =>
    decide (t.1.1 = l ∧ (t.1.2.map RelroItem.size).sum = n ∧ t.2 % al = 0 ∧ t.2 + n ≤ 2 ^ 64)

/-- The checks of the image beside `verifyX64Elf`'s. -/
def imageCheck (spec : X64ElfSpec) (elf : File) (lay : X64ElfLayout) : Bool :=
  elf.ehdr.eType == ET_DYN && elf.bindsNow && elf.phdrs.any (·.pType == PT_INTERP) &&
  (List.range spec.codeFns.length).all (fun i =>
    aliasOk elf (lay.codeAddrs.getD i 0) (lay.instrSizes.getD i []).sum) &&
  (spec.rodataSecs.zip lay.rodataAddrs).all (fun t => aliasOk elf t.2 t.1.2.length) &&
  (spec.relroSecs.zip lay.relroAddrs).all (fun t => aliasOk elf t.2 (t.1.2.map RelroItem.size).sum) &&
  ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).all (fun q => tlsWalk elf q.1.2 q.1.1.2 q.2)

end

public section

variable {spec : X64ElfSpec} {bs : ByteArray} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-! ## The placed code -/

theorem instrSizeList_pos : ∀ (prog : Program) (szs : List Nat) (j n : Nat),
    (instrSizeList prog szs)[j]? = some n → 1 ≤ n
  | [], _, j, n, h => by simp [instrSizeList] at h
  | d :: ds, [], 0, n, h => by simp [instrSizeList] at h; omega
  | d :: ds, [], j + 1, n, h => instrSizeList_pos ds [] j n (by simpa [instrSizeList] using h)
  | d :: ds, s :: ss, j, n, h => by
    unfold instrSizeList at h
    split at h
    · cases j with
      | zero => simp at h; omega
      | succ j => exact instrSizeList_pos ds ss j n (by simpa using h)
    · cases j with
      | zero => simp at h; omega
      | succ j => exact instrSizeList_pos ds (s :: ss) j n (by simpa using h)

/-- A function that begins with a label has one place. -/
theorem placed_unique [Host] {F : Program} {l : Label} {rest : Program} (h : F = .label l :: rest) {k k' : Nat}
    (hP : Placed F k) (hP' : Placed F k') : k = k' := by
  subst h
  have a : Host.prog.findIdx? (· = .label l) = some (k + 0) := hP.2 0 (by simp)
  have b : Host.prog.findIdx? (· = .label l) = some (k' + 0) := hP'.2 0 (by simp)
  exact Option.some.inj (a.symm.trans b)

/-- **A checked function on the host with `X`**: its place, its directives' addresses, and the size that the layout
reads for each instruction and alignment. -/
theorem code_placed (hX : lay.structuralOkExt spec X = true) {i : Nat} (hi : i < spec.codeFns.length) {l : Label}
    {rest : Program} (hh : spec.codeFns[i].2 = .label l :: rest) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ k, Placed spec.codeFns[i].2 k ∧
      (∀ j ≤ spec.codeFns[i].2.length, Host.addrOf (k + j) =
        Int64.ofNat (lay.codeAddrs.getD i 0 + codeOffset spec.codeFns[i].2 (lay.instrSizes.getD i []) j)) ∧
      ∀ j (hj : j < spec.codeFns[i].2.length), sizedByLayout spec.codeFns[i].2[j] = true →
        Host.layout.size (k + j) = (instrSizeList spec.codeFns[i].2 (lay.instrSizes.getD i [])).getD j 0 := by
  letI host : Host := mkX64HostExt spec lay X hX
  obtain ⟨k, hP, haddr⟩ := X64ElfLayout.structuralOkExt_addrOf spec lay X hX hi
  refine ⟨k, hP, haddr, fun j hj hs => ?_⟩
  have h := hX
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlenC, hlenS⟩, _⟩, _⟩, _⟩, _⟩, hb⟩, _⟩, _⟩ := h
  have hgetS : lay.instrSizes.getD i [] = lay.instrSizes[i] := by
    simp [List.getD, show i < lay.instrSizes.length by omega]
  have hmem : x64CodeFlatSec lay.codeAddrs[i] spec.codeFns[i].2 lay.instrSizes[i] ∈ lay.rawSectionsExt spec X :=
    List.mem_append_left X (mem_rawSections_code spec lay hlenC hlenS hi)
  obtain ⟨m, hm, hPm⟩ := structuralOkExt_placedAt hX hmem
  replace hPm : Placed spec.codeFns[i].2 (flatOffsetOf (lay.sortedSectionsExt spec X) m) := hPm
  obtain rfl := placed_unique hh hP hPm
  rw [hgetS]
  generalize lay.instrSizes[i] = szs at hm ⊢
  generalize spec.codeFns[i].2 = F at hm hj hs hP ⊢
  have hj' : j < (instrSizeList F szs).length := by rw [instrSizeList_length]; exact hj
  have hflat := flattenDirSizes_getElem? (lay.sortedSectionsExt spec X)
    (X64ElfLayout.sortedSectionsExt_dirSizes hX) m j _ hm hj
  rw [show (x64CodeFlatSec lay.codeAddrs[i] F szs).dirSizes = instrSizeList F szs from rfl,
    List.getElem?_eq_getElem hj'] at hflat
  obtain ⟨hfl, hget⟩ := List.getElem?_eq_some_iff.mp hflat
  have hsz := flatLayoutExt_instrSize spec lay X hb _ hfl
  rw [hget] at hsz
  have hpos := instrSizeList_pos F szs j _ (List.getElem?_eq_getElem hj')
  have hprog : Host.prog[flatOffsetOf (lay.sortedSectionsExt spec X) m + j]? = some F[j] :=
    hP.1.getElem?_of (List.getElem?_eq_getElem hj) rfl
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
  change ((lay.flatLayoutExt spec X).toLayout (lay.flatProgExt spec X)).size _ = _
  rw [Sizes.toLayout_size _ _ hprog]
  generalize F[j] = d at hs
  cases d with
  | instr _ => exact hsz.1.trans (by omega)
  | align _ _ => exact hsz.2.trans (by omega)
  | nop _ => exact hsz.1.trans (by omega)
  | label _ | byteArray _ | word _ _ | nops _ => simp [sizedByLayout] at hs

/-! ## The accepted sizes fit -/

private theorem relaxedSize_pos {b : ByteArray} {off : Nat} {e : Instr} {ds : Program} {len : Nat}
    (h : x64RelaxedTlsSize? b off e ds = some len) : 0 < len := by
  unfold x64RelaxedTlsSize? at h
  split at h
  · simp only [Option.some.injEq] at h; omega
  · split at h
    · simp only [Option.some.injEq] at h; omega
    · cases h

private theorem matchGo_fits (bytes : ByteArray) (vaddr : Nat) (lk : Label → Option Nat) (ae : Label → Bool) :
    ∀ (ds : Program) (off idx : Nat) (acc res : List Nat),
      matchX64Program.go bytes vaddr lk ae off idx acc ds = .ok res →
      ∃ tail, res = acc.reverse ++ tail ∧ fits ds tail = true
  | [], off, idx, acc, res, h => by
    rw [matchX64Program.go.eq_def] at h
    simp only at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨[], by simp [h], rfl⟩
    · cases h
  | d :: ds, off, idx, acc, res, h => by
    rw [matchX64Program.go.eq_def] at h
    simp only at h
    split at h
    · next heq => cases heq
    · next l ds' heq =>
      cases heq
      obtain ⟨tail, hres, hq⟩ := matchGo_fits bytes vaddr lk ae ds off (idx + 1) acc res h
      exact ⟨tail, hres, by simpa [fits] using hq⟩
    · next a ds' heq =>
      cases heq
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · next hn =>
          obtain ⟨tail, hres, hq⟩ := matchGo_fits bytes vaddr lk ae ds _ (idx + 1) _ res h
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hn
          exact ⟨(a - (vaddr + off) % a) % a :: tail, by simp [hres],
            by simp only [fits, hq, Bool.and_true, decide_eq_true_eq]; exact Nat.pos_of_ne_zero hn.1⟩
    · next e ds' heq =>
      cases heq
      split at h
      · next len hlen =>
        obtain ⟨tail, hres, hq⟩ := matchGo_fits bytes vaddr lk ae ds (off + len) (idx + 1) (len :: acc) res h
        exact ⟨len :: tail, by simp [hres], by simp [fits, hq, relaxedSize_pos hlen]⟩
      obtain ⟨⟨dec, len⟩, -, h⟩ := bind_ok h
      simp only at h
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · next hl =>
        split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · obtain ⟨tail, hres, hq⟩ := matchGo_fits bytes vaddr lk ae ds (off + len) (idx + 1) (len :: acc) res h
          simp only [beq_iff_eq] at hl
          exact ⟨len :: tail, by simp [hres],
            by simp only [fits, hq, Bool.and_true, decide_eq_true_eq]; exact Nat.pos_of_ne_zero hl⟩
    · cases h

/-- **An accepted function's sizes fit its program.** -/
theorem fits_of_verify (hok : verifyX64Elf spec bs lay = .ok ()) {i : Nat} (hi : i < spec.codeFns.length) :
    fits spec.codeFns[i].2 (lay.instrSizes.getD i []) = true := by
  obtain ⟨slice, lk, h⟩ := verifyX64Elf_match hok hi
  obtain ⟨tail, hres, hq⟩ := matchGo_fits _ _ _ _ _ 0 0 [] _ h
  simp only [List.reverse_nil, List.nil_append] at hres
  rw [hres]
  exact hq

theorem codeOffset_zero (F : Program) (szs : List Nat) : codeOffset F szs 0 = 0 := by simp [codeOffset]

theorem codeOffset_label (l : Label) (ds : Program) (szs : List Nat) (j : Nat) :
    codeOffset (.label l :: ds) szs (j + 1) = codeOffset ds szs j := by
  unfold codeOffset
  rw [instrSizeList_unsized _ rfl]
  simp [directiveBytes]

theorem codeOffset_instr (e : Instr) (ds : Program) {s : Nat} (hs : 0 < s) (szs : List Nat) (j : Nat) :
    codeOffset (.instr e :: ds) (s :: szs) (j + 1) = s + codeOffset ds szs j := by
  unfold codeOffset
  rw [instrSizeList_sized _ rfl]
  simp only [List.zipWith_cons_cons, List.take_succ_cons, List.sum_cons, directiveBytes]
  omega

theorem codeOffset_align (a : Nat) (o : Option Nat) (ds : Program) {s : Nat} (hs : 0 < s) (szs : List Nat) (j : Nat) :
    codeOffset (.align a o :: ds) (s :: szs) (j + 1) = s + codeOffset ds szs j := by
  unfold codeOffset
  rw [instrSizeList_sized _ rfl]
  simp only [List.zipWith_cons_cons, List.take_succ_cons, List.sum_cons, directiveBytes]
  omega

/-! ## The label table -/

/-- With sizes that fit, the table's label addresses are those of the directives. -/
theorem programLabels_offset : ∀ (ds : Program) (szs : List Nat) (va : Nat), fits ds szs = true →
    ∀ p ∈ x64ProgramLabels va ds szs, ∃ j, ds[j]? = some (.label p.1) ∧ p.2 = va + codeOffset ds szs j
  | [], szs, va, _, p, hp => by simp [x64ProgramLabels] at hp
  | .label l :: ds, szs, va, h, p, hp => by
    simp only [x64ProgramLabels, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨0, rfl, by simp [codeOffset_zero]⟩
    · obtain ⟨j, hj, e⟩ := programLabels_offset ds szs va (by simpa [fits] using h) p hp
      exact ⟨j + 1, by simpa using hj, by rw [codeOffset_label]; exact e⟩
  | .instr e :: ds, s :: szs, va, h, p, hp => by
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨j, hj, e'⟩ := programLabels_offset ds szs (va + s) h.2 p (by simpa [x64ProgramLabels] using hp)
    exact ⟨j + 1, by simpa using hj, by rw [codeOffset_instr _ _ h.1]; omega⟩
  | .align a o :: ds, s :: szs, va, h, p, hp => by
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨j, hj, e'⟩ := programLabels_offset ds szs (va + s) h.2 p (by simpa [x64ProgramLabels] using hp)
    exact ⟨j + 1, by simpa using hj, by rw [codeOffset_align _ _ _ h.1]; omega⟩
  | .instr _ :: _, [], _, h, _, _ | .align _ _ :: _, [], _, h, _, _ | .byteArray _ :: _, _, _, h, _, _
  | .word _ _ :: _, _, _, h, _, _ | .nops _ :: _, _, _, h, _, _ | .nop _ :: _, _, _, h, _, _ => by
    simp [fits] at h

/-- A label of a placed function resolves to its directive's address. -/
theorem label?_of_placed [Host] {F : Program} {k j : Nat} {l : Label} (hP : Placed F k)
    (hj : F[j]? = some (.label l)) : Kraken.Labels.label? l = some (Host.addrOf (k + j)) := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hj
  have h0 := hP.2 j hlt
  rw [he] at h0
  have h0 : Host.prog.findIdx? (· = .label l) = some (k + j) := h0
  have hk : Host.prog.findIdx? (·.isLabel l) = some (k + j) := by
    rw [← h0]
    congr 1
    funext d
    exact Bool.eq_iff_iff.mpr (by simp [Kraken.Directive.isLabel_iff])
  exact Kraken.label?_eq_some_addrOf hk

/-- The first label of a section resolves to the section's address. -/
theorem label?_headSec (hX : lay.structuralOkExt spec X = true) {s : FlatSec Instr ConstExpr}
    (hs : s ∈ lay.rawSectionsExt spec X) {l : Label} {rest : Program} (hp : s.prog = .label l :: rest) :
    letI : Host := mkX64HostExt spec lay X hX
    Kraken.Labels.label? l = some (Int64.ofNat s.vaddr) := by
  letI : Host := mkX64HostExt spec lay X hX
  obtain ⟨k, hP, ha⟩ := X64ElfLayout.structuralOkExt_placed spec lay X hX hs
  have h := label?_of_placed hP (j := 0) (l := l) (by rw [hp]; rfl)
  rw [Nat.add_zero, ha] at h
  exact h

/-- **Every label of the layout's table resolves to its address** on the host with `X`. -/
theorem labelTable_label? (hok : verifyX64Elf spec bs lay = .ok ()) (hX : lay.structuralOkExt spec X = true)
    {p : Label × Nat} (hp : p ∈ lay.labelTable spec) :
    letI : Host := mkX64HostExt spec lay X hX
    Kraken.Labels.label? p.1 = some (Int64.ofNat p.2) := by
  letI : Host := mkX64HostExt spec lay X hX
  have h := hX
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlenC, hlenS⟩, hlenR⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  simp only [X64ElfLayout.labelTable, List.mem_append] at hp
  rcases hp with ((((hp | hp) | hp) | hp) | hp) | hp
  · obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    have hi' : i < spec.codeFns.length := by simp only [List.length_zip] at hi; omega
    have hC : lay.codeAddrs.getD i 0 = lay.codeAddrs[i] := by
      simp [List.getD, show i < lay.codeAddrs.length by omega]
    have hS : lay.instrSizes.getD i [] = lay.instrSizes[i] := by
      simp [List.getD, show i < lay.instrSizes.length by omega]
    simp only [List.getElem_zip] at hp
    obtain ⟨j, hj, e⟩ := programLabels_offset _ _ _ (hS ▸ fits_of_verify hok hi') p hp
    obtain ⟨k, hP, haddr⟩ := X64ElfLayout.structuralOkExt_addrOf spec lay X hX hi'
    rw [label?_of_placed hP hj, haddr j (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hj).1), hC, hS, e]
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    have hj' : j < spec.rodataSecs.length := by simp only [List.length_zip] at hj; omega
    obtain ⟨b, hs⟩ := mem_rawSections_rodata spec lay hlenR hj'
    simp only [List.getElem_zip]
    exact label?_headSec hX (List.mem_append_left X hs) (rest := [_]) rfl
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact label?_headSec hX (List.mem_append_left X (mem_rawSections_got spec lay hq)) (rest := [_]) rfl
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hs : x64RelroFlatSec q.1.1 q.1.2 q.2 ∈ lay.rawSections spec :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩))))
    exact label?_headSec hX (List.mem_append_left X hs) (rest := _) rfl
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hs : x64RelroFlatSec q.1.1 q.1.2 q.2 ∈ lay.rawSections spec :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩)))))
    exact label?_headSec hX (List.mem_append_left X hs) (rest := _) rfl
  · exact label?_headSec hX (List.mem_append_left X (mem_rawSections_dtpoff spec lay hp)) (rest := []) rfl

/-! ## Two checks that acceptance includes -/

/-- A `do` block's conditional check, then the rest. -/
private theorem joinPoint_ok {ε β : Type} {c : Prop} [Decidable c] {x : Except ε PUnit} {f : PUnit → Except ε β} {b : β}
    (h : (if c then x >>= f else f PUnit.unit) = .ok b) : (c → x = .ok PUnit.unit) ∧ ∃ u, f u = .ok b := by
  split at h
  · obtain ⟨u, hx, h⟩ := bind_ok h
    exact ⟨fun _ => hx, u, h⟩
  · next hc => exact ⟨fun h' => absurd h' hc, _, h⟩

private theorem verifyBytes_tail (h : verifyX64ElfBytes spec bs lay = .ok ()) :
    ∃ elf, NativeRustc.Binary.Elf64.parse bs = .ok elf ∧
      (spec.checkExtTargets = true → x64ExtEdgesCheck spec elf lay = .ok ()) ∧
      x64GotEvidenceCheck spec elf lay = .ok () := by
  unfold verifyX64ElfBytes at h
  obtain ⟨elf, hp, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  refine ⟨elf, hp, ?_⟩
  obtain ⟨he, u, h⟩ := joinPoint_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  exact ⟨he, h⟩

theorem extEdgesOk_of_verify (hok : verifyX64Elf spec bs lay = .ok ()) (hc : spec.checkExtTargets = true) :
    x64ExtEdgesOk spec bs lay = true := by
  obtain ⟨elf, hp, h, -⟩ := verifyBytes_tail (verifyX64Elf_bytes hok)
  simp [x64ExtEdgesOk, hp, bind, Except.bind, h hc]

theorem gotEvidenceOk_of_verify (hok : verifyX64Elf spec bs lay = .ok ()) : x64GotEvidenceOk spec bs lay = true := by
  obtain ⟨elf, hp, -, h⟩ := verifyBytes_tail (verifyX64Elf_bytes hok)
  simp [x64GotEvidenceOk, hp, bind, Except.bind, h]

/-! ## The executable check is sound -/

theorem aliasOk_sound {elf : File} {a n : Nat} (h : aliasOk elf a n = true) :
    ∃ o, vaddrToFileOff elf.bytes elf.phdrs a n = some o ∧
      ∀ seg ∈ elf.loadSegments, seg.pFlags &&& PF_W ≠ 0 → elf.findLoadSegment a n ≠ some seg →
        o + n ≤ seg.pOffset ∨ seg.pOffset + seg.pFilesz ≤ o := by
  unfold aliasOk at h
  split at h
  · cases h
  · next o ho =>
    refine ⟨o, ho, fun seg hs hw hne => ?_⟩
    have h := List.all_eq_true.mp h seg hs
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · exact absurd h hw
    · exact absurd h hne
    · exact h

theorem tlsWalk_sound {elf : File} : ∀ (ds : Program) (szs : List Nat) (a : Nat), fits ds szs = true →
    tlsWalk elf a ds szs = true → ∀ (j : Nat) (e : Instr) (ds' : Program), ds.drop j = .instr e :: ds' →
      tlsCallNext ds' = true → relaxedAt elf (a + codeOffset ds szs j) = true
  | [], _, _, _, _, j, e, ds', hd, _ => by simp at hd
  | .label l :: ds, szs, a, hf, hw, j, e, ds', hd, hn => by
    cases j with
    | zero => simp at hd
    | succ j =>
      rw [codeOffset_label]
      exact tlsWalk_sound ds szs a (by simpa [fits] using hf) (by simpa [tlsWalk] using hw) j e ds' (by simpa using hd) hn
  | .align _ _ :: ds, s :: szs, a, hf, hw, j, e, ds', hd, hn => by
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hf
    cases j with
    | zero => simp at hd
    | succ j =>
      rw [codeOffset_align _ _ _ hf.1, ← Nat.add_assoc]
      exact tlsWalk_sound ds szs (a + s) hf.2 (by simpa [tlsWalk] using hw) j e ds' (by simpa using hd) hn
  | .instr _ :: ds, s :: szs, a, hf, hw, j, e, ds', hd, hn => by
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hf
    simp only [tlsWalk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hw
    cases j with
    | zero =>
      simp only [List.drop_zero, List.cons.injEq] at hd
      rw [hd.2, hn] at hw
      rw [codeOffset_zero]
      exact hw.1.resolve_left (by simp)
    | succ j =>
      rw [codeOffset_instr _ _ hf.1, ← Nat.add_assoc]
      exact tlsWalk_sound ds szs (a + s) hf.2 hw.2 j e ds' (by simpa using hd) hn
  | .instr _ :: _, [], _, h, _, _, _, _, _, _ | .align _ _ :: _, [], _, h, _, _, _, _, _, _
  | .byteArray _ :: _, _, _, h, _, _, _, _, _, _ | .word _ _ :: _, _, _, h, _, _, _, _, _, _
  | .nops _ :: _, _, _, h, _, _, _, _, _, _ | .nop _ :: _, _, _, h, _, _, _, _, _, _ => by
    simp [fits] at h

/-- **The relaxed bytes at a placed pair**: at the address of the directive `j` of a checked function that a call of
`__tls_get_addr` follows, wherever the function is placed. -/
theorem relaxed_of_walk {elf : File} (hok : verifyX64Elf spec bs lay = .ok ())
    (hX : lay.structuralOkExt spec X = true)
    (hw : ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).all (fun q => tlsWalk elf q.1.2 q.1.1.2 q.2) = true)
    {i : Nat} (hi : i < spec.codeFns.length) {l : Label} {rest : Program}
    (hh : spec.codeFns[i].2 = .label l :: rest) {j : Nat} {e : Instr} {ds' : Program}
    (hd : spec.codeFns[i].2.drop j = .instr e :: ds') (hn : tlsCallNext ds' = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∀ base, Placed spec.codeFns[i].2 base →
      ∃ b, elf.vaddrToSlice (Host.addrOf (base + j)).toBitVec.toNat 12 = some b ∧ x64RelaxedTlsAt b 0 = true := by
  letI : Host := mkX64HostExt spec lay X hX
  intro base hB
  obtain ⟨k, hP, haddr⟩ := X64ElfLayout.structuralOkExt_addrOf spec lay X hX hi
  obtain rfl := placed_unique hh hP hB
  have h := hX
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlenC, hlenS⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  have hiZ : i < ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).length := by
    simp only [List.length_zip]; omega
  have hwi := List.all_eq_true.mp hw _ (List.getElem_mem hiZ)
  simp only [List.getElem_zip] at hwi
  have hC : lay.codeAddrs.getD i 0 = lay.codeAddrs[i] := by
    simp [List.getD, show i < lay.codeAddrs.length by omega]
  have hS : lay.instrSizes.getD i [] = lay.instrSizes[i] := by
    simp [List.getD, show i < lay.instrSizes.length by omega]
  have hr := tlsWalk_sound _ _ _ (hS ▸ fits_of_verify hok hi) hwi j e ds' hd hn
  have hj : j ≤ spec.codeFns[i].2.length := by
    rcases Nat.lt_or_ge j spec.codeFns[i].2.length with h | h
    · exact Nat.le_of_lt h
    · rw [List.drop_of_length_le h] at hd; cases hd
  rw [haddr j hj, hC, hS]
  unfold relaxedAt at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr.1]
  have h2 := hr.2
  split at h2
  · next b hb => exact ⟨b, hb, h2⟩
  · cases h2

theorem callAt_sound {elf : File} {pc v : Nat} (h : callAt elf pc v = true) :
    ∃ b, elf.vaddrToSlice pc 5 = some b ∧
      decodeX64Instr b 0 pc = .ok (.regular .W64 .W64 (.call (.rel (.int64 (Int64.ofNat v)))), 5) := by
  unfold callAt at h
  split at h
  · cases h
  · next b hb =>
    refine ⟨b, hb, ?_⟩
    split at h
    · next x hx =>
      rw [beq_iff_eq] at h
      rw [hx, h]
    · cases h

theorem entryCallOk_sound {elf : File} {entry caller : Label} {pc : Nat}
    (h : entryCallOk spec elf lay entry caller pc = true) :
    ∃ v, (entry, v) ∈ lay.labelTable spec ∧
      ∃ s ∈ elf.symtab, s.name = caller ∧ s.shndx ≠ SHN_UNDEF ∧ s.info &&& 0xF = STT_FUNC ∧ s.value ≤ pc ∧
        pc + 5 ≤ s.value + s.size ∧ elf.isExecNonWritable pc 5 = true ∧ elf.noRelasInRange pc 5 = true ∧
        ∃ b, elf.vaddrToSlice pc 5 = some b ∧
          decodeX64Instr b 0 pc = .ok (.regular .W64 .W64 (.call (.rel (.int64 (Int64.ofNat v)))), 5) := by
  unfold entryCallOk at h
  split at h
  · cases h
  · next p hp =>
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨s, hs, h1, h2, h3, h4, h5⟩, hx⟩, hr⟩, hc⟩ := h
    have he : p.1 = entry := by simpa using List.find?_some hp
    subst he
    exact ⟨p.2, List.mem_of_find?_eq_some hp, s, hs, h1, h2, h3, h4, h5, hx, hr, callAt_sound hc⟩

/-- The parts of `imageCheck`. -/
theorem imageCheck_sound {elf : File} (h : imageCheck spec elf lay = true) :
    elf.ehdr.eType = ET_DYN ∧ elf.bindsNow = true ∧ (∃ p ∈ elf.phdrs, p.pType = PT_INTERP) ∧
      (∀ i, i < spec.codeFns.length →
        aliasOk elf (lay.codeAddrs.getD i 0) (lay.instrSizes.getD i []).sum = true) ∧
      (∀ t ∈ spec.rodataSecs.zip lay.rodataAddrs, aliasOk elf t.2 t.1.2.length = true) ∧
      (∀ t ∈ spec.relroSecs.zip lay.relroAddrs, aliasOk elf t.2 (t.1.2.map RelroItem.size).sum = true) ∧
      ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).all (fun q => tlsWalk elf q.1.2 q.1.1.2 q.2) = true := by
  simp only [imageCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨by simpa using h1, h2, ?_, fun i hi => List.all_eq_true.mp h4 i (List.mem_range.mpr hi),
    fun t ht => List.all_eq_true.mp h5 t ht, fun t ht => List.all_eq_true.mp h6 t ht, h7⟩
  obtain ⟨p, hp, he⟩ := List.any_eq_true.mp h3
  exact ⟨p, hp, by simpa using he⟩

theorem staticOk_sound {l : Label} {n al : Nat} (h : staticOk spec lay l n al = true) (hn : 0 < n)
    (hX : lay.structuralOkExt spec X = true) :
    ∃ (t : Label × List RelroItem) (v : Nat), (t, v) ∈ spec.dataSecs.zip lay.dataAddrs ∧ t.1 = l ∧
      (t.2.map RelroItem.size).sum = n ∧ v % al = 0 ∧ v + n ≤ 2 ^ 64 ∧
      (@Kraken.Labels.label! (@instLabelsOfHost (mkX64HostExt spec lay X hX)) l).toBitVec.toNat = v := by
  obtain ⟨⟨t, v⟩, ht, h⟩ := List.any_eq_true.mp h
  obtain ⟨hl, hs, ha, hw⟩ := of_decide_eq_true h
  refine ⟨t, v, ht, hl, hs, ha, hw, ?_⟩
  have hsec : x64RelroFlatSec t.1 t.2 v ∈ lay.rawSections spec :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨(t, v), ht, rfl⟩)))))
  letI : Host := mkX64HostExt spec lay X hX
  have hlab := label?_headSec hX (List.mem_append_left X hsec) (rest := _) rfl
  dsimp only at hl hw
  subst hl
  rw [Kraken.Labels.label!_of_label? hlab]
  change (Int64.ofNat v).toBitVec.toNat = v
  rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- An accepted file parses. -/
theorem parse_of_verify (hok : verifyX64Elf spec bs lay = .ok ()) :
    ∃ elf, NativeRustc.Binary.Elf64.parse bs = .ok elf := by
  obtain ⟨elf, hp, -⟩ := verifyBytes_tail (verifyX64Elf_bytes hok)
  exact ⟨elf, hp⟩

end

end W0P02
