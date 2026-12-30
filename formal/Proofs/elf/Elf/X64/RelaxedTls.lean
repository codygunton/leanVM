module

public import Elf.X64.HostExt
public import Elf.X64.TlsDrop

/-!
# The linker's rewrite of a thread-local access in an accepted file

`verifyX64Elf` accepts the 12 bytes of `mov %fs:0, %rax` in place of `leaq S@TLSLD(%rip), %rdi; callq __tls_get_addr@PLT`
at the sites that `X64ElfSpec.relaxedTls` lists. The bytes are not the two instructions. These theorems say what
acceptance gives.

- `verifyX64Elf_relaxed`: at a listed site the file has exactly the linker's 12 bytes, and the program has the pair.
- `structuralOkExt_relaxed`: the host has the pair there, and the directive after it is 12 bytes on.
- `verifyX64Elf_instr`: each instruction of an accepted function matches its bytes, the rewrites undone. No label
  of a thread-local access is left open (`x64Open_tls`); for `S@DTPOFF`: `dtpoff_of_match`, `dtpoff_add_of_match`.
- `x64UndoTls_get`: undoing a rewrite changes no other byte.
- `verifyX64ElfBytes_code`: the whole check of one function.
-/

namespace NativeRustcX64.BinaryBridge

open Kraken NativeRustc.ElfWitness NativeRustcX64 NativeRustc.Binary.X64 NativeRustc.Binary.Elf64

@[expose] public section

/-- The label's address as `verifyX64ElfBytes` reads it: the layout's, or the offset of a thread-local. -/
def x64Lookup (spec : X64ElfSpec) (lay : X64ElfLayout) (elf : File) (l : _root_.Label) : Option Nat :=
  ((lay.labelTable spec).find? (fun p => p.1 == l)).map (·.2) <|>
    if spec.relaxedTls.isEmpty then none else x64TlsOffset elf l

/-- The labels that `verifyX64ElfBytes` leaves open. -/
def x64Open (spec : X64ElfSpec) (l : _root_.Label) : Bool :=
  spec.allowExt l && (spec.relaxedTls.isEmpty || !x64TlsLabel l)

/-- The sites of the function `name` in the list. -/
def x64Sites (spec : X64ElfSpec) (name : String) : List Nat :=
  (spec.relaxedTls.filter (·.1 == name)).map (·.2)

end

public section

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem of_check {ε α β : Type} {c : Prop} [Decidable c] {e : ε} {f : α → Except ε β} {x : Except ε β} {b : β}
    (h : (if c then throw e >>= f else x) = .ok b) : ¬ c ∧ x = .ok b := by
  split at h
  · cases h
  · next hc => exact ⟨hc, h⟩

private theorem forIn_all {ε α : Type} {f : α → PUnit → Except ε (ForInStep PUnit.{1})} {P : α → Prop}
    (hf : ∀ x u r, f x u = .ok r → P x ∧ ∃ v, r = .yield v) :
    ∀ (xs : List α) (u v : PUnit.{1}), forIn xs u f = .ok v → ∀ x ∈ xs, P x
  | [], _, _, _ => by simp
  | x :: xs, u, v, h => by
    simp only [List.forIn_cons] at h
    obtain ⟨r, hx, h⟩ := bind_ok h
    obtain ⟨hp, w, rfl⟩ := hf x u r hx
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hp
    · exact forIn_all hf xs w v h y hy

/-! ## The check of one function -/

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}

/-- **What the check of a function says**: its bytes in the file have the linker's rewrite at each listed site, and with
the rewrites undone they match the function's program. The file is an executable if anything is listed. -/
theorem verifyX64ElfBytes_code (h : verifyX64ElfBytes spec bs lay = .ok ()) :
    ∃ elf, NativeRustc.Binary.Elf64.parse bs = .ok elf ∧
      (spec.relaxedTls ≠ [] → elf.ehdr.eType = ET_EXEC ∨ elf.phdrs.any (·.pType == PT_INTERP) = true) ∧
      ∀ x ∈ (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes, ∃ slice,
        elf.isExecNonWritable x.1.2 (x.2.foldl (· + ·) 0) = true ∧
        elf.noRelasInRange x.1.2 (x.2.foldl (· + ·) 0) = true ∧
        elf.vaddrToSlice x.1.2 (x.2.foldl (· + ·) 0) = some slice ∧
        (∀ j ∈ x64Sites spec x.1.1.1, x64RelaxedAt x.1.1.2 x.2 slice j = true) ∧
        matchX64Program ((x64Sites spec x.1.1.1).foldl (x64UndoTls x.1.1.2 x.2) slice) x.1.2
          ((x64Sites spec x.1.1.1).foldl x64DropTls x.1.1.2) (x64Lookup spec lay elf) (x64Open spec) = .ok x.2 := by
  unfold verifyX64ElfBytes at h
  obtain ⟨elf, hp, h⟩ := bind_ok h
  have h := (of_check (of_check (of_check h).2).2).2
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨he, h⟩ := of_check h
  obtain ⟨_, h, -⟩ := bind_ok h
  refine ⟨elf, hp, fun hne => ?_, forIn_all (fun x u r hx => ?_) _ _ _ h⟩
  · have hem : spec.relaxedTls.isEmpty = false := by
      cases hr : spec.relaxedTls with
      | nil => exact absurd hr hne
      | cons _ _ => rfl
    by_cases h0 : elf.ehdr.eType = ET_EXEC
    · exact .inl h0
    · exact .inr (by simpa [hem, h0] using he)
  · obtain ⟨⟨⟨name, prog⟩, vaddr⟩, szs⟩ := x
    have hx := (of_check hx).2
    obtain ⟨h1, hx⟩ := of_check hx
    obtain ⟨h2, hx⟩ := of_check hx
    split at hx
    · next slice hsl =>
      obtain ⟨h3, hx⟩ := of_check hx
      obtain ⟨dec, hm, hx⟩ := bind_ok hx
      split at hx
      · obtain ⟨_, ht, -⟩ := bind_ok hx; cases ht
      · next hne =>
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
        simp only [pure, Except.pure, Except.ok.injEq] at hx
        refine ⟨⟨slice, by simpa using h1, by simpa using h2, hsl, fun j hj => ?_, by rw [hne] at hm; exact hm⟩, _, hx.symm⟩
        have h3 : ((spec.relaxedTls.filter (·.1 == name)).map (·.2)).all (x64RelaxedAt prog szs slice) = true := by
          cases hb : ((spec.relaxedTls.filter (·.1 == name)).map (·.2)).all (x64RelaxedAt prog szs slice) with
          | true => rfl
          | false => exact absurd (by rw [hb]; rfl) h3
        exact List.all_eq_true.mp h3 j hj
    · obtain ⟨_, ht, -⟩ := bind_ok hx; cases ht

/-- `verifyX64ElfBytes_code` for function `i` of the specification. -/
theorem verifyX64Elf_code (hok : verifyX64Elf spec bs lay = .ok ()) :
    ∃ elf, NativeRustc.Binary.Elf64.parse bs = .ok elf ∧
      (spec.relaxedTls ≠ [] → elf.ehdr.eType = ET_EXEC ∨ elf.phdrs.any (·.pType == PT_INTERP) = true) ∧
      ∀ i (hi : i < spec.codeFns.length), ∃ slice,
        elf.noRelasInRange (lay.codeAddrs.getD i 0) ((lay.instrSizes.getD i []).foldl (· + ·) 0) = true ∧
        elf.vaddrToSlice (lay.codeAddrs.getD i 0) ((lay.instrSizes.getD i []).foldl (· + ·) 0) = some slice ∧
        (∀ j ∈ x64Sites spec spec.codeFns[i].1,
          x64RelaxedAt spec.codeFns[i].2 (lay.instrSizes.getD i []) slice j = true) ∧
        matchX64Program ((x64Sites spec spec.codeFns[i].1).foldl
            (x64UndoTls spec.codeFns[i].2 (lay.instrSizes.getD i [])) slice) (lay.codeAddrs.getD i 0)
          ((x64Sites spec spec.codeFns[i].1).foldl x64DropTls spec.codeFns[i].2) (x64Lookup spec lay elf) (x64Open spec) = .ok (lay.instrSizes.getD i []) := by
  have hst := verifyX64Elf_structuralOk hok
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨⟨⟨⟨⟨hC, hS⟩, _⟩, _⟩, _⟩, _⟩ := hst
  obtain ⟨elf, hp, he, h⟩ := verifyX64ElfBytes_code (verifyX64Elf_bytes hok)
  refine ⟨elf, hp, he, fun i hi => ?_⟩
  have hiZ : i < ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).length := by simp [hC, hS, hi]
  obtain ⟨slice, -, h2, h3, h4, h5⟩ := h _ (List.getElem_mem hiZ)
  simp only [List.getElem_zip] at h2 h3 h4 h5
  rw [show lay.codeAddrs.getD i 0 = lay.codeAddrs[i] by simp [List.getD, show i < lay.codeAddrs.length by omega],
    show lay.instrSizes.getD i [] = lay.instrSizes[i] by simp [List.getD, show i < lay.instrSizes.length by omega]]
  exact ⟨slice, h2, h3, h4, h5⟩

theorem mem_x64Sites {name : String} {j : Nat} (h : (name, j) ∈ spec.relaxedTls) : j ∈ x64Sites spec name :=
  List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩

/-- **At a listed site an accepted file has exactly the linker's 12 bytes**, and the program has the pair there. -/
theorem verifyX64Elf_relaxed (hok : verifyX64Elf spec bs lay = .ok ()) {i : Nat} (hi : i < spec.codeFns.length) {j : Nat}
    (hj : (spec.codeFns[i].1, j) ∈ spec.relaxedTls) :
    ∃ elf slice, NativeRustc.Binary.Elf64.parse bs = .ok elf ∧
      elf.vaddrToSlice (lay.codeAddrs.getD i 0) ((lay.instrSizes.getD i []).foldl (· + ·) 0) = some slice ∧
      x64TlsPairAt spec.codeFns[i].2 j = true ∧
      ∀ k < 12, readU8 slice (x64DirOff spec.codeFns[i].2 (lay.instrSizes.getD i []) j + k) = x64RelaxedTls[k]? := by
  obtain ⟨elf, hp, -, h⟩ := verifyX64Elf_code hok
  obtain ⟨slice, -, hs, hr, -⟩ := h i hi
  have h := hr j (mem_x64Sites hj)
  simp only [x64RelaxedAt, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact ⟨elf, slice, hp, hs, h.1.1.1, h.2⟩

/-! ## Each instruction -/

private theorem dirOff_succ (d : Directive) (ds : _root_.Program) (n : Nat) (szs t : List Nat)
    (h : instrSizeList (d :: ds) szs = n :: instrSizeList ds t) (j : Nat) :
    x64DirOff (d :: ds) szs (j + 1) = (if sizedByLayout d then n else 0) + x64DirOff ds t j := by
  simp [x64DirOff, h]

private theorem sizeList_unsized (d : Directive) (hd : sizedByLayout d = false) (ds : _root_.Program) (t : List Nat) :
    instrSizeList (d :: ds) t = 1 :: instrSizeList ds t := by
  cases t <;> simp [instrSizeList, hd]

private theorem sizeList_sized (d : Directive) (hd : sizedByLayout d = true) (ds : _root_.Program) {s : Nat}
    (hs : s ≠ 0) (t : List Nat) : instrSizeList (d :: ds) (s :: t) = s :: instrSizeList ds t := by
  simp only [instrSizeList, hd, ite_true, List.cons.injEq, and_true]
  omega

/-- A directive of code: no data. -/
private def IsCode : Directive → Prop
  | .label _ | .instr _ | .align _ _ => True
  | _ => False

private theorem matchGo_instr (bytes : ByteArray) (vaddr : Nat) (lk : _root_.Label → Option Nat) (ae : _root_.Label → Bool) :
    ∀ (ds : _root_.Program) (off idx : Nat) (acc res : List Nat),
      matchX64Program.go bytes vaddr lk ae off idx acc ds = .ok res →
      ∃ tail, res = acc.reverse ++ tail ∧ (∀ d ∈ ds, IsCode d) ∧ ∀ (j : Nat) (e : Instr),
        ds[j]? = some (Directive.instr e : _root_.Directive) → ∃ dec len,
          decodeX64Instr bytes (off + x64DirOff ds tail j) (vaddr + (off + x64DirOff ds tail j)) = .ok (dec, len) ∧
          x64InstrMatches e dec (vaddr + (off + x64DirOff ds tail j)) (vaddr + (off + x64DirOff ds tail j) + len) lk ae =
            true ∧ (instrSizeList ds tail)[j]? = some len
  | [], off, idx, acc, res, h => by
    rw [matchX64Program.go.eq_def] at h
    simp only at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨[], by simp [h], by simp, fun j e hj => by simp at hj⟩
    · cases h
  | d :: ds, off, idx, acc, res, h => by
    rw [matchX64Program.go.eq_def] at h
    simp only at h
    split at h
    · next heq => cases heq
    · next l ds' heq =>
      cases heq
      obtain ⟨tail, hres, hc, hq⟩ := matchGo_instr bytes vaddr lk ae ds off (idx + 1) acc res h
      refine ⟨tail, hres, List.forall_mem_cons.mpr ⟨trivial, hc⟩, fun j e hj => ?_⟩
      cases j with
      | zero => simp at hj
      | succ j =>
        have hs := sizeList_unsized (.label l) rfl ds tail
        rw [dirOff_succ _ _ _ _ _ hs, hs]
        simpa [sizedByLayout] using hq j e (by simpa using hj)
    · next a ds' heq =>
      cases heq
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · next hp =>
          obtain ⟨tail, hres, hc, hq⟩ := matchGo_instr bytes vaddr lk ae ds _ (idx + 1) _ res h
          generalize (a - (vaddr + off) % a) % a = z at hp hres hq
          have hz : z ≠ 0 := fun h0 => hp (by simp [h0])
          refine ⟨z :: tail, by simp [hres], List.forall_mem_cons.mpr ⟨trivial, hc⟩, fun j e hj => ?_⟩
          have hs := sizeList_sized (.align a (some 0x90)) rfl ds hz tail
          cases j with
          | zero => simp at hj
          | succ j =>
            rw [dirOff_succ _ _ _ _ _ hs, hs]
            simpa [sizedByLayout, Nat.add_assoc] using hq j e (by simpa using hj)
    · next e ds' heq =>
      cases heq
      obtain ⟨⟨dec, len⟩, hdec, h⟩ := bind_ok h
      simp only at h
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · next hl =>
        split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · next hm =>
          obtain ⟨tail, hres, hc, hq⟩ := matchGo_instr bytes vaddr lk ae ds (off + len) (idx + 1) (len :: acc) res h
          have hz : len ≠ 0 := fun h0 => hl (by simp [h0])
          refine ⟨len :: tail, by simp [hres], List.forall_mem_cons.mpr ⟨trivial, hc⟩, fun j e' hj => ?_⟩
          have hs := sizeList_sized (.instr e) rfl ds hz tail
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Directive.instr.injEq] at hj
            subst hj
            exact ⟨dec, len, by simpa [x64DirOff] using hdec, by simpa [x64DirOff] using hm, by rw [hs]; rfl⟩
          | succ j =>
            rw [dirOff_succ _ _ _ _ _ hs, hs]
            simpa [sizedByLayout, Nat.add_assoc] using hq j e' (by simpa using hj)
    · cases h

private theorem match_instr {bytes : ByteArray} {vaddr : Nat} {prog : _root_.Program} {lk : _root_.Label → Option Nat}
    {ae : _root_.Label → Bool} {szs : List Nat} (h : matchX64Program bytes vaddr prog lk ae = .ok szs) :
    (∀ d ∈ prog, IsCode d) ∧ ∀ (j : Nat) (e : Instr), prog[j]? = some (Directive.instr e : _root_.Directive) →
      ∃ dec len, decodeX64Instr bytes (x64DirOff prog szs j) (vaddr + x64DirOff prog szs j) = .ok (dec, len) ∧
        x64InstrMatches e dec (vaddr + x64DirOff prog szs j) (vaddr + x64DirOff prog szs j + len) lk ae = true ∧
        (instrSizeList prog szs)[j]? = some len := by
  obtain ⟨tail, hres, hc, hq⟩ := matchGo_instr bytes vaddr lk ae prog 0 0 [] szs h
  simp only [List.reverse_nil, List.nil_append] at hres
  subst hres
  exact ⟨hc, fun j e hj => by simpa using hq j e hj⟩

/-! ### The program without the pairs' labels -/

private theorem dirOff_map (F : _root_.Program) (szs : List Nat) (j : Nat) : x64DirOff F szs j =
    ((List.zipWith (fun b n => if b = true then n else 0) (F.map sizedByLayout) (instrSizeList F szs)).take j).sum := by
  simp [x64DirOff, List.map_take, List.zip, List.map_zipWith, List.zipWith_map_left]

private theorem alike_dirOff {F G : _root_.Program} (h : Alike F G) (szs : List Nat) (j : Nat) :
    x64DirOff G szs j = x64DirOff F szs j := by
  rw [dirOff_map, dirOff_map, h.sized, sizeList_congr F G szs h.sized]

private theorem alike_isCode {F G : _root_.Program} (h : Alike F G) (hG : ∀ d ∈ G, IsCode d) : ∀ d ∈ F, IsCode d := by
  intro d hd
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
  have hj' : j < G.length := by rw [h.1]; exact hj
  rcases h.2 j _ (List.getElem?_eq_getElem hj') with e | ⟨e, e', e1, -, -⟩
  · rw [List.getElem?_eq_getElem hj, Option.some.injEq] at e
    rw [e]
    exact hG _ (List.getElem_mem hj')
  · rw [List.getElem?_eq_getElem hj, Option.some.injEq] at e1
    rw [e1]
    trivial

/-- **Each instruction of an accepted function outside the listed pairs matches its bytes**, the rewrites undone, under
the file's own thread-local offsets. -/
theorem verifyX64Elf_instr (hok : verifyX64Elf spec bs lay = .ok ()) : ∃ elf,
    NativeRustc.Binary.Elf64.parse bs = .ok elf ∧ ∀ i (hi : i < spec.codeFns.length), ∃ slice,
      elf.vaddrToSlice (lay.codeAddrs.getD i 0) ((lay.instrSizes.getD i []).foldl (· + ·) 0) = some slice ∧
      ∀ (j : Nat) (e : Instr), spec.codeFns[i].2[j]? = some (Directive.instr e : _root_.Directive) →
        (∀ i' ∈ x64Sites spec spec.codeFns[i].1, j ≠ i' ∧ j ≠ i' + 1) →
        let off := x64DirOff spec.codeFns[i].2 (lay.instrSizes.getD i []) j
        let pc := lay.codeAddrs.getD i 0 + off
        ∃ dec len, decodeX64Instr ((x64Sites spec spec.codeFns[i].1).foldl
            (x64UndoTls spec.codeFns[i].2 (lay.instrSizes.getD i [])) slice) off pc = .ok (dec, len) ∧
          x64InstrMatches e dec pc (pc + len) (x64Lookup spec lay elf) (x64Open spec) = true := by
  obtain ⟨elf, hp, -, h⟩ := verifyX64Elf_code hok
  refine ⟨elf, hp, fun i hi => ?_⟩
  obtain ⟨slice, -, hs, hr, hm⟩ := h i hi
  refine ⟨slice, hs, fun j e hj hn => ?_⟩
  have ha := Alike.sites hr
  obtain ⟨dec, len, h1, h2, -⟩ := (match_instr hm).2 j e ((drop_get _ _ hn).trans hj)
  rw [alike_dirOff ha] at h1 h2
  exact ⟨dec, len, h1, h2⟩

/-! ## The operands `S@DTPOFF` -/

/-- **With a site listed, no label of a thread-local access is open**, at any place. -/
theorem x64Open_tls (hne : spec.relaxedTls ≠ []) {l : _root_.Label} (hl : x64TlsLabel l = true) : x64Open spec l = false := by
  cases hr : spec.relaxedTls with
  | nil => exact absurd hr hne
  | cons _ _ => simp [x64Open, hr, hl]

/-- With a site listed, a label `S@DTPOFF` is never open. -/
theorem x64Open_dtpoff (hne : spec.relaxedTls ≠ []) {l : _root_.Label} (hl : l.endsWith "@DTPOFF" = true) :
    x64Open spec l = false := by
  exact x64Open_tls hne (by simp [x64TlsLabel, hl])

/-- An operand `S@DTPOFF` that matches has the label's value. -/
theorem dtpoff_of_match {pc np : Nat} {lk : _root_.Label → Option Nat} {ae : _root_.Label → Bool} {l : _root_.Label}
    {d : Int64} (hl : ae l = false) (h : constMatches .W64 pc np lk ae (.label l) (.int64 d) = true) :
    ∃ v, lk l = some v ∧ d = Int64.ofNat v := by
  cases hv : lk l with
  | none => simp [constMatches, evalX64Const, x64ConstIsExternal, hv, hl] at h
  | some v =>
    simp [constMatches, evalX64Const, hv] at h
    exact ⟨v, rfl, h.symm⟩

/-- An operand `S@DTPOFF + a` that matches has the label's value plus `a`. -/
theorem dtpoff_add_of_match {pc np : Nat} {lk : _root_.Label → Option Nat} {ae : _root_.Label → Bool} {l : _root_.Label}
    {a d : Int64} (hl : ae l = false) (h : constMatches .W64 pc np lk ae (.add (.label l) (.int64 a)) (.int64 d) = true) :
    ∃ v, lk l = some v ∧ d = Int64.ofNat v + a := by
  cases hv : lk l with
  | none => simp [constMatches, evalX64Const, x64ConstIsExternal, hv, hl] at h
  | some v =>
    simp [constMatches, evalX64Const, hv] at h
    exact ⟨v, rfl, h.symm⟩

/-! ## The host -/

private theorem sizeList_cons (d : Directive) (ds : _root_.Program) (szs : List Nat) :
    ∃ n t, instrSizeList (d :: ds) szs = n :: instrSizeList ds t ∧ 1 ≤ n := by
  cases szs with
  | nil => exact ⟨1, [], rfl, Nat.le_refl 1⟩
  | cons s t =>
    simp only [instrSizeList]
    split
    · exact ⟨_, t, rfl, Nat.le_max_left _ _⟩
    · exact ⟨1, s :: t, rfl, Nat.le_refl 1⟩

private theorem dirOff_eq : ∀ (F : _root_.Program) (szs : List Nat), (∀ d ∈ F, IsCode d) → ∀ j,
    codeOffset F szs j = x64DirOff F szs j
  | [], szs, _, j => by simp [codeOffset, x64DirOff]
  | _ :: _, szs, _, 0 => by simp [codeOffset, x64DirOff]
  | d :: F, szs, h, j + 1 => by
    obtain ⟨hd, hF⟩ := List.forall_mem_cons.mp h
    obtain ⟨n, t, he, hn⟩ := sizeList_cons d F szs
    have ih := dirOff_eq F t hF j
    rw [dirOff_succ _ _ _ _ _ he, ← ih]
    have hb : directiveBytes d n = if sizedByLayout d then n else 0 := by
      cases d <;> simp_all [IsCode, directiveBytes, sizedByLayout] <;> omega
    simp [codeOffset, he, hb]

private theorem codeOffset_succ' (F : _root_.Program) (szs : List Nat) {j n : Nat} {e : Instr}
    (hj : F[j]? = some (Directive.instr e : _root_.Directive)) (hn : (instrSizeList F szs)[j]? = some n) (h1 : 1 ≤ n) :
    codeOffset F szs (j + 1) = codeOffset F szs j + n := by
  unfold codeOffset
  rw [List.take_add_one, List.sum_append, List.getElem?_zipWith, hj, hn]
  simp [directiveBytes, Nat.max_eq_right h1]

/-- **The host has the pair at a listed site**, at the address of the linker's bytes, and the directive after it is 12
bytes on. -/
theorem structuralOkExt_relaxed (hok : verifyX64Elf spec bs lay = .ok ()) (hX : lay.structuralOkExt spec X = true)
    {i : Nat} (hi : i < spec.codeFns.length) {j : Nat} (hj : (spec.codeFns[i].1, j) ∈ spec.relaxedTls) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ k, Placed spec.codeFns[i].2 k ∧ x64TlsPairAt spec.codeFns[i].2 j = true ∧
      Host.addrOf (k + j) =
        Int64.ofNat (lay.codeAddrs.getD i 0 + x64DirOff spec.codeFns[i].2 (lay.instrSizes.getD i []) j) ∧
      Host.addrOf (k + j + 2) = Host.addrOf (k + j) + 12 := by
  letI : Host := mkX64HostExt spec lay X hX
  obtain ⟨elf, -, -, h⟩ := verifyX64Elf_code hok
  obtain ⟨slice, -, -, hr, hm⟩ := h i hi
  have hal := Alike.sites hr
  have hr := hr j (mem_x64Sites hj)
  simp only [x64RelaxedAt, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨⟨hp, h7⟩, h5⟩, -⟩ := hr
  obtain ⟨ld, -, h1, h2⟩ := x64TlsPairAt_pair hp
  obtain ⟨k, hP, ha⟩ := (X64ElfLayout.structuralOkExt_layout hX).1 i hi
  have hl : j + 1 < spec.codeFns[i].2.length := (List.getElem?_eq_some_iff.mp h2).1
  have e1 := codeOffset_succ' _ _ h1 h7 (by decide)
  have e2 := codeOffset_succ' _ _ h2 h5 (by decide)
  have he := dirOff_eq spec.codeFns[i].2 (lay.instrSizes.getD i []) (alike_isCode hal (match_instr hm).1) j
  refine ⟨k, hP, hp, by rw [ha j (by omega), he], ?_⟩
  rw [Nat.add_assoc, ha (j + 2) (by omega), ha j (by omega), show j + 2 = j + 1 + 1 from rfl, e2, e1]
  apply Int64.toBitVec_inj.mp
  change BitVec.ofNat 64 _ = BitVec.ofNat 64 _ + BitVec.ofNat 64 12
  rw [← BitVec.ofNat_add]
  congr 1

/-! ## Undoing a rewrite -/

private theorem readU8_set (b : ByteArray) {p q : Nat} (v : UInt8) (h : p ≠ q) :
    readU8 (b.set! p v) q = readU8 b q := by
  have e : ∀ b : ByteArray, readU8 b q = b.data[q]? := fun b => by
    unfold readU8
    by_cases hq : q < b.size
    · rw [dite_eq_left hq, Array.getElem?_eq_getElem hq]
      rfl
    · rw [dite_eq_right hq, Array.getElem?_eq_none (Nat.le_of_not_lt hq)]
  rw [e, e]
  change (b.data.set! p v)[q]? = _
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne h]

/-- **Undoing a rewrite changes no byte but the 12 of its site.** -/
theorem x64UndoTls_get (prog : _root_.Program) (szs : List Nat) (b : ByteArray) (i : Nat) {q : Nat}
    (h : ¬ (x64DirOff prog szs i ≤ q ∧ q < x64DirOff prog szs i + 12)) :
    readU8 (x64UndoTls prog szs b i) q = readU8 b q := by
  have key : ∀ (l : List Nat) (b : ByteArray), (∀ k ∈ l, k < 12) →
      readU8 (l.foldl (fun b k => b.set! (x64DirOff prog szs i + k) (x64KeptTls.getD k 0)) b) q = readU8 b q := by
    intro l
    induction l with
    | nil => exact fun _ _ => rfl
    | cons k l ih =>
      intro b hl
      obtain ⟨hk, hl⟩ := List.forall_mem_cons.mp hl
      exact (ih _ hl).trans (readU8_set _ _ (by omega))
  exact key _ b fun k hk => List.mem_range.mp hk

end

end NativeRustcX64.BinaryBridge
