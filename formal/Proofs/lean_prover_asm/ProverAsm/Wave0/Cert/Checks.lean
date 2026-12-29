import ProverAsm.Wave0.Cert.Loops
import ProverAsm.Wave0.Cert.Fold

/-!
# The checker's other checks

One theorem for each: the read-only tables (`rodata_of`), the thread-locals (`tls_of`), the relocated tables' place
(`relroPlace_of`), the relative words' range (`low31_of`), the statics' alignment (`dataAlign_of`), the statics' external
words (`static_of`), the header (`header_of`), the first byte (`base_of`), the external edges (`ext_of`), the loader's
slots (`got_of`) and the linkage stub (`plt_of`).
-/

namespace Wave0.Cert

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

#reader_copy x64PhdrTypeVaMemAlign
#reader_copy parseDynEntriesAux
#reader_copy scanRipJmpsAux

namespace P
export R.NativeRustcX64.BinaryBridge (x64PhdrTypeVaMemAlign x64PhdrTypeVaMemAlign_eq)
export R.NativeRustc.Binary.Elf64 (parseDynEntriesAux parseDynEntriesAux_eq scanRipJmpsAux scanRipJmpsAux_eq)
end P

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {bs : ByteArray} {elf : File} {t : NatTree} {n B : Nat}

/-! ## The read-only tables -/

/-- An alignment that divides the page and the address. -/
def alignedK (al a : Nat) : Bool := Nat.blt 0 al && Nat.beq (4096 % al) 0 && Nat.beq (a % al) 0

/-- The `k` bytes from `a` are off every program header that no strict read-only table may touch. -/
def offForbidden (ph : List Phdr) (a k : Nat) : Bool :=
  ph.all fun p => !x64RoForbidden p || x64RangesApart a k p.pVaddr p.pMemsz

theorem rodata_of (hp : NativeRustc.Binary.Elf64.parse bs = .ok elf) (h : Img elf t n B) (hB : B < 2 ^ 64)
    (hf : lay.rodataFold = true) (hro : ∀ x ∈ spec.rodataSecs.zip lay.rodataAddrs,
      roPart elf.phdrs t n B x.2 x.1.2 = true ∧ alignedK (spec.rodataAlign x.1.1) x.2 = true ∧
        offForbidden elf.phdrs x.2 x.1.2.length = true) : x64RodataCheck spec bs lay = .ok () := by
  have hok : x64RodataOk spec elf lay = true := by
    unfold x64RodataOk
    dsimp only
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hro x hx
    obtain ⟨⟨f, hfl, g1, g2, g3⟩, h4, ⟨s, hs, hb⟩, h5, h6⟩ := roPart_facts h h1
    simp only [alignedK, Bool.and_eq_true, Nat.blt_eq] at h2
    obtain ⟨⟨a1, a2⟩, a3⟩ := h2
    unfold x64RodataTableOk
    have e1 : x64SliceIs elf x.2 x.1.2 = true := by
      unfold x64SliceIs
      rw [hs]
      simpa using hb
    have e2 : x64FlagsRo elf x.2 x.1.2.length spec.rodataStrict = true := by
      unfold x64FlagsRo
      rw [hfl]
      simp only [g1, g2, g3, Bool.or_true, Bool.and_self]
    have e3 : (spec.rodataSecs.zip lay.rodataAddrs).all (fun t => x64BytesAgree x.2 x.1.2 t.2 t.1.2) = true := by
      rw [List.all_eq_true]
      exact fun y hy => agree h6 (roPart_facts h (hro y hy).1).2.2.2.2
    have e4 : x64Tiled (lay.rodataSections spec) x.2 x.1.2.length = true := by
      unfold X64ElfLayout.rodataSections
      rw [hf, ite_eq_left rfl]
      exact tiled hx
    unfold offForbidden at h3
    simp only [decide_eq_true a1, e1, h4, e2, e3, h3, e4, decide_eq_true (Nat.lt_of_le_of_lt h5 hB), Bool.or_true, Bool.and_true,
      Bool.true_and, Bool.and_eq_true, beq_iff_eq]
    exact ⟨Nat.eq_of_beq_eq_true a2, Nat.eq_of_beq_eq_true a3⟩
  unfold x64RodataCheck
  rw [hp]
  dsimp only
  rw [ite_eq_left hok]

/-! ## The thread-locals -/

/-- The `PT_TLS` headers: address, size, alignment. -/
noncomputable def tlsAt (r : Rd) (f : File) (i : Nat) : Option (Nat × Nat × Nat) :=
  match P.x64PhdrTypeVaMemAlign r f i with
  | some (t, va, msz, al) => if t == PT_TLS then some (va, msz, al) else none
  | none => none

noncomputable def tlsSegK (r : Rd) (f : File) : List (Nat × Nat × Nat) :=
  (List.range f.ehdr.ePhnum).filterMap (tlsAt r f)

theorem filterMap_to {α β : Type} {f g : α → Option β} (h : ∀ x, f x = g x) (l : List α) :
    l.filterMap f = l.filterMap g := by rw [funext h]

/-- `x64DtpoffWindowsAux` on the symbols' keys. -/
def windowsK (ks : List SymK) (memsz al : Nat) : List String → Option (List (String × Nat))
  | [] => some []
  | s :: ss =>
    match tlsK ks (labelKey s), windowsK ks memsz al ss with
    | some v, some rest => if v ≤ memsz then
        some ((x64DtpoffLabel s, ((x64TlsTpoff v memsz al) % (2 ^ 64 : Int)).toNat) :: rest) else none
    | _, _ => none

theorem windows_eq {ks : List SymK} (hp : NativeRustc.Binary.Elf64.parse bs = .ok elf) (hk : elf.symtab.map symK = ks)
    {memsz al : Nat} : ∀ {ss : List String} {ws : List (String × Nat)}, windowsK ks memsz al ss = some ws →
      x64DtpoffWindowsAux bs memsz al ss = .ok ws
  | [], _, h => by cases h; rfl
  | s :: ss, ws, h => by
    unfold windowsK at h
    split at h
    · rename_i v rest hv hr
      split at h
      · rename_i hle
        cases h
        unfold x64DtpoffWindowsAux
        rw [tlsValue_key hp hk s hv]
        dsimp only
        rw [ite_eq_left hle, windows_eq hp hk hr]
      · cases h
    · cases h

/-- The dynamic section's entries, on the reader. -/
theorem dyn_of (h : Img elf t n B) {p : Phdr} {es : List (UInt64 × UInt64)}
    (h1 : elf.phdrs.find? (·.pType == PT_DYNAMIC) = some p)
    (h2 : P.parseDynEntriesAux (win t 0 n) p.pOffset (p.pFilesz / 16) 0 [] = .ok es) : elf.dynEntries = some es := by
  unfold File.dynEntries
  rw [h1]
  dsimp only
  rw [h.bytes, P.parseDynEntriesAux_eq, img_rd, h2]

/-- The test of the segment `(va, memsz, al)` with the dynamic entries `es`. -/
def tlsOkK (elf : File) (es : List (UInt64 × UInt64)) (va memsz al : Nat) : Bool :=
  (es.any fun e => e.1 == DT_FLAGS_1 && (e.2 &&& DF_1_PIE) != 0) &&
    (decide (al ≤ 1) || al &&& (al - 1) == 0) && (decide (al ≤ 1) || va % al == 0) &&
    (match x64TlsFilesz elf with
      | some fsz => decide (fsz ≤ memsz)
      | none => false) && decide (x64TlsAlignUp memsz al < 2 ^ 31)

theorem tls_of {ks : List SymK} (hb : bs = img t n) (hp : NativeRustc.Binary.Elf64.parse bs = .ok elf) (h : Img elf t n B)
    (hk : elf.symtab.map symK = ks) {es : List (UInt64 × UInt64)} (hes : elf.dynEntries = some es)
    (hne : spec.tlsSyms.isEmpty = false) {va memsz al : Nat} (hs : tlsSegK (win t 0 n) elf = [(va, memsz, al)])
    (ho : tlsOkK elf es va memsz al = true) {ws : List (String × Nat)} (hw : windowsK ks memsz al spec.tlsSyms = some ws)
    (hl : (lay.dtpoffAddrs == ws) = true) : x64TlsLayoutCheck spec bs lay = .ok () := by
  have h1 : x64TlsSegment bs = some (va, memsz, al) := by
    unfold x64TlsSegment
    rw [hp]
    dsimp only
    rw [filterMap_to (g := tlsAt (win t 0 n) elf)]
    · change (match tlsSegK (win t 0 n) elf with
        | [s] => some s
        | _ => none) = _
      rw [hs]
    intro i
    unfold tlsAt
    rw [hb, P.x64PhdrTypeVaMemAlign_eq, img_rd]
    cases P.x64PhdrTypeVaMemAlign (win t 0 n) elf i with
    | none => rfl
    | some v => rfl
  have h2 : x64TlsSupported bs va memsz al = true := by
    unfold x64TlsSupported
    rw [hp]
    dsimp only
    unfold tlsOkK at ho
    simp only [Bool.and_eq_true] at ho ⊢
    obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := ho
    refine ⟨⟨⟨⟨?_, a2⟩, a3⟩, a4⟩, a5⟩
    unfold x64IsExecutable
    rw [h.dyn, hes, Bool.or_eq_true]
    exact .inr a1
  unfold x64TlsLayoutCheck x64DtpoffWindows
  simp only [hne, h1, h2, windows_eq hp hk hw, hl, Bool.false_eq_true, ite_false, ite_true]

/-! ## The checks of the layout alone -/

theorem relroPlace_of (h : ∀ x ∈ spec.relroSecs.zip lay.relroAddrs, 0 < x.2 ∧
    alignedK (spec.rodataAlign x.1.1) x.2 = true ∧ x.2 + sizeOf x.1.2 < 2 ^ 31) : x64RelroPlaceCheck spec lay = .ok () := by
  unfold x64RelroPlaceCheck
  rw [show ((spec.relroSecs.zip lay.relroAddrs).find? fun t =>
      !x64RelroPlaceTableOk spec t.1.1 (t.1.2.map RelroItem.size).sum t.2) = none from ?_]
  rw [List.find?_eq_none]
  intro x hx
  obtain ⟨h1, h2, h3⟩ := h x hx
  simp only [alignedK, Bool.and_eq_true, Nat.blt_eq] at h2
  unfold sizeOf at h3
  have h4 : x.2 + (x.1.2.map RelroItem.size).sum < 2 ^ 64 := Nat.lt_of_lt_of_le h3 (by decide)
  simp only [x64RelroPlaceTableOk, decide_eq_true h1, decide_eq_true h2.1.1, decide_eq_true h4, Bool.true_and, Bool.and_true,
    Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq]
  exact ⟨Nat.eq_of_beq_eq_true h2.1.2, Nat.eq_of_beq_eq_true h2.2⟩

/-- The items of the three lists at one index. -/
theorem zip3_mem {α β γ : Type} {as : List α} {bs : List β} {cs : List γ} (h1 : bs.length = as.length)
    (h2 : cs.length = as.length) (d : α) (e : β) (f : γ) {i : Nat} (hi : i < as.length) :
    ((as.getD i d, bs.getD i e), cs.getD i f) ∈ (as.zip bs).zip cs := by
  have hb : i < bs.length := by omega
  have hc : i < cs.length := by omega
  apply List.mem_of_getElem? (i := i)
  rw [List.getElem?_zip_eq_some]
  refine ⟨List.getElem?_zip_eq_some.mpr ⟨?_, ?_⟩, ?_⟩ <;>
    simp [List.getD_eq_getElem?_getD, *]

theorem low31_of (h1 : lay.codeAddrs.length = spec.codeFns.length) (h2 : lay.instrSizes.length = spec.codeFns.length)
    (hc : ∀ x ∈ (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes, x.1.2 + x.2.sum < 2 ^ 31)
    (hro : ∀ x ∈ spec.rodataSecs.zip lay.rodataAddrs, x.2 + x.1.2.length < 2 ^ 31)
    (hrel : ∀ x ∈ spec.relroSecs.zip lay.relroAddrs, x.2 + sizeOf x.1.2 < 2 ^ 31) : x64Low31Check spec lay = .ok () := by
  unfold x64Low31Check
  split
  · rfl
  rw [show ((x64Low31Sections spec lay).find? fun t => !decide (t.2.1 + t.2.2 < 2 ^ 31)) = none from ?_]
  rw [List.find?_eq_none]
  intro x hx
  have key : x.2.1 + x.2.2 < 2 ^ 31 := by
    unfold x64Low31Sections at hx
    simp only [List.mem_append, List.mem_map, List.mem_range] at hx
    rcases hx with (⟨i, hi, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
    · have := hc _ (zip3_mem h1 h2 ("", []) 0 [] hi)
      dsimp only at this ⊢
      rw [foldl_sum]
      exact this
    · exact hro y hy
    · exact hrel y hy
  rw [decide_eq_true key]
  decide

theorem dataAlign_of (h : ((spec.dataSecs.zip lay.dataAddrs).all fun x => Nat.blt 0 x.2 &&
    alignedK (spec.dataAlign x.1.1) x.2) = true) : x64DataAlignCheck spec lay = .ok () := by
  unfold x64DataAlignCheck
  rw [show ((spec.dataSecs.zip lay.dataAddrs).find? fun t => !(decide (0 < t.2) && decide (0 < spec.dataAlign t.1.1) &&
      4096 % spec.dataAlign t.1.1 == 0 && t.2 % spec.dataAlign t.1.1 == 0)) = none from ?_]
  rw [List.find?_eq_none]
  intro x hx
  have := List.all_eq_true.mp h x hx
  simp only [alignedK, Bool.and_eq_true, Nat.blt_eq] at this
  obtain ⟨a1, ⟨a2, a3⟩, a4⟩ := this
  simp only [decide_eq_true a1, decide_eq_true a2, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true,
    beq_iff_eq]
  exact ⟨Nat.eq_of_beq_eq_true a3, Nat.eq_of_beq_eq_true a4⟩

/-! ## The header -/

/-- `File.loadSegmentsDisjoint`, on the program headers and the file's size. -/
def disjointK (ph : List Phdr) (n : Nat) (page : Nat := PAGE_SIZE) : Bool :=
  let loads := ph.filter fun p => p.pType == PT_LOAD
  let boundsOk := loads.all fun p =>
    decide (p.pMemsz > 0) &&
    decide (p.pFilesz ≤ p.pMemsz) &&
    decide (p.pOffset + p.pFilesz ≤ n) &&
    decide (p.pVaddr % page == p.pOffset % page) &&
    decide (pageAlignUp (p.pVaddr + p.pMemsz) page < 2 ^ 64)
  let pairOk := (List.range loads.length).all fun i =>
    (List.range loads.length).all fun j =>
      if i == j then true
      else match loads[i]?, loads[j]? with
        | some p1, some p2 =>
          let s1 := pageAlignDown p1.pVaddr page
          let e1 := pageAlignUp (p1.pVaddr + p1.pMemsz) page
          let s2 := pageAlignDown p2.pVaddr page
          let e2 := pageAlignUp (p2.pVaddr + p2.pMemsz) page
          decide (e1 ≤ s2 ∨ e2 ≤ s1)
        | _, _ => true
  boundsOk && pairOk

theorem disjoint_eq (h : Img elf t n B) (hd : disjointK elf.phdrs n = true) : elf.loadSegmentsDisjoint = true := by
  have e : elf.loadSegmentsDisjoint = disjointK elf.phdrs elf.bytes.size := rfl
  rw [e, h.bytes, img_size]
  exact hd

theorem header_of (h : Img elf t n B) (h1 : (elf.ehdr.eMachine == EM_X86_64) = true) (h2 : disjointK elf.phdrs n = true)
    (h3 : elf.hasNonExecStack = true) (h4 : spec.hiddenSyms = []) : x64HeaderCheck spec elf = .ok () := by
  have h1 : (elf.ehdr.eMachine != EM_X86_64) = false := by simpa [bne] using h1
  unfold x64HeaderCheck
  simp only [h1, disjoint_eq h h2, h3, h4, List.forIn_nil, Bool.not_true, Bool.false_eq_true, ite_false, bind, Except.bind,
    pure, Except.pure]

theorem base_of (hp : NativeRustc.Binary.Elf64.parse bs = .ok elf) (h : x64HeaderAtZero elf = true) :
    x64ImageBaseCheck spec bs = .ok () := by
  unfold x64ImageBaseCheck
  split
  · rfl
  · rw [hp]
    dsimp only
    rw [ite_eq_left h]

/-! ## The statics' external words -/

/-- The range is in a segment with these flags. -/
def flagsAt (ph : List Phdr) (n a k : Nat) (f : UInt32) : Bool :=
  match placeOf ph n a k with
  | some (_, g) => g == f
  | none => false

/-- The symbol that an external word names, by its key. -/
def targetK (ks : List SymK) (ph : List Phdr) (n : Nat) (w : X64StaticExtWord) : Option Nat :=
  match ks.filter fun k => Nat.beq k.key (labelKey w.target) with
  | [k] => if !Nat.beq k.shndx 0 && Nat.blt k.shndx 0xFF00 && Nat.beq (k.info % 16) w.symType.toNat &&
      !Nat.beq w.symType.toNat 6 && flagsAt ph n k.value (max k.size 1) w.segFlags then some k.value else none
  | _ => none

theorem target_eq (h : Img elf t n B) {ks : List SymK} (hk : elf.symtab.map symK = ks) {w : X64StaticExtWord} {v : Nat}
    (hv : targetK ks elf.phdrs n w = some v) : x64StaticExtTarget elf w = .ok v := by
  unfold targetK at hv
  split at hv
  swap
  · cases hv
  rename_i k hf
  obtain ⟨s, hs, rfl⟩ := single_key hk w.target hf
  split at hv
  swap
  · cases hv
  rename_i hc
  cases hv
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  unfold flagsAt at h5
  split at h5
  swap
  · cases h5
  rename_i o f hq
  have hfl := (place_facts h hq).1
  have a1 : (s.shndx == SHN_UNDEF) = false := by
    have := shndx_key s
    rw [h1] at this
    simpa [bne] using this
  have a2 : decide (s.shndx < SHN_LORESERVE) = true := by rw [reserve_key]; exact h2
  have a3 : (s.info &&& 0xF != w.symType) = false := by
    have : s.info &&& 0xF = w.symType := UInt8.toNat_inj.mp ((and15 s.info).trans (Nat.eq_of_beq_eq_true h3))
    simp [this]
  have a4 : (w.symType == STT_TLS) = false := by
    rw [beq_eq_false_iff_ne]
    intro e
    rw [e] at h4
    exact absurd h4 (by decide)
  have a5 : (elf.vaddrFlags s.value (max s.size 1) != some w.segFlags) = false := by
    have hq' : elf.vaddrFlags s.value (max s.size 1) = some f := hfl
    rw [hq', eq_of_beq h5]
    simp
  unfold x64StaticExtTarget
  rw [hs]
  dsimp only
  rw [a1, a2, a3, a4, a5]
  rfl

/-- The test of one external word: `v` its symbol's address. -/
def wordOkK (spec : X64ElfSpec) (elf : File) (lay : X64ElfLayout) (ks : List SymK) (n : Nat) (lk : Label → Option Nat)
    (w : X64StaticExtWord) : Bool :=
  match (spec.dataSecs.zip lay.dataAddrs).find? (·.1.1 == w.static) with
  | none => false
  | some ((_, items), a) => x64ItemAt items w.offset == some (.sym w.target) && (lk w.target).isNone &&
      match targetK ks elf.phdrs n w, relAt elf.relas (a + w.offset) with
      | some v, some u => Nat.beq u v
      | _, _ => false

theorem findSome_none {α β : Type} {f : α → Option β} {l : List α} (h : ∀ x ∈ l, f x = none) : l.findSome? f = none :=
  List.findSome?_eq_none_iff.mpr h

theorem static_of {ks : List SymK} {lk : Label → Option Nat} (hp : NativeRustc.Binary.Elf64.parse bs = .ok elf)
    (h : Img elf t n B) (hk : elf.symtab.map symK = ks)
    (hlk : ∀ l, lk l = none → (lay.labelTable spec).any (·.1 == l) = false)
    (hw : spec.staticExtWords.all (wordOkK spec elf lay ks n lk) = true) : x64StaticExtCheck spec bs lay = .ok () := by
  unfold x64StaticExtCheck
  split
  · rfl
  rw [hp]
  dsimp only
  have key : ∀ w ∈ spec.staticExtWords, x64StaticExtWordCheck spec elf lay w = .ok () := by
    intro w hm
    have hc := List.all_eq_true.mp hw w hm
    unfold wordOkK at hc
    unfold x64StaticExtWordCheck
    split at hc
    · cases hc
    rename_i l items a hf
    rw [hf]
    dsimp only
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have h1 : (x64ItemAt items w.offset != some (.sym w.target)) = false := by simp only [bne, h1, Bool.not_true]
    have h2 := hlk _ (Option.isNone_iff_eq_none.mp h2)
    split at h3
    swap
    · cases h3
    rename_i v u hv hu
    obtain rfl := Nat.eq_of_beq_eq_true h3
    obtain ⟨r, hr, hval⟩ := relAt_eq h hu
    have h4 : x64StaticWord elf (a + w.offset) = .ok u := by
      unfold x64StaticWord
      rw [hr]
      dsimp only
      rw [h.loader]
      exact hval
    rw [h1, h2, target_eq h hk hv, h4]
    simp
  rw [findSome_none]
  intro w hm
  rw [key w hm]

/-! ## The external edges, from the functions -/

theorem ext_of {plt : List (Label × Nat)} (hplt : x64PltTable spec elf = .ok plt)
    (hx : ∀ x ∈ (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes, ∃ s, elf.vaddrToSlice x.1.2 x.2.sum = some s ∧
      x64FuncExtEdgesCheck s x.1.2 x.1.1.2 x.2 (fun l => ((lay.labelTable spec ++ plt).find? (fun p => p.1 == l)).map (·.2))
        elf.definedSymAddr? spec.allowExt = .ok ()) : x64ExtEdgesCheck spec elf lay = .ok () := by
  unfold x64ExtEdgesCheck
  simp only [hplt, bind, Except.bind]
  rw [forIn_ok]
  · rfl
  rintro ⟨⟨⟨nm, prog⟩, va⟩, szs⟩ hm
  obtain ⟨s, hs, he⟩ := hx _ hm
  dsimp only at hs he
  simp only [foldl_sum, hs, he, pure, Except.pure]

/-! ## The loader's slots and the linkage stub -/

theorem got_of (h : Img elf t n B) {ks : List SymK} (hk : elf.dynsym.map symK = ks)
    (h1 : (lay.gotAddrs.all fun p => spec.gotSyms.contains p.1 || spec.extGotSyms.contains p.1) = true)
    (h2 : (spec.extGotSyms.all fun l => match lay.lookupGot l with
      | some s => loaderOk elf ks (labelKey l) s
      | none => false) = true) : x64GotEvidenceCheck spec elf lay = .ok () := by
  unfold x64GotEvidenceCheck
  split
  · rfl
  simp only [bind, Except.bind]
  rw [forIn_ok, forIn_ok]
  · rfl
  · intro l hl
    have := List.all_eq_true.mp h2 l hl
    split at this
    · rename_i s hs
      simp only [hs, loader_eq h hk this, bne_self_eq_false, Bool.false_eq_true, ite_false, pure, Except.pure]
    · cases this
  · rintro ⟨l, s⟩ hl
    have := List.all_eq_true.mp h1 _ hl
    simp only [this, Bool.not_true, Bool.false_eq_true, ite_false, pure, Except.pure]

theorem scan_add {r : Rd} {o a s : Nat} : ∀ (k m i : Nat) (acc : List Nat),
    P.scanRipJmpsAux r o a s (k + m) i acc = P.scanRipJmpsAux r o a s m (i + k) (P.scanRipJmpsAux r o a s k i acc)
  | 0, m, i, acc => by rw [Nat.zero_add]; rfl
  | k + 1, m, i, acc => by
    rw [Nat.add_right_comm]
    change P.scanRipJmpsAux r o a s (k + m) (i + 1) _ = _
    rw [scan_add k m (i + 1), show i + 1 + k = i + (k + 1) by omega]
    rfl

/-- One stub: `st` is the one address in the executable segment whose 6 bytes jump through the slot `sl`. -/
theorem plt_of (h : Img elf t n B) {ks : List SymK} (hk : elf.dynsym.map symK = ks) {sym : Label}
    (hs : spec.pltSyms = [sym]) {sl st : Nat} (hl : loaderOk elf ks (labelKey sym) sl = true) {p : Phdr}
    (he : elf.execSegments = [p]) (hj : P.scanRipJmpsAux (win t 0 n) p.pOffset p.pVaddr sl (p.pFilesz - 5) 0 [] = [st])
    (hf : (match placeOf elf.phdrs n st 6 with
      | some (_, f) => (f &&& PF_X) != 0 && (f &&& PF_W) == 0
      | none => false) = true) (hr : freeOf elf.relas B st 6 = true) :
    x64PltTable spec elf = .ok [(x64PltLabel sym, st)] := by
  have h1 : elf.pltStubCheck sym = .ok st := by
    unfold File.pltStubCheck
    rw [loader_eq h hk hl]
    have e : (elf.execSegments.foldl (init := []) fun acc p =>
        scanRipJmpsAux elf.bytes p.pOffset p.pVaddr sl (p.pFilesz - 5) 0 acc) = [st] := by
      rw [he, List.foldl_cons, List.foldl_nil, h.bytes, P.scanRipJmpsAux_eq, img_rd]
      exact hj
    split at hf
    swap
    · cases hf
    rename_i o f hq
    have hx : elf.isExecNonWritable st 6 = true := by
      unfold File.isExecNonWritable
      rw [(place_facts h hq).1]
      exact hf
    simp only [bind, Except.bind, e, hx, free_eq h hr, Bool.not_true, Bool.false_eq_true, ite_false, pure, Except.pure]
  unfold x64PltTable
  rw [hs]
  simp only [List.mapM_cons, List.mapM_nil, h1, bind, Except.bind, pure, Except.pure]

end Wave0.Cert
