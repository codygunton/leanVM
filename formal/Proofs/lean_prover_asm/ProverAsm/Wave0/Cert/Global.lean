import ProverAsm.Wave0.Cert.FnCmd
import ProverAsm.Wave0.Cert.Checks
import ProverAsm.Wave0.P02

/-!
# From one function's certificate to the trusted checks of the pinned spec

- `linkOk`: a function's `refs` agree with the whole image's label tree and with the tree of the external names. It reads
  keys only, so a change of the pinned lists costs this pass again and not the functions' certificates.
- `FnAll`: what the trusted checks ask of one function. `fnAll_of`: `FnCert` and `linkOk` give it.
- `Block`: the functions of a part of the list, with their labels at the right places of the label table.
-/

namespace Wave0.Cert

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

/-! ## Lookups by tree -/

/-- The address of a placed label. -/
def lkT (T : KTree) (l : Label) : Option Nat := (T.get (labelKey l)).map (·.2)

def aeT (E : KTree) (l : Label) : Bool := (E.get (labelKey l)).isSome

/-- An external name's entry: `0` without an address, else the address plus 1. -/
def decX : Nat → Option Nat
  | 0 => none
  | a + 1 => some a

/-- What the tree `E` of external names must say of the names it holds. -/
def ExtOk (E : KTree) (xt : Label → Option Nat) : Prop := ∀ l i x, E.get (labelKey l) = some (i, x) → xt l = decX x

def allNodes (f : Nat → Nat → Nat → Bool) : KTree → Bool
  | .tip => true
  | .node k i a l r => f k i a && allNodes f l && allNodes f r

theorem allNodes_get {f : Nat → Nat → Nat → Bool} : ∀ {t : KTree} {q i a : Nat}, allNodes f t = true →
    t.get q = some (i, a) → f q i a = true
  | .tip, _, _, _, _, h => by cases h
  | .node k j b l r, q, i, a, hf, h => by
    simp only [allNodes, Bool.and_eq_true] at hf
    simp only [KTree.get] at h
    cases e : Nat.beq q k with
    | true =>
      rw [e] at h
      cases h
      rw [Nat.eq_of_beq_eq_true e]
      exact hf.1.1
    | false =>
      rw [e] at h
      simp only [Bool.cond_false] at h
      cases e' : Nat.blt q k with
      | true => rw [e'] at h; exact allNodes_get hf.1.2 h
      | false => rw [e'] at h; exact allNodes_get hf.2 h

/-- One entry of `refs` agrees with the two trees. -/
def refOk (T E : KTree) (k i a : Nat) : Bool :=
  match i with
  | 0 => (match T.get k with
    | some (_, b) => Nat.beq a b
    | none => false)
  | _ + 1 => (T.get k).isNone && (match E.get k with
    | some (_, x) => Nat.beq a x
    | none => false)

variable {T E refs : KTree} {xt : Label → Option Nat}

theorem ref_placed {k a : Nat} (h : refOk T E k 0 a = true) : ∃ j, T.get k = some (j, a) := by
  simp only [refOk] at h
  cases e : T.get k with
  | none => rw [e] at h; cases h
  | some v =>
    obtain ⟨j, b⟩ := v
    rw [e] at h
    rw [Nat.eq_of_beq_eq_true h]
    exact ⟨j, rfl⟩

theorem ref_ext {k i a : Nat} (h : refOk T E k (i + 1) a = true) : T.get k = none ∧ ∃ j, E.get k = some (j, a) := by
  simp only [refOk, Bool.and_eq_true] at h
  refine ⟨Option.isNone_iff_eq_none.mp h.1, ?_⟩
  have h := h.2
  cases e : E.get k with
  | none => rw [e] at h; cases h
  | some v =>
    obtain ⟨j, b⟩ := v
    rw [e] at h
    rw [Nat.eq_of_beq_eq_true h]
    exact ⟨j, rfl⟩

theorem ovL_eq (h : allNodes (refOk T E) refs = true) : ovL refs (lkT T) = lkT T := by
  funext l
  unfold ovL
  split
  · rename_i a e
    obtain ⟨j, hj⟩ := ref_placed (allNodes_get h e)
    rw [lkT, hj]
    rfl
  · rename_i j a e
    rw [lkT, (ref_ext (allNodes_get h e)).1]
    rfl
  · rfl

theorem ovA_eq (h : allNodes (refOk T E) refs = true) : ovA refs (aeT E) = aeT E := by
  funext l
  unfold ovA
  split
  · rfl
  · rename_i j a e
    obtain ⟨-, i, hi⟩ := ref_ext (allNodes_get h e)
    rw [aeT, hi]
    rfl
  · rfl

theorem ovX_eq (h : allNodes (refOk T E) refs = true) (hE : ExtOk E xt) : ovX refs xt = xt := by
  have key : ∀ {l : Label} {j a : Nat}, refs.get (labelKey l) = some (j + 1, a) → xt l = decX a := by
    intro l j a e
    obtain ⟨-, i, hi⟩ := ref_ext (allNodes_get h e)
    exact hE l i a hi
  funext l
  unfold ovX
  split
  · rfl
  · rename_i e
    exact (key e).symm
  · rename_i e
    exact (key e).symm
  · rfl

/-! ## The label table by keys -/

/-- Entry `i + j` of the list is in the tree with that index. -/
def tableK (t : KTree) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | i, (k, a) :: r =>
    (match t.get k with
      | some (j, b) => Nat.beq j i && Nat.beq b a
      | none => false) && tableK t (i + 1) r

theorem tableK_eq (t : KTree) : ∀ (tb : List (Label × Nat)) (i : Nat), tableOk t i tb = tableK t i (tb.map byKey)
  | [], _ => rfl
  | (l, a) :: r, i => by
    rw [List.map_cons, tableOk, tableK_eq t r (i + 1)]
    rfl

theorem tableK_append {t : KTree} : ∀ {a b : List (Nat × Nat)} {i : Nat}, tableK t i a = true →
    tableK t (i + a.length) b = true → tableK t i (a ++ b) = true
  | [], _, _, _, h => h
  | (k, v) :: a, b, i, h1, h2 => by
    simp only [tableK, Bool.and_eq_true] at h1
    simp only [List.cons_append, tableK, Bool.and_eq_true]
    exact ⟨h1.1, tableK_append h1.2 (by rw [List.length_cons] at h2; rwa [Nat.add_right_comm])⟩

/-! ## P.02's two tests of a range -/

/-- `aliasOk`, on the program headers and the file's size. -/
def aliasK (ph : List Phdr) (n a k : Nat) : Bool :=
  match placeOf ph n a k with
  | none => false
  | some (o, _) => (ph.filter fun p => p.pType == PT_LOAD).all fun seg =>
      seg.pFlags &&& PF_W == 0 || decide (segOf ph n a k = some seg) ||
        decide (o + k ≤ seg.pOffset ∨ seg.pOffset + seg.pFilesz ≤ o)

variable {elf : File} {t : NatTree} {n B : Nat}

theorem alias_eq (h : Img elf t n B) {a k : Nat} (ha : aliasK elf.phdrs n a k = true) : W0P02.aliasOk elf a k = true := by
  unfold aliasK placeOf at ha
  unfold W0P02.aliasOk
  have e : vaddrToFileOff elf.bytes elf.phdrs a k = (segOf elf.phdrs n a k).map fun p => p.pOffset + (a - p.pVaddr) := by
    unfold vaddrToFileOff segOf
    rw [h.bytes, img_size]
    dsimp only
    split
    · rename_i p hp
      rw [hp]
      rfl
    · rename_i hp
      rw [hp]
      rfl
  rw [e]
  cases hs : segOf elf.phdrs n a k with
  | none => rw [hs] at ha; cases ha
  | some p =>
    rw [hs] at ha
    simp only [Option.map_some] at ha ⊢
    unfold File.loadSegments
    rw [seg_eq h, hs]
    exact ha

theorem walk_eq : ∀ (ds : Program) (szs : List Nat) (a : Nat),
    walk (W0P02.relaxedAt elf) a ds szs = W0P02.tlsWalk elf a ds szs
  | [], szs, a => by cases szs <;> simp [walk, W0P02.tlsWalk]
  | d :: ds, szs, a => by
    have hc : ∀ p : Program, callNext p = W0P02.tlsCallNext p := fun p => by
      cases p with
      | nil => rfl
      | cons x xs => cases x <;> rfl
    cases d <;> cases szs <;> simp [walk, W0P02.tlsWalk, walk_eq ds, hc]

/-! ## One function -/

abbrev FnX := ((String × Program) × Nat) × List Nat

def labelsOf (x : FnX) : List (Nat × Nat) := (x64ProgramLabels x.1.2 x.1.1.2 x.2).map byKey

/-- What the trusted checks ask of one function. -/
structure FnAll (spec : X64ElfSpec) (elf : File) (n B : Nat) (lk xt : Label → Option Nat) (x : FnX) : Prop where
  code : x64CodeSecCheck spec elf lk x.1.1.1 x.1.1.2 x.1.2 x.2 = .ok ()
  ext : ∃ s, elf.vaddrToSlice x.1.2 x.2.sum = some s ∧
    x64FuncExtEdgesCheck s x.1.2 x.1.1.2 x.2 lk xt spec.allowExt = .ok ()
  walked : W0P02.tlsWalk elf x.1.2 x.1.1.2 x.2 = true
  sum : codeSum x.1.1.2 x.2 = x.2.sum
  low : x.1.2 + x.2.sum ≤ B
  noAlias : W0P02.aliasOk elf x.1.2 x.2.sum = true

/-- The part of a function's check that needs the whole image's tables. -/
def linkOk (T E : KTree) (ph : List Phdr) (n B va len : Nat) (szs : List Nat) (refs : KTree) : Bool :=
  allNodes (refOk T E) refs && Nat.beq (szs.foldl (· + ·) 0) len && Nat.beq (va % functionAlign) 0 &&
    Nat.ble (va + len) B && aliasK ph n va len &&
    match placeOf ph n va len with
    | some (o, f) => Nat.beq o va && (f &&& PF_X) != 0 && (f &&& PF_W) == 0
    | none => false

/-- Every `PT_LOAD` maps the file's offset `a` at the address `a`. -/
def flatK (ph : List Phdr) : Bool := (ph.filter fun p => p.pType == PT_LOAD).all fun p => Nat.beq p.pOffset p.pVaddr

theorem place_flat {ph : List Phdr} (hf : flatK ph = true) {a k o : Nat} {f : UInt32}
    (hp : placeOf ph n a k = some (o, f)) : o = a := by
  unfold placeOf at hp
  obtain ⟨p, hs, hq⟩ := Option.map_eq_some_iff.mp hp
  have h1 := Nat.eq_of_beq_eq_true (List.all_eq_true.mp hf p (List.mem_of_find?_eq_some hs))
  have h2 := List.find?_some hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  simp only [Prod.mk.injEq] at hq
  omega

theorem relaxed_sub (h : Img elf t n B) (hfl : flatK elf.phdrs = true) {va len off : Nat} {f : UInt32}
    (hB : va + len < 2 ^ 64) (hp : placeOf elf.phdrs n va len = some (va, f)) (ho : Nat.ble (off + 12) len = true)
    (hr : P.x64RelaxedTlsAt (win t (va + off) 12) 0 = true) : W0P02.relaxedAt elf (va + off) = true := by
  rw [Nat.ble_eq] at ho
  have hsome : ∃ q, placeOf elf.phdrs n (va + off) 12 = some q := by
    unfold placeOf at hp ⊢
    obtain ⟨p, hs, -⟩ := Option.map_eq_some_iff.mp hp
    have hm := List.mem_of_find?_eq_some hs
    have hc := List.find?_some hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases e : segOf elf.phdrs n (va + off) 12 with
    | some p' => exact ⟨_, rfl⟩
    | none =>
      exfalso
      unfold segOf at e
      refine List.find?_eq_none.mp e p hm ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
  obtain ⟨⟨o, g⟩, hq⟩ := hsome
  obtain rfl := place_flat hfl hq
  obtain ⟨-, s, hs, hs'⟩ := place_facts h hq
  unfold W0P02.relaxedAt
  rw [decide_eq_true (by omega : va + off < 2 ^ 64), hs, Bool.true_and]
  dsimp only
  rw [P.x64RelaxedTlsAt_eq, slice_rd hs']
  exact hr

/-- **The trusted checks of one function, from its certificate and the link.** -/
theorem fnAll_of {spec : X64ElfSpec} (h : Img elf imgTree n B) (hfl : flatK elf.phdrs = true) (hB : B < 2 ^ 64)
    (hae : aeT E = spec.allowExt) (hE : ExtOk E xt) {va len dirs : Nat} {nm : String} {prog : Program} {szs : List Nat}
    {ls : List (Nat × Nat)} (hc : FnCert va len prog szs refs ls dirs)
    (hl : linkOk T E elf.phdrs n B va len szs refs = true) :
    FnAll spec elf n B (lkT T) xt (((nm, prog), va), szs) ∧ labelsOf (((nm, prog), va), szs) = ls ∧ prog.length ≤ dirs := by
  unfold linkOk at hl
  simp only [Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hl
  split at h6
  swap
  · cases h6
  rename_i o f hp
  simp only [Bool.and_eq_true] at h6
  obtain rfl := Nat.eq_of_beq_eq_true h6.1.1
  have hsum := Nat.eq_of_beq_eq_true h2
  have hsum' : szs.sum = len := by rw [← foldl_sum]; exact hsum
  have hle := Nat.ble_eq.mp h4
  obtain ⟨hf, s, hs, hs'⟩ := place_facts h hp
  have hr := slice_rd hs'
  have hk := hc.2 (lkT T) (aeT E) xt s (W0P02.relaxedAt elf) hr
    (fun off a b => relaxed_sub h hfl (by omega) hp a b)
  unfold ctxOf at hk
  rw [ovL_eq h1, ovA_eq h1, ovX_eq h1 hE, hae] at hk
  refine ⟨⟨?_, ⟨s, ?_, hk.ext⟩, ?_, hk.sum, ?_, ?_⟩, hk.labels, Nat.ble_eq.mp hc.1⟩
  · refine codeSec_of hsum (Nat.eq_of_beq_eq_true h3) ?_ (free_eq h ?_) hs hk.matched
    · unfold File.isExecNonWritable
      rw [hf]
      dsimp only
      rw [h6.1.2, h6.2]
      rfl
    · unfold freeOf
      rw [h4, Bool.true_or]
  · dsimp only
    rw [hsum']
    exact hs
  · rw [← walk_eq]
    exact hk.walked
  · dsimp only
    omega
  · dsimp only
    rw [hsum']
    exact alias_eq h h5

/-! ## A part of the functions -/

/-- The functions `xs` pass, and their labels are the entries `i` to `j` of the tree `T`; at most `d` directives. -/
structure Block (spec : X64ElfSpec) (elf : File) (n B : Nat) (T : KTree) (xt : Label → Option Nat) (xs : List FnX)
    (i j d : Nat) : Prop where
  all : ∀ x ∈ xs, FnAll spec elf n B (lkT T) xt x
  table : tableK T i (xs.flatMap labelsOf) = true
  len : i + (xs.flatMap labelsOf).length = j
  dirs : (xs.map fun x => x.1.1.2.length + 1).sum ≤ d

variable {spec : X64ElfSpec}

theorem Block.nil {i : Nat} : Block spec elf n B T xt [] i i 0 where
  all _ hx := absurd hx List.not_mem_nil
  table := rfl
  len := rfl
  dirs := Nat.le_refl _

theorem Block.append {xs ys : List FnX} {i j k d e : Nat} (h1 : Block spec elf n B T xt xs i j d)
    (h2 : Block spec elf n B T xt ys j k e) : Block spec elf n B T xt (xs ++ ys) i k (d + e) where
  all x hx := (List.mem_append.mp hx).elim (h1.all x) (h2.all x)
  table := by
    rw [List.flatMap_append]
    exact tableK_append h1.table (by rw [h1.len]; exact h2.table)
  len := by rw [List.flatMap_append, List.length_append, ← Nat.add_assoc, h1.len, h2.len]
  dirs := by
    rw [List.map_append, List.sum_append]
    exact Nat.add_le_add h1.dirs h2.dirs

/-- The labels `ls` are the entries `i` to `j` of the tree. -/
def tableLen (T : KTree) (i j : Nat) (ls : List (Nat × Nat)) : Bool := tableK T i ls && Nat.beq (i + ls.length) j

theorem Block.one {x : FnX} {ls : List (Nat × Nat)} {i j d : Nat}
    (h : FnAll spec elf n B (lkT T) xt x ∧ labelsOf x = ls ∧ x.1.1.2.length ≤ d) (ht : tableLen T i j ls = true) :
    Block spec elf n B T xt [x] i j (d + 1) where
  all y hy := by rw [List.mem_singleton.mp hy]; exact h.1
  table := by
    simp only [tableLen, Bool.and_eq_true] at ht
    rw [List.flatMap_singleton, h.2.1]
    exact ht.1
  len := by
    simp only [tableLen, Bool.and_eq_true] at ht
    rw [List.flatMap_singleton, h.2.1]
    exact Nat.eq_of_beq_eq_true ht.2
  dirs := by simpa using h.2.2

end Wave0.Cert
