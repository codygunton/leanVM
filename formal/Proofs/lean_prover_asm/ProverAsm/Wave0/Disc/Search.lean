import ProverAsm.Wave0.Disc.Runs
import Mathlib.Data.List.Nodup

/-!
# The checker's layout search returns a given layout: the theorem, for any specification

`Found spec bs elf lay G R` is what the search needs of the file and of the layout `lay`:

- each function is in `.symtab` at its address in `lay`; so the search in the bytes never runs;
- the scan of each function returns its sizes in `lay`, the slots `G` and the table references `R`;
- each reference, and each word of a relocated table or a static, agrees with `lay`'s table addresses;
- each table is named by scanned code or by a word of a table that the search has reached.

`search`: then `discoverX64ElfLayout spec bs []` returns `lay` (without `rodataFold`, which the search does not set).
The invariant: each entry of the search's maps agrees with `lay`, so the order of its steps does not matter; only the
list of the slots depends on it. After the first round every function has its sizes, and the later rounds change nothing.
-/

namespace Wave0.Disc

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

abbrev Fns := ((String × Program) × Nat) × List Nat

def fnsOf (spec : X64ElfSpec) (lay : X64ElfLayout) : List Fns := (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes

/-- The names of the tables of three kinds with their addresses. -/
def roTab (spec : X64ElfSpec) (lay : X64ElfLayout) : List (Label × Nat) :=
  (spec.rodataSecs.zip lay.rodataAddrs).map fun x => (x.1.1, x.2)
def relTab (spec : X64ElfSpec) (lay : X64ElfLayout) : List (Label × Nat) :=
  (spec.relroSecs.zip lay.relroAddrs).map fun x => (x.1.1, x.2)
def daTab (spec : X64ElfSpec) (lay : X64ElfLayout) : List (Label × Nat) :=
  (spec.dataSecs.zip lay.dataAddrs).map fun x => (x.1.1, x.2)
def tabs (spec : X64ElfSpec) (lay : X64ElfLayout) : List (Label × Nat) :=
  roTab spec lay ++ (relTab spec lay ++ daTab spec lay)

def sizeL (items : List RelroItem) : Nat := (items.map RelroItem.size).sum

/-- The value that the search reads from the 4 bytes of a relative word. -/
def word32 (s : ByteArray) : Nat :=
  (s.data.toList.zip (List.range 4)).foldl (fun acc x => match x with | (b, i) => acc + b.toNat * 256 ^ i) 0

/-- The relocated table `l` is reached in `n` passes: code or a static names it, or a table reached in fewer passes. -/
def Reach (spec : X64ElfSpec) (D : Label → Prop) : Nat → Label → Prop
  | 0, l => D l
  | n + 1, l => Reach spec D n l ∨ ∃ t ∈ spec.relroSecs, Reach spec D n t.1 ∧ .sym l ∈ t.2

/-- Scanned code names the table `l`. -/
def ByCode (spec : X64ElfSpec) (lay : X64ElfLayout) (R : Fns → List (Label × Nat)) (l : Label) : Prop :=
  ∃ x ∈ fnsOf spec lay, Has (R x) l

structure Found (spec : X64ElfSpec) (bs : ByteArray) (elf : File) (lay : X64ElfLayout)
    (G R : Fns → List (Label × Nat)) : Prop where
  parsed : NativeRustc.Binary.Elf64.parse bs = .ok elf
  lenC : lay.codeAddrs.length = spec.codeFns.length
  lenS : lay.instrSizes.length = spec.codeFns.length
  lenRo : lay.rodataAddrs.length = spec.rodataSecs.length
  lenRel : lay.relroAddrs.length = spec.relroSecs.length
  lenDa : lay.dataAddrs.length = spec.dataSecs.length
  names : (spec.codeFns.map (·.1)).Nodup
  syms : ∀ x ∈ spec.codeFns.zip lay.codeAddrs,
    ∃ s, (elf.findSym ("__leanvm_proved_" ++ x.1.1) <|> elf.findSym x.1.1) = some s ∧ s.value = x.2
  scans : ∀ x ∈ fnsOf spec lay, ∃ c, scanX64Func elf x.1.2 x.1.1.2 = .ok (x.2, c, G x, R x)
  gots : ((fnsOf spec lay).flatMap G).foldl addNew [] = lay.gotAddrs.reverse
  refs : ∀ x ∈ fnsOf spec lay, Agree (tabs spec lay) (R x)
  static : ∀ x ∈ spec.dataSecs.zip lay.dataAddrs, ∀ p l q, x.1.2 = p ++ .sym l :: q → ∀ a, (l, a) ∈ tabs spec lay →
    x64StaticWord elf (x.2 + sizeL p) = .ok a
  relSym : ∀ x ∈ spec.relroSecs.zip lay.relroAddrs, ∀ p l q, x.1.2 = p ++ .sym l :: q → ∀ a, (l, a) ∈ tabs spec lay →
    elf.resolveGotSlot (x.2 + sizeL p) = .ok a
  rel32 : ∀ x ∈ spec.relroSecs.zip lay.relroAddrs, ∀ p l q, x.1.2 = p ++ .rel32 l :: q → ∀ a, (l, a) ∈ tabs spec lay →
    ∃ s, elf.vaddrToSlice (x.2 + sizeL p) 4 = some s ∧ ((x.2 : Int) + (BitVec.ofNat 32 (word32 s)).toInt).toNat = a
  data : ∀ t ∈ spec.dataSecs, ByCode spec lay R t.1
  relro : ∀ t ∈ spec.relroSecs, Reach spec (fun l => ByCode spec lay R l ∨ ∃ s ∈ spec.dataSecs, .sym l ∈ s.2)
    spec.relroSecs.length t.1
  rodata : ∀ x ∈ spec.rodataSecs.zip lay.rodataAddrs, ByCode spec lay R x.1.1 ∨
    (∃ t ∈ spec.relroSecs, .sym x.1.1 ∈ t.2 ∨ .rel32 x.1.1 ∈ t.2) ∨
    ((x64UnreadTables spec).contains x.1.1 = true ∧
      findX64BytesInLoads elf x.1.2 (spec.rodataAlign x.1.1) = some x.2)
  tls : (if spec.tlsSyms.isEmpty then pure [] else x64DtpoffWindows bs spec.tlsSyms) = .ok lay.dtpoffAddrs

/-! ## Lists -/

theorem zip_at {α β : Type} {l p q : List α} {r : List β} {a : α} (hlen : r.length = l.length) (h : l = p ++ a :: q) :
    ∃ b, (a, b) ∈ l.zip r ∧ (l.zip r).take (p.length + 1) = (l.zip r).take p.length ++ [(a, b)] := by
  subst h
  have hi : p.length < r.length := by rw [hlen]; simp
  have hz : p.length < ((p ++ a :: q).zip r).length := by simp only [List.length_zip, List.length_append, List.length_cons]; omega
  have e : ((p ++ a :: q).zip r)[p.length] = (a, r[p.length]) := by simp
  refine ⟨r[p.length], ?_, ?_⟩
  · rw [← e]
    exact List.getElem_mem hz
  · rw [List.take_add_one, List.getElem?_eq_getElem hz, e]
    rfl

theorem zip_some {α β : Type} {l : List α} {r : List β} {a : α} (hlen : r.length = l.length) (h : a ∈ l) :
    ∃ b, (a, b) ∈ l.zip r := by
  obtain ⟨p, q, h⟩ := List.append_of_mem h
  obtain ⟨b, hb, -⟩ := zip_at hlen h
  exact ⟨b, hb⟩

variable {spec : X64ElfSpec} {bs : ByteArray} {elf : File} {lay : X64ElfLayout} {G R : Fns → List (Label × Nat)}

def codeTab (spec : X64ElfSpec) (lay : X64ElfLayout) : List (String × Nat) := (fnsOf spec lay).map fun x => (x.1.1.1, x.1.2)
def sizeTab (spec : X64ElfSpec) (lay : X64ElfLayout) : List (String × List Nat) := (fnsOf spec lay).map fun x => (x.1.1.1, x.2)

namespace Found

theorem lenZ (h : Found spec bs elf lay G R) : lay.instrSizes.length = (spec.codeFns.zip lay.codeAddrs).length := by
  rw [List.length_zip, h.lenC, h.lenS, Nat.min_self]

theorem fn_at (h : Found spec bs elf lay G R) {p q : List (String × Program)} {a : String × Program}
    (e : spec.codeFns = p ++ a :: q) : ∃ x ∈ fnsOf spec lay, x.1.1 = a ∧
      (fnsOf spec lay).take (p.length + 1) = (fnsOf spec lay).take p.length ++ [x] := by
  obtain ⟨va, -, -⟩ := zip_at h.lenC e
  have hp : p.length < lay.codeAddrs.length := by rw [h.lenC, e]; simp
  have hs : p.length < lay.instrSizes.length := by rw [h.lenS, e]; simp
  have hc : p.length < spec.codeFns.length := by rw [e]; simp
  have hz : p.length < (fnsOf spec lay).length := by
    unfold fnsOf
    simp only [List.length_zip]
    omega
  refine ⟨(fnsOf spec lay)[p.length], List.getElem_mem hz, ?_, ?_⟩
  · unfold fnsOf
    simp [e]
  · rw [List.take_add_one, List.getElem?_eq_getElem hz]
    rfl

theorem code_mem (h : Found spec bs elf lay G R) {x : (String × Program) × Nat} (hx : x ∈ spec.codeFns.zip lay.codeAddrs) :
    (x.1.1, x.2) ∈ codeTab spec lay := by
  obtain ⟨z, hz⟩ := zip_some h.lenZ hx
  exact List.mem_map.mpr ⟨(x, z), hz, rfl⟩

theorem size_mem (h : Found spec bs elf lay G R) {x : (String × Program) × List Nat}
    (hx : x ∈ spec.codeFns.zip lay.instrSizes) : (x.1.1, x.2) ∈ sizeTab spec lay := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hx
  have hi' := hi
  rw [List.length_zip] at hi'
  have h1 := h.lenC
  have h2 := h.lenS
  have hz : i < (fnsOf spec lay).length := by
    unfold fnsOf
    simp only [List.length_zip]
    omega
  refine List.mem_map.mpr ⟨(fnsOf spec lay)[i], List.getElem_mem hz, ?_⟩
  subst e
  simp [fnsOf]

theorem name_mem {x : Fns} (hx : x ∈ fnsOf spec lay) : x.1.1 ∈ spec.codeFns :=
  (List.of_mem_zip (List.of_mem_zip hx).1).1

theorem tab_ro {x : (Label × List UInt8) × Nat} (hx : x ∈ spec.rodataSecs.zip lay.rodataAddrs) :
    (x.1.1, x.2) ∈ tabs spec lay := List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem tab_rel {x : (Label × List RelroItem) × Nat} (hx : x ∈ spec.relroSecs.zip lay.relroAddrs) :
    (x.1.1, x.2) ∈ tabs spec lay := List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))

theorem tab_da {x : (Label × List RelroItem) × Nat} (hx : x ∈ spec.dataSecs.zip lay.dataAddrs) :
    (x.1.1, x.2) ∈ tabs spec lay := List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))

end Found

/-! ## The first round and the later ones -/

/-- The functions' map holds each function at its address. -/
def FOk (spec : X64ElfSpec) (lay : X64ElfLayout) (m : List (String × Nat)) : Prop :=
  Agree (codeTab spec lay) m ∧ ∀ a ∈ spec.codeFns, Has m a.1

abbrev St := List (String × Nat) × List (String × List Nat) × List (Label × Nat) × List (Label × Nat)

/-- The state when the functions `xs`, the first of the list, are scanned. -/
structure Part (spec : X64ElfSpec) (lay : X64ElfLayout) (G R : Fns → List (Label × Nat)) (n : Nat) (s : St) : Prop where
  fns : FOk spec lay s.1
  sizes : Agree (sizeTab spec lay) s.2.1
  done : ∀ x ∈ (fnsOf spec lay).take n, Has s.2.1 x.1.1.1
  only : ∀ l, Has s.2.1 l → l ∈ ((spec.codeFns.take n).map (·.1))
  gots : s.2.2.1 = (((fnsOf spec lay).take n).flatMap G).foldl addNew []
  refs : Agree (tabs spec lay) s.2.2.2
  named : ∀ x ∈ (fnsOf spec lay).take n, ∀ l, Has (R x) l → Has s.2.2.2 l

theorem sizes_all (h : Found spec bs elf lay G R) {s : St} (hs : Part spec lay G R spec.codeFns.length s) :
    ∀ a ∈ spec.codeFns, Has s.2.1 a.1 := by
  intro a ha
  obtain ⟨p, q, e⟩ := List.append_of_mem ha
  obtain ⟨x, hx, rfl, -⟩ := h.fn_at e
  refine hs.done x ?_
  rw [List.take_of_length_le (by unfold fnsOf; simp only [List.length_zip]; have := h.lenC; omega)]
  exact hx

/-- One pass over the functions, from the state of a scanned prefix (`first`) or from the full state. -/
def passBody (elf : File) (x : String × Program) (s : St) : Except String (ForInStep St) :=
  match s.1.find? (fun p => p.1 == x.1) with
  | some (_, va) =>
    if (s.2.1.find? (fun p => p.1 == x.1)).isNone = true then do
      let r ← scanX64Func elf va x.2
      let f ← forIn r.2.1 s.1 fun x m => if (m.find? (fun p => p.1 == x.1)).isNone = true then
        pure (ForInStep.yield (x :: m)) else pure (ForInStep.yield m)
      let g ← forIn r.2.2.1 s.2.2.1 fun x m => if (m.find? (fun p => p.1 == x.1)).isNone = true then
        pure (ForInStep.yield (x :: m)) else pure (ForInStep.yield m)
      let t ← forIn r.2.2.2 s.2.2.2 fun x m => if (m.find? (fun p => p.1 == x.1)).isNone = true then
        pure (ForInStep.yield (x :: m)) else pure (ForInStep.yield m)
      pure (ForInStep.yield (f, (x.1, r.1) :: s.2.1, g, t))
    else pure (ForInStep.yield s)
  | none => pure (ForInStep.yield s)

/-- The search's `scanKnown`. -/
def scanK (spec : X64ElfSpec) (elf : File) (s : St) : Except String St :=
  (forIn (List.range (spec.codeFns.length + 1)) s fun _ s => do
    let s ← forIn spec.codeFns s (passBody elf)
    pure (ForInStep.yield s)) >>= fun s => pure s

theorem adds {κ α ε : Type} [BEq κ] (l m : List (κ × α)) :
    (forIn l m fun x m => if (m.find? (fun p => p.1 == x.1)).isNone = true then
      (pure (ForInStep.yield (x :: m)) : Except ε _) else pure (ForInStep.yield m)) = .ok (l.foldl addNew m) := by
  refine Runs.fold (fun a b => ?_) l m
  unfold addNew
  split <;> rfl

theorem adds_agree {κ α : Type} [BEq κ] [LawfulBEq κ] {T : List (κ × α)} : ∀ {l m : List (κ × α)}, Agree T m → Agree T l →
    Agree T (l.foldl addNew m)
  | [], _, h, _ => h
  | p :: l, m, h, hl => by
    refine adds_agree (l := l) ?_ fun q hq => hl q (List.mem_cons_of_mem _ hq)
    unfold addNew
    split
    · exact h.cons (hl p List.mem_cons_self)
    · exact h

theorem adds_suffix {κ α : Type} [BEq κ] : ∀ (l m : List (κ × α)), m <:+ l.foldl addNew m
  | [], m => List.suffix_refl m
  | p :: l, m => by
    refine List.IsSuffix.trans ?_ (adds_suffix l (addNew m p))
    unfold addNew
    split
    · exact List.suffix_cons p m
    · exact List.suffix_refl m

theorem adds_has {κ α : Type} [BEq κ] [LawfulBEq κ] : ∀ {l m : List (κ × α)} {k : κ}, Has l k → Has (l.foldl addNew m) k
  | [], _, _, h => by obtain ⟨v, hv⟩ := h; exact absurd hv List.not_mem_nil
  | p :: l, m, k, ⟨v, hv⟩ => by
    rcases List.mem_cons.mp hv with rfl | hv
    · refine Has.sub (adds_suffix l _) ?_
      unfold addNew
      split
      · exact Has.head
      · rename_i h
        exact has_iff.mpr (by simpa using h)
    · exact adds_has (l := l) ⟨v, hv⟩

/-- New entries of names that the map has already change none of its names. -/
theorem adds_known {κ α : Type} [BEq κ] [LawfulBEq κ] {T : List (κ × α)} : ∀ {l m : List (κ × α)},
    Agree T m → (∀ k a, (k, a) ∈ T → Has m k) → Agree T (l.foldl addNew m)
  | [], _, h, _ => h
  | p :: l, m, h, hk => by
    have hs : m <:+ addNew m p := adds_suffix [p] m
    refine adds_known (l := l) ?_ fun k a ha => (hk k a ha).sub hs
    unfold addNew
    split
    · rename_i hn
      refine h.cons fun a ha => ?_
      rw [has_iff.mp (hk _ a ha)] at hn
      cases hn
    · exact h

/-- A function that has no sizes yet is scanned. -/
theorem pass_first (h : Found spec bs elf lay G R) {p q : List (String × Program)} {a : String × Program}
    (e : spec.codeFns = p ++ a :: q) {s : St} (hs : Part spec lay G R p.length s) :
    Runs (passBody elf a s) fun r => ∃ s', r = .yield s' ∧ Part spec lay G R (p ++ [a]).length s' := by
  obtain ⟨x, hx, rfl, ht⟩ := h.fn_at e
  have hc : (x.1.1.1, x.1.2) ∈ codeTab spec lay := List.mem_map.mpr ⟨x, hx, rfl⟩
  have hf := find_of hs.fns.1 (hs.fns.2 _ (Found.name_mem hx)) hc
  have htk : spec.codeFns.take (p.length + 1) = spec.codeFns.take p.length ++ [x.1.1] := by
    rw [e, show p ++ x.1.1 :: q = p ++ [x.1.1] ++ q by simp, show p.length + 1 = (p ++ [x.1.1]).length by simp, List.take_left,
      List.append_assoc, List.take_left]
  have hnew : (s.2.1.find? (fun p => p.1 == x.1.1.1)).isNone = true := by
    rw [← Bool.not_eq_false, ← has_iff]
    intro hh
    have h1 := hs.only _ hh
    have h2 := h.names
    rw [e] at h1 h2
    rw [List.take_left] at h1
    rw [List.map_append, List.map_cons, List.nodup_append] at h2
    exact h2.2.2 _ h1 _ List.mem_cons_self rfl
  obtain ⟨c, hc'⟩ := h.scans x hx
  unfold passBody
  rw [hf]
  dsimp only
  rw [ite_eq_left hnew, hc']
  simp only [adds, bind, Except.bind]
  refine Runs.yield ?_
  have hsub := adds_suffix c s.1
  rw [List.length_append, List.length_singleton]
  refine ⟨⟨adds_known hs.fns.1 fun k a ha => ?_, fun a ha => (hs.fns.2 a ha).sub hsub⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨y, hy, e⟩ := List.mem_map.mp ha
    cases e
    exact hs.fns.2 _ (Found.name_mem hy)
  · refine hs.sizes.cons fun a ha => ?_
    -- one function has the name
    obtain ⟨y, hy, e'⟩ := List.mem_map.mp ha
    exact sizes_unique h hx hy e'
  · intro y hy
    rw [ht, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact (hs.done y hy).sub (List.suffix_cons _ _)
    · exact Has.head
  · intro l hl
    rw [htk, List.map_append, List.mem_append]
    obtain ⟨v, hv⟩ := hl
    rcases List.mem_cons.mp hv with e' | hv
    · cases e'
      exact .inr List.mem_cons_self
    · exact .inl (hs.only l ⟨v, hv⟩)
  · dsimp only
    rw [ht, List.flatMap_append, List.foldl_append, ← hs.gots, List.flatMap_singleton]
  · exact adds_agree hs.refs (h.refs x hx)
  · intro y hy l hl
    rw [ht, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact (hs.named y hy l hl).sub (adds_suffix _ _)
    · exact adds_has hl
where
  sizes_unique (h : Found spec bs elf lay G R) {x y : Fns} (hx : x ∈ fnsOf spec lay) (hy : y ∈ fnsOf spec lay)
      {a : List Nat} (e : (y.1.1.1, y.2) = (x.1.1.1, a)) : x.2 = a := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    have hi' := hi
    have hj' := hj
    unfold fnsOf at hi' hj'
    simp only [List.length_zip] at hi' hj'
    have hn := List.nodup_iff_injective_getElem.mp h.names
    have key : (⟨j, by rw [List.length_map]; omega⟩ : Fin (spec.codeFns.map (·.1)).length) =
        ⟨i, by rw [List.length_map]; omega⟩ := hn (by
      have := congrArg Prod.fst e
      simpa [fnsOf] using this)
    have : j = i := congrArg Fin.val key
    subst this
    exact congrArg Prod.snd e

theorem pass_later (h : Found spec bs elf lay G R) {a : String × Program} (ha : a ∈ spec.codeFns) {s : St}
    (hs : Part spec lay G R spec.codeFns.length s) : passBody elf a s = .ok (.yield s) := by
  have h1 := has_iff.mp (sizes_all h hs a ha)
  unfold passBody
  split
  · rw [h1]
    rfl
  · rfl

theorem scanK_first (h : Found spec bs elf lay G R) {s : St} (hs : Part spec lay G R 0 s) :
    Runs (scanK spec elf s) (Part spec lay G R spec.codeFns.length) := by
  unfold scanK
  refine Runs.bind (Part spec lay G R spec.codeFns.length) ?_ fun s hs => Runs.pure hs
  refine (Runs.loop' (fun p s => match p with
    | [] => Part spec lay G R 0 s
    | _ :: _ => Part spec lay G R spec.codeFns.length s) hs fun p a q s e hP => ?_).mono fun s hP => ?_
  · refine Runs.bind (Part spec lay G R spec.codeFns.length) ?_ fun s hs => Runs.yield ?_
    · cases p with
      | nil =>
        exact Runs.loop' (fun p s => Part spec lay G R p.length s) hP fun p a q s e hs => pass_first h e hs
      | cons _ _ =>
        exact Runs.loop' (fun _ s => Part spec lay G R spec.codeFns.length s) hP fun p a q s e hs =>
          ⟨_, pass_later h (by rw [e]; simp) hs, s, rfl, hs⟩
    · cases p <;> exact hs
  · rw [List.range_succ_eq_map] at hP
    exact hP

theorem scanK_later {s : St} (hs : Part spec lay G R spec.codeFns.length s) :
    ∀ a ∈ spec.codeFns, (s.1.find? (fun p => p.1 == a.1)).isNone = false := fun a ha => has_iff.mp (hs.fns.2 a ha)

/-! ## The items of a table -/

theorem sizeL_snoc (p : List RelroItem) (i : RelroItem) : sizeL (p ++ [i]) = sizeL p + i.size := by simp [sizeL]

/-- The labels of the items `is` that `C` picks, among the names `N`, are in the map; its first part is `m0`. -/
structure Placed (T : List (Label × Nat)) (N : Label → Prop) (C : Label → RelroItem → Prop) (m0 : List (Label × Nat))
    (is : List RelroItem) (m : List (Label × Nat)) : Prop where
  old : m0 <:+ m
  ok : Agree T m
  new : ∀ l, N l → ∀ i ∈ is, C l i → Has m l

theorem Placed.zero {T m0 : List (Label × Nat)} {N : Label → Prop} {C : Label → RelroItem → Prop} (h : Agree T m0) :
    Placed T N C m0 [] m0 := ⟨List.suffix_refl _, h, fun _ _ _ hi => absurd hi List.not_mem_nil⟩

/-- One item more: the map grows by entries that agree, and has the item's label. -/
theorem Placed.step {T m0 m m' : List (Label × Nat)} {N : Label → Prop} {C : Label → RelroItem → Prop}
    {is : List RelroItem} {i : RelroItem} (h : Placed T N C m0 is m) (h1 : m <:+ m') (h2 : Agree T m')
    (h3 : ∀ l, N l → C l i → Has m' l) : Placed T N C m0 (is ++ [i]) m' := by
  refine ⟨h.old.trans h1, h2, fun l hl j hj hc => ?_⟩
  rcases List.mem_append.mp hj with hj | hj
  · exact (h.new l hl j hj hc).sub h1
  · rw [List.mem_singleton.mp hj] at hc
    exact h3 l hl hc

def IsSym (l : Label) (i : RelroItem) : Prop := i = .sym l
def IsAny (l : Label) (i : RelroItem) : Prop := i = .sym l ∨ i = .rel32 l

/-- The loop over a table's items that places the labels that its 8-byte words name (statics, relocated tables). -/
def symBody (N : Label → Bool) (w : Nat → Except String Nat) (i : RelroItem) (s : List (Label × Nat) × Nat) :
    Except String (ForInStep (List (Label × Nat) × Nat)) :=
  match i with
  | .sym l =>
    if ((s.1.find? (fun p => p.1 == l)).isNone && N l) = true then
      match w s.2 with
      | .ok t => pure (.yield ((l, t) :: s.1, s.2 + i.size))
      | _ => pure (.yield (s.1, s.2 + i.size))
    else pure (.yield (s.1, s.2 + i.size))
  | _ => pure (.yield (s.1, s.2 + i.size))

/-- What a step on the word that names `l` at `o` does. -/
theorem sym_step {T : List (Label × Nat)} {N : Label → Bool} {w : Nat → Except String Nat} {l : Label} {m : List (Label × Nat)}
    {o n : Nat} (hN : N l = true → ∃ a, (l, a) ∈ T) (hw : ∀ a, (l, a) ∈ T → w o = .ok a) (hm : Agree T m) :
    ∃ m', (if ((m.find? (fun p => p.1 == l)).isNone && N l) = true then
        match w o with
        | .ok t => (pure (.yield ((l, t) :: m, n)) : Except String (ForInStep (List (Label × Nat) × Nat)))
        | _ => pure (.yield (m, n))
      else pure (.yield (m, n))) = .ok (.yield (m', n)) ∧ m <:+ m' ∧ Agree T m' ∧ (N l = true → Has m' l) := by
  split
  · rename_i hc
    rw [Bool.and_eq_true] at hc
    obtain ⟨a, ha⟩ := hN hc.2
    rw [hw a ha]
    refine ⟨_, rfl, List.suffix_cons _ _, hm.cons fun b hb => ?_, fun _ => Has.head⟩
    have := hw b hb
    rw [hw a ha] at this
    exact Except.ok.inj this
  · rename_i hc
    refine ⟨m, rfl, List.suffix_refl _, hm, fun hl => has_iff.mpr ?_⟩
    rw [hl, Bool.and_true, Bool.not_eq_true] at hc
    exact hc

theorem sym_items {T : List (Label × Nat)} {N : Label → Bool} {w : Nat → Except String Nat} {items : List RelroItem} {va : Nat}
    (hN : ∀ l, N l = true → ∃ a, (l, a) ∈ T)
    (hw : ∀ p l q, items = p ++ .sym l :: q → ∀ a, (l, a) ∈ T → w (va + sizeL p) = .ok a) {m0 : List (Label × Nat)}
    (h0 : Agree T m0) {f : RelroItem → List (Label × Nat) × Nat → Except String (ForInStep (List (Label × Nat) × Nat))}
    (hf : ∀ i s, f i s = symBody N w i s) :
    Runs (forIn items (m0, va) f) fun s => Placed T (fun l => N l = true) IsSym m0 items s.1 := by
  obtain rfl : f = symBody N w := funext fun i => funext fun s => hf i s
  refine (Runs.loop' (fun p s => Placed T (fun l => N l = true) IsSym m0 p s.1 ∧ s.2 = va + sizeL p)
    ⟨Placed.zero h0, by simp [sizeL]⟩ fun p i q s e hs => ?_).mono fun s hs => hs.1
  obtain ⟨m, o⟩ := s
  obtain ⟨hs, rfl⟩ := hs
  have ho : va + sizeL (p ++ [i]) = va + sizeL p + i.size := by rw [sizeL_snoc, Nat.add_assoc]
  unfold symBody
  cases i with
  | sym l =>
    obtain ⟨m', hr, h1, h2, h3⟩ := sym_step (n := va + sizeL p + (RelroItem.sym l).size) (hN l) (hw p l q e) hs.ok
    refine ⟨_, hr, _, rfl, hs.step h1 h2 fun k hk hc => ?_, ho.symm⟩
    cases hc
    exact h3 hk
  | bytes b => exact Runs.yield ⟨hs.step (List.suffix_refl _) hs.ok fun k _ hc => (by cases hc), ho.symm⟩
  | rel32 l => exact Runs.yield ⟨hs.step (List.suffix_refl _) hs.ok fun k _ hc => (by cases hc), ho.symm⟩

/-- The loop over a relocated table's items that places the read-only tables. -/
def anyBody (elf : File) (N : Label → Bool) (va : Nat) (i : RelroItem) (s : List (Label × Nat) × Nat) :
    Except String (ForInStep (List (Label × Nat) × Nat)) :=
  match i with
  | .rel32 l =>
    if (s.1.find? (fun p => p.1 == l)).isNone = true then
      match elf.vaddrToSlice s.2 4 with
      | some b => pure (.yield ((l, ((va : Int) + (BitVec.ofNat 32 (word32 b)).toInt).toNat) :: s.1, s.2 + i.size))
      | _ => pure (.yield (s.1, s.2 + i.size))
    else pure (.yield (s.1, s.2 + i.size))
  | i => symBody N (fun o => elf.resolveGotSlot o) i s

theorem any_items {T : List (Label × Nat)} {N : Label → Bool} {items : List RelroItem} {va : Nat}
    (hN : ∀ l, N l = true → ∃ a, (l, a) ∈ T)
    (hw : ∀ p l q, items = p ++ .sym l :: q → ∀ a, (l, a) ∈ T → elf.resolveGotSlot (va + sizeL p) = .ok a)
    (hr : ∀ p l q, items = p ++ .rel32 l :: q → ∀ a, (l, a) ∈ T →
      ∃ s, elf.vaddrToSlice (va + sizeL p) 4 = some s ∧ ((va : Int) + (BitVec.ofNat 32 (word32 s)).toInt).toNat = a)
    {m0 : List (Label × Nat)} (h0 : Agree T m0)
    {f : RelroItem → List (Label × Nat) × Nat → Except String (ForInStep (List (Label × Nat) × Nat))}
    (hf : ∀ i s, f i s = anyBody elf N va i s) :
    Runs (forIn items (m0, va) f) fun s => Placed T (fun l => N l = true) IsAny m0 items s.1 := by
  obtain rfl : f = anyBody elf N va := funext fun i => funext fun s => hf i s
  refine (Runs.loop' (fun p s => Placed T (fun l => N l = true) IsAny m0 p s.1 ∧ s.2 = va + sizeL p)
    ⟨Placed.zero h0, by simp [sizeL]⟩ fun p i q s e hs => ?_).mono fun s hs => hs.1
  obtain ⟨m, o⟩ := s
  obtain ⟨hs, rfl⟩ := hs
  have ho : va + sizeL (p ++ [i]) = va + sizeL p + i.size := by rw [sizeL_snoc, Nat.add_assoc]
  unfold anyBody
  cases i with
  | sym l =>
    obtain ⟨m', hr, h1, h2, h3⟩ := sym_step (n := va + sizeL p + (RelroItem.sym l).size) (hN l) (hw p l q e) hs.ok
    refine ⟨_, hr, _, rfl, hs.step h1 h2 fun k hk hc => ?_, ho.symm⟩
    rcases hc with hc | hc <;> cases hc
    exact h3 hk
  | bytes b =>
    exact Runs.yield ⟨hs.step (List.suffix_refl _) hs.ok fun k _ hc => (by rcases hc with hc | hc <;> cases hc), ho.symm⟩
  | rel32 l =>
    dsimp only
    split
    · split
      · rename_i b hb
        refine Runs.yield ⟨hs.step (List.suffix_cons _ _) (hs.ok.cons fun a ha => ?_) fun k _ hc => ?_, ho.symm⟩
        · obtain ⟨b', h1, h2⟩ := hr p l q e a ha
          rw [hb] at h1
          cases h1
          exact h2
        · rcases hc with hc | hc <;> cases hc
          exact Has.head
      · rename_i hb
        refine Runs.yield ⟨hs.step (List.suffix_refl _) hs.ok fun k hk hc => ?_, ho.symm⟩
        rcases hc with hc | hc <;> cases hc
        obtain ⟨a, ha⟩ := hN l hk
        obtain ⟨b', h1, -⟩ := hr p l q e a ha
        exact absurd h1 (hb b')
    · rename_i hc'
      refine Runs.yield ⟨hs.step (List.suffix_refl _) hs.ok fun k hk hc => ?_, ho.symm⟩
      rcases hc with hc | hc <;> cases hc
      exact has_iff.mpr (by simpa using hc')

/-! ## The loops over the tables -/

abbrev Tab := Label × List RelroItem

/-- Each table of `ts` gives its labels. -/
theorem tables_loop {T : List (Label × Nat)} {N : Label → Prop} {C : Label → RelroItem → Prop} {ts : List (Tab × Nat)}
    {body : Tab × Nat → List (Label × Nat) → Except String (ForInStep (List (Label × Nat)))}
    (hb : ∀ t ∈ ts, ∀ m, Agree T m → Runs (body t m) fun s => ∃ m', s = .yield m' ∧ Placed T N C m t.1.2 m')
    {m0 : List (Label × Nat)} (h0 : Agree T m0) :
    Runs (forIn ts m0 body) fun m => m0 <:+ m ∧ Agree T m ∧ ∀ t ∈ ts, ∀ l, N l → ∀ i ∈ t.1.2, C l i → Has m l := by
  refine Runs.loop' (fun (p : List (Tab × Nat)) m => m0 <:+ m ∧ Agree T m ∧ ∀ t ∈ p, ∀ l, N l → ∀ i ∈ t.1.2, C l i → Has m l)
    ⟨List.suffix_refl _, h0, fun _ h => absurd h List.not_mem_nil⟩ fun p t q m e hm => ?_
  refine (hb t (by rw [e]; simp) m hm.2.1).mono ?_
  rintro _ ⟨m', rfl, h⟩
  refine ⟨m', rfl, hm.1.trans h.old, h.ok, fun u hu l hl i hi hc => ?_⟩
  rcases List.mem_append.mp hu with hu | hu
  · exact (hm.2.2 u hu l hl i hi hc).sub h.old
  · rw [List.mem_singleton.mp hu] at hi
    exact h.new l hl i hi hc

/-- One pass over the relocated tables that have an address already. -/
def relBody (spec : X64ElfSpec) (elf : File) (t : Tab) (m : List (Label × Nat)) :
    Except String (ForInStep (List (Label × Nat))) :=
  match m.find? (fun p => p.1 == t.1) with
  | some (_, va) => do
    let s ← forIn t.2 (m, va) (symBody (fun l => spec.relroSecs.any fun x => x.1 == l) fun o => elf.resolveGotSlot o)
    pure (.yield s.1)
  | none => pure (.yield m)

theorem any_name {β : Type} {ts : List (Label × β)} {l : Label} : (ts.any fun x => x.1 == l) = true ↔ ∃ t ∈ ts, t.1 = l := by
  simp

theorem rel_tab (h : Found spec bs elf lay G R) {l : Label} (hl : (spec.relroSecs.any fun x => x.1 == l) = true) :
    ∃ a, (l, a) ∈ tabs spec lay := by
  obtain ⟨t, ht, rfl⟩ := any_name.mp hl
  obtain ⟨a, ha⟩ := zip_some h.lenRel ht
  exact ⟨a, Found.tab_rel ha⟩

theorem ro_tab (h : Found spec bs elf lay G R) {l : Label} (hl : (spec.rodataSecs.any fun x => x.1 == l) = true) :
    ∃ a, (l, a) ∈ tabs spec lay := by
  obtain ⟨t, ht, rfl⟩ := any_name.mp hl
  obtain ⟨a, ha⟩ := zip_some h.lenRo ht
  exact ⟨a, Found.tab_ro ha⟩

/-- A pass keeps the map and adds each relocated table that a table of the map names. -/
theorem rel_pass (h : Found spec bs elf lay G R) {m0 : List (Label × Nat)} (h0 : Agree (tabs spec lay) m0) :
    Runs (forIn spec.relroSecs m0 (relBody spec elf)) fun m => m0 <:+ m ∧ Agree (tabs spec lay) m ∧
      ∀ t ∈ spec.relroSecs, Has m0 t.1 → ∀ l, (∃ u ∈ spec.relroSecs, u.1 = l) → .sym l ∈ t.2 → Has m l := by
  refine Runs.loop' (fun (p : List Tab) m => m0 <:+ m ∧ Agree (tabs spec lay) m ∧
      ∀ t ∈ p, Has m0 t.1 → ∀ l, (∃ u ∈ spec.relroSecs, u.1 = l) → .sym l ∈ t.2 → Has m l)
    ⟨List.suffix_refl _, h0, fun _ h => absurd h List.not_mem_nil⟩ fun p t q m e hm => ?_
  obtain ⟨h1, h2, h3⟩ := hm
  have ht : t ∈ spec.relroSecs := by rw [e]; simp
  obtain ⟨a, ha⟩ := zip_some h.lenRel ht
  unfold relBody
  cases hf : m.find? (fun p => p.1 == t.1) with
  | none =>
    refine Runs.yield ⟨h1, h2, fun u hu hh l hl hi => ?_⟩
    rcases List.mem_append.mp hu with hu | hu
    · exact h3 u hu hh l hl hi
    · rw [List.mem_singleton.mp hu] at hh
      have := has_iff.mp (hh.sub h1)
      rw [hf] at this
      cases this
  | some v =>
    have hh : Has m t.1 := has_iff.mpr (by rw [hf]; rfl)
    rw [find_of h2 hh (Found.tab_rel ha)] at hf
    cases hf
    refine Runs.bind _ (sym_items (fun l => rel_tab h) (h.relSym (t, a) ha) h2 fun _ _ => rfl) fun s hs => ?_
    refine Runs.yield ⟨h1.trans hs.old, hs.ok, fun u hu hh l hl hi => ?_⟩
    rcases List.mem_append.mp hu with hu | hu
    · exact (h3 u hu hh l hl hi).sub hs.old
    · rw [List.mem_singleton.mp hu] at hi
      exact hs.new l (any_name.mpr hl) _ hi rfl

/-- **After the passes every relocated table has its address.** -/
theorem rel_loop (h : Found spec bs elf lay G R) {D : Label → Prop} {m0 : List (Label × Nat)}
    (h0 : Agree (tabs spec lay) m0) (hD : ∀ l, D l → (∃ u ∈ spec.relroSecs, u.1 = l) → Has m0 l)
    (hR : ∀ t ∈ spec.relroSecs, Reach spec D spec.relroSecs.length t.1)
    {f : Tab → List (Label × Nat) → Except String (ForInStep (List (Label × Nat)))}
    (hf : ∀ t m, f t m = relBody spec elf t m) :
    Runs (forIn spec.relroSecs m0 fun _ m => do
      let s ← forIn spec.relroSecs m f
      if (s.length == m.length) = true then pure (.done s) else pure (.yield s)) fun m =>
        m0 <:+ m ∧ Agree (tabs spec lay) m ∧ ∀ t ∈ spec.relroSecs, Has m t.1 := by
  obtain rfl : f = relBody spec elf := funext fun t => funext fun m => hf t m
  refine (Runs.loopBreak (fun p m => m0 <:+ m ∧ Agree (tabs spec lay) m ∧
      ∀ l, (∃ u ∈ spec.relroSecs, u.1 = l) → Reach spec D p.length l → Has m l)
    (fun m => m0 <:+ m ∧ Agree (tabs spec lay) m ∧ ∀ n l, (∃ u ∈ spec.relroSecs, u.1 = l) → Reach spec D n l → Has m l)
    spec.relroSecs [] ⟨List.suffix_refl _, h0, fun l hl hr => hD l hr hl⟩ fun p a q m e hm => ?_).mono fun m hm => ?_
  · obtain ⟨h1, h2, h3⟩ := hm
    refine Runs.bind _ (rel_pass h h2) fun s hs => ?_
    obtain ⟨g1, g2, g3⟩ := hs
    split
    · -- nothing new: the map is closed
      rename_i hl
      have hl : m = s := g1.eq_of_length (eq_of_beq hl).symm
      subst hl
      refine ⟨_, rfl, .inr ⟨_, rfl, h1, h2, fun n => ?_⟩⟩
      induction n with
      | zero =>
        intro l hl hr
        exact (hD l hr hl).sub h1
      | succ n ih =>
        intro l hl hr
        rcases hr with hr | ⟨t, ht, hr, hi⟩
        · exact ih l hl hr
        · exact g3 t ht (ih t.1 ⟨t, ht, rfl⟩ hr) l hl hi
    · refine ⟨_, rfl, .inl ⟨_, rfl, h1.trans g1, g2, fun l hl hr => ?_⟩⟩
      rw [List.length_append, List.length_singleton] at hr
      rcases hr with hr | ⟨t, ht, hr, hi⟩
      · exact (h3 l hl hr).sub g1
      · exact g3 t ht (h3 t.1 ⟨t, ht, rfl⟩ hr) l hl hi
  · rcases hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨h1, h2, fun t ht => h3 t.1 ⟨t, ht, rfl⟩ (hR t ht)⟩
    · exact ⟨h1, h2, fun t ht => h3 _ t.1 ⟨t, ht, rfl⟩ (hR t ht)⟩

/-! ## The search -/

/-- The entries of a map for the names of a list. -/
theorem lookups {β γ : Type} {T m : List (Label × γ)} (hm : Agree T m) {l : List (Label × β)} {r : List γ}
    (hlen : r.length = l.length) (ht : ∀ x ∈ l.zip r, (x.1.1, x.2) ∈ T) (hh : ∀ a ∈ l, Has m a.1)
    {f : Label × β → Except String γ} (hf : ∀ a v, m.find? (fun p => p.1 == a.1) = some (a.1, v) → f a = .ok v) :
    Runs (l.mapM f) (· = r) :=
  Runs.mapM hlen fun x hx => hf x.1 x.2 (find_of hm (hh _ (List.of_mem_zip hx).1) (ht x hx))

/-- **The search returns the layout**, but for the mark `rodataFold`, which it does not set. -/
theorem search (h : Found spec bs elf lay G R) :
    ∃ d, discoverX64ElfLayout spec bs [] = .ok d ∧ lay = { d with rodataFold := lay.rodataFold } := by
  change Runs (discoverX64ElfLayout spec bs []) fun d => lay = { d with rodataFold := lay.rodataFold }
  unfold discoverX64ElfLayout
  rw [h.parsed]
  refine Runs.bind (elf = ·) ⟨elf, rfl, rfl⟩ ?_
  rintro _ rfl
  -- the functions, by symbol
  refine Runs.bind (FOk spec lay) ?_ fun m hm => ?_
  · refine (Runs.loop' (fun (p : List (String × Program)) m => Agree (codeTab spec lay) m ∧ ∀ a ∈ p, Has m a.1)
      ⟨Agree.nil, fun _ h => absurd h List.not_mem_nil⟩ fun p a q m e hm => ?_)
    obtain ⟨va, ha, -⟩ := zip_at h.lenC e
    obtain ⟨s, hs, hv⟩ := h.syms _ ha
    dsimp only at hs hv ⊢
    split
    · rw [hs]
      refine Runs.yield ⟨hm.1.cons fun b hb => ?_, fun c hc => ?_⟩
      · obtain ⟨y, hy, e'⟩ := List.mem_map.mp hb
        simp only [Prod.mk.injEq] at e'
        obtain ⟨s', hs', hv'⟩ := h.syms y.1 (List.of_mem_zip hy).1
        rw [e'.1, hs] at hs'
        cases hs'
        rw [hv', e'.2]
      · rcases List.mem_append.mp hc with hc | hc
        · exact (hm.2 c hc).sub (List.suffix_cons _ _)
        · rw [List.mem_singleton.mp hc]
          exact Has.head
    · rename_i hn
      refine Runs.yield ⟨hm.1, fun c hc => ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · exact hm.2 c hc
      · rw [List.mem_singleton.mp hc]
        exact has_iff.mpr (by simpa using hn)
  -- the scans
  have h0 : Part spec lay G R 0 (m, [], [], []) :=
    ⟨hm, Agree.nil, by simp, fun l hl => (by obtain ⟨v, hv⟩ := hl; cases hv), rfl, Agree.nil, by simp⟩
  have hscan : ∀ {x : Except String St}, x = scanK spec elf (m, [], [], []) →
      Runs x (Part spec lay G R spec.codeFns.length) := fun e => e ▸ scanK_first h h0
  refine Runs.bind (Part spec lay G R spec.codeFns.length) (hscan ?_) fun s hs => ?_
  · unfold scanK
    refine congrArg (fun x : Except String St => x >>= _) (congrArg (forIn _ _) (funext fun _ => funext fun s => ?_))
    refine congrArg (fun x : Except String St => x >>= _) (congrArg (forIn _ _) (funext fun x => funext fun s => ?_))
    unfold passBody
    dsimp only
    cases s.1.find? (fun p => p.1 == x.1) <;> rfl
  obtain ⟨fm, sm, gm, rm⟩ := s
  -- no function is left for the search in the bytes
  refine Runs.bind (Part spec lay G R spec.codeFns.length) (Runs.loop' (fun _ s => Part spec lay G R spec.codeFns.length s)
    hs fun p a q s e hs => ?_) fun s hs => ?_
  · have hn := scanK_later hs a (by rw [e]; simp)
    dsimp only
    rw [hn]
    exact Runs.yield hs
  clear h0 hm
  obtain ⟨fm, sm, gm, rm⟩ := s
  have hall : (fnsOf spec lay).take spec.codeFns.length = fnsOf spec lay :=
    List.take_of_length_le (by unfold fnsOf; simp only [List.length_zip]; have := h.lenC; omega)
  have hcode : ∀ l, ByCode spec lay R l → Has rm l := fun l ⟨x, hx, hl⟩ => hs.named x (by rw [hall]; exact hx) l hl
  have hg : gm.reverse = lay.gotAddrs := by
    have := hs.gots
    rw [hall, h.gots] at this
    rw [show gm = lay.gotAddrs.reverse from this, List.reverse_reverse]
  dsimp only
  refine Runs.bind (· = lay.codeAddrs) (lookups hs.fns.1 h.lenC (fun x hx => h.code_mem hx) hs.fns.2 fun a v e => ?_) ?_
  · rw [e]
    rfl
  rintro _ rfl
  refine Runs.bind (· = lay.instrSizes) (lookups hs.sizes h.lenS (fun x hx => h.size_mem hx) (sizes_all h hs) fun a v e => ?_) ?_
  · rw [e]
    rfl
  rintro _ rfl
  refine Runs.bind (· = lay.dataAddrs) (lookups hs.refs h.lenDa (fun x hx => Found.tab_da hx)
    (fun a ha => hcode _ (h.data a ha)) fun a v e => ?_) ?_
  · rw [e]
    rfl
  rintro _ rfl
  -- the relocated tables that a static names
  refine Runs.bind _ (tables_loop (N := fun l => (spec.relroSecs.any fun x => x.1 == l) = true) (C := IsSym)
    (T := tabs spec lay) (fun t ht m hm => ?_) hs.refs) fun m1 hm1 => ?_
  · refine Runs.bind _ (sym_items (fun l => rel_tab h) (h.static t ht) hm fun i s => ?_) fun s hs => ?_
    · cases i <;> rfl
    · exact ⟨_, rfl, _, rfl, hs⟩
  obtain ⟨h1, h2, h3⟩ := hm1
  -- those that a relocated table names
  refine Runs.bind _ (rel_loop h h2 (fun l hl hu => ?_) h.relro fun t m => ?_) fun m2 hm2 => ?_
  · rcases hl with hl | ⟨s, hs', hi⟩
    · exact (hcode l hl).sub h1
    · obtain ⟨a, ha⟩ := zip_some h.lenDa hs'
      exact h3 _ ha l (any_name.mpr hu) _ hi rfl
  · unfold relBody
    cases m.find? (fun p => p.1 == t.1) with
    | none => rfl
    | some v =>
      exact congrArg (fun x => x >>= _) (congrArg (forIn t.2 (m, v.2)) (funext fun i => funext fun s => by cases i <;> rfl))
  obtain ⟨g1, g2, g3⟩ := hm2
  refine Runs.bind (· = lay.relroAddrs) (lookups g2 h.lenRel (fun x hx => Found.tab_rel hx) g3 fun a v e => ?_) ?_
  · rw [e]
    rfl
  rintro _ rfl
  -- the read-only tables that a relocated table names
  refine Runs.bind _ (tables_loop (N := fun l => (spec.rodataSecs.any fun x => x.1 == l) = true) (C := IsAny)
    (T := tabs spec lay) (fun t ht m hm => ?_) g2) fun m3 hm3 => ?_
  · refine Runs.bind _ (any_items (fun l => ro_tab h) (h.relSym t ht) (h.rel32 t ht) hm fun i s => ?_) fun s hs => ?_
    · cases i <;> rfl
    · exact ⟨_, rfl, _, rfl, hs⟩
  obtain ⟨k1, k2, k3⟩ := hm3
  refine Runs.bind (· = lay.rodataAddrs) (Runs.mapM h.lenRo fun x hx => ?_) ?_
  · have ha := Found.tab_ro (spec := spec) hx
    have key : Has m3 x.1.1 ∨ (x64UnreadTables spec).contains x.1.1 = true ∧
        findX64BytesInLoads elf x.1.2 (spec.rodataAlign x.1.1) = some x.2 := by
      rcases h.rodata x hx with hc | ⟨t, ht, hi⟩ | hu
      · exact .inl ((((hcode _ hc).sub h1).sub g1).sub k1)
      · obtain ⟨a, hta⟩ := zip_some h.lenRel ht
        have hn : (spec.rodataSecs.any fun y => y.1 == x.1.1) = true := any_name.mpr ⟨x.1, (List.of_mem_zip hx).1, rfl⟩
        rcases hi with hi | hi
        · exact .inl (k3 _ hta _ hn _ hi (.inl rfl))
        · exact .inl (k3 _ hta _ hn _ hi (.inr rfl))
      · exact .inr hu
    cases hf : m3.find? (fun p => p.1 == x.1.1) with
    | some v =>
      rw [find_of k2 (has_iff.mpr (by rw [hf]; rfl)) ha] at hf
      cases hf
      rfl
    | none =>
      rcases key with hk | ⟨hk, hb⟩
      · rw [has_iff, hf] at hk
        cases hk
      · rw [hk, hb]
        rfl
  rintro _ rfl
  have ht := h.tls
  rw [hg]
  split at ht
  · rename_i he
    rw [ite_eq_left he]
    refine ⟨_, rfl, ?_⟩
    rw [Except.ok.inj ht]
  · rename_i he
    rw [ite_eq_right he, ht]
    exact ⟨_, rfl, rfl⟩

#print axioms search

end Wave0.Disc
