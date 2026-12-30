module

public import Elf.X64.HostExt

/-!
# Read-only tables that share bytes

With `X64ElfSpec.shareRodata`, the checker lets two read-only tables share bytes where they agree
(`x64SharedTables`), as a linker that merges equal constants places them. A caller reads here what an accepted layout
still gives for each table, whether or not it shares bytes; `structuralOkExt_layout` gives the address of its label.

- `structuralOkExt_table_byte`: the host has each byte of each table at the table's label plus the byte's offset.
- `structuralOkExt_tablesAgree`: two tables hold the same byte at each address that both cover (`TablesAgree`).
- `structuralOkExt_table_apart`: no byte of a table is a byte of a function, of a GOT slot or of a further section.
- `verifyX64Elf_table_bytes`: an accepted file has each table's bytes at its address, not writable.
- `rodataSections_off`: without the flag, each table is one section with all its bytes.
-/

namespace NativeRustcX64.BinaryBridge

open Kraken NativeRustc.ElfWitness NativeRustcX64

@[expose] public section

/-- Two tables, `bs` at `a` and `bs'` at `a'`, are **compatible**: they hold the same byte at each address that both
cover. Tables that share no byte are compatible. -/
def TablesAgree (a : Nat) (bs : List UInt8) (a' : Nat) (bs' : List UInt8) : Prop :=
  ∀ x, a ≤ x → x < a + bs.length → a' ≤ x → x < a' + bs'.length → bs[x - a]? = bs'[x - a']?

/-- A table's section among `secs` has the byte `b` at the address `x`. -/
def ByteIn (secs : List (FlatSec Instr ConstExpr)) (x : Nat) (b : UInt8) : Prop :=
  ∃ l, ∃ bs : List UInt8, ∃ a i, x64RodataFlatSec l bs a ∈ secs ∧ a + i = x ∧ bs[i]? = some b

/-- The sections that are no table: the functions, the GOT slots and `X`. -/
def X64ElfLayout.otherSections (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) :
    List (FlatSec Instr ConstExpr) :=
  ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).map (fun ((fn, va), szs) => x64CodeFlatSec va fn.2 szs) ++
    lay.gotAddrs.map (fun (sym, va) => x64GotFlatSec sym va) ++ X

end

public section

/-! ## The sections hold each byte of each table -/

private theorem byteIn_cons {s : FlatSec Instr ConstExpr} {secs : List (FlatSec Instr ConstExpr)} {x : Nat} {b : UInt8} :
    ByteIn secs x b → ByteIn (s :: secs) x b
  | ⟨l, bs, a, i, hm, hx, hb⟩ => ⟨l, bs, a, i, List.mem_cons_of_mem _ hm, hx, hb⟩

private theorem insertTable_sorted (t : (_root_.Label × List UInt8) × Nat) :
    ∀ us : List ((_root_.Label × List UInt8) × Nat), us.Pairwise (·.2 ≤ ·.2) → (insertTable t us).Pairwise (·.2 ≤ ·.2)
  | [], _ => List.pairwise_singleton _ _
  | u :: us, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    unfold insertTable
    split
    · next hle =>
      refine .cons (fun v hv => ?_) h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hle
      · exact Nat.le_trans hle (h1 v hv)
    · next hle =>
      refine .cons (fun v hv => ?_) (insertTable_sorted t us h2)
      rcases mem_insertTable.mp hv with rfl | hv
      · omega
      · exact h1 v hv

private theorem sortTables_sorted :
    ∀ ts : List ((_root_.Label × List UInt8) × Nat), (ts.foldr insertTable []).Pairwise (·.2 ≤ ·.2)
  | [] => .nil
  | t :: ts => insertTable_sorted t _ (sortTables_sorted ts)

private theorem prefix_get {xs ys : List UInt8} (h : xs.isPrefixOf ys = true) {i : Nat} {b : UInt8}
    (hb : xs[i]? = some b) : ys[i]? = some b := by
  obtain ⟨zs, rfl⟩ := List.isPrefixOf_iff_prefix.mp h
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hb
  rwa [List.getElem?_append_left hi]

private theorem cutTables_byteIn :
    ∀ (us : List ((_root_.Label × List UInt8) × Nat)) (l : _root_.Label) (c : List UInt8) (a : Nat),
      (((l, c), a) :: us).Pairwise (·.2 ≤ ·.2) →
      ∀ t ∈ ((l, c), a) :: us, ∀ i b, t.1.2[i]? = some b → ByteIn (x64CutTables l c a us) (t.2 + i) b
  | [], l, c, a, _, t, ht, i, b, hb => by
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨l, c, a, i, List.mem_singleton_self _, rfl, hb⟩
  | ((l', bs), a') :: us, l, c, a, hs, t, ht, i, b, hb => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    have hle : a ≤ a' := h1 _ List.mem_cons_self
    have key : ∀ c₁ c₂ : List UInt8,
        (∀ (i : Nat) (b : UInt8), c[i]? = some b → c₁[i]? = some b ∨ ∃ k, a + i = a' + k ∧ c₂[k]? = some b) →
        (∀ (i : Nat) (b : UInt8), bs[i]? = some b → c₂[i]? = some b) →
        ByteIn (x64RodataFlatSec l c₁ a :: x64CutTables l' c₂ a' us) (t.2 + i) b := by
      intro c₁ c₂ hc hbs
      have ih := cutTables_byteIn us l' c₂ a' (by simpa only [List.pairwise_cons] using h2)
      rcases List.mem_cons.mp ht with rfl | ht
      · rcases hc i b hb with h | ⟨k, hk, h⟩
        · exact ⟨l, c₁, a, i, List.mem_cons_self, rfl, h⟩
        · have h := ih _ List.mem_cons_self k b h
          exact byteIn_cons (by simpa only [hk] using h)
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact byteIn_cons (ih _ List.mem_cons_self i b (hbs i b hb))
        · exact byteIn_cons (ih t (List.mem_cons_of_mem _ ht) i b hb)
    have cut : ∀ c₂ : List UInt8, (∀ (k : Nat) (b : UInt8), (c.drop (a' - a))[k]? = some b → c₂[k]? = some b) →
        ∀ (i : Nat) (b : UInt8), c[i]? = some b → (c.take (a' - a))[i]? = some b ∨ ∃ k, a + i = a' + k ∧ c₂[k]? = some b := by
      intro c₂ h i b hb
      by_cases hi : i < a' - a
      · exact .inl (by rwa [List.getElem?_take_of_lt hi])
      · refine .inr ⟨i - (a' - a), by omega, h _ _ ?_⟩
        rw [List.getElem?_drop, show a' - a + (i - (a' - a)) = i by omega, hb]
    unfold x64CutTables
    dsimp only
    split
    · next h => exact key _ _ (cut _ fun k b => prefix_get h) fun _ _ => id
    · split
      · next h => exact key _ _ (cut _ fun _ _ => id) fun k b => prefix_get h
      · exact key _ _ (fun _ _ => .inl) fun _ _ => id

/-- Without the flag, each table is one section with all its bytes. -/
theorem X64ElfLayout.rodataSections_off {spec : X64ElfSpec} (h : spec.shareRodata = false) (lay : X64ElfLayout) :
    lay.rodataSections spec =
      (spec.rodataSecs.zip lay.rodataAddrs).map (fun (rd, va) => x64RodataFlatSec rd.1 rd.2 va) := by
  simp [X64ElfLayout.rodataSections, h]

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- Each byte of each table is in a `.rodata` section, at its address. -/
theorem X64ElfLayout.rodataSections_byteIn (hR : lay.rodataAddrs.length = spec.rodataSecs.length) {j : Nat}
    (hj : j < spec.rodataSecs.length) {i : Nat} {b : UInt8} (hb : spec.rodataSecs[j].2[i]? = some b) :
    ByteIn (lay.rodataSections spec) (lay.rodataAddrs.getD j 0 + i) b := by
  have hj' : j < (spec.rodataSecs.zip lay.rodataAddrs).length := by simp [List.length_zip, hR, hj]
  have hm := List.getElem_mem hj'
  rw [List.getElem_zip] at hm
  rw [show lay.rodataAddrs.getD j 0 = lay.rodataAddrs[j] by simp [List.getD, show j < lay.rodataAddrs.length by omega]]
  unfold X64ElfLayout.rodataSections
  split
  · have hs := mem_sortTables.mpr hm
    have hp := sortTables_sorted (spec.rodataSecs.zip lay.rodataAddrs)
    unfold x64SharedTables
    split
    · next h => rw [h] at hs; cases hs
    · next h =>
      rw [h] at hs hp
      exact cutTables_byteIn _ _ _ _ hp _ hs i b hb
  · exact ⟨_, _, _, i, List.mem_map.mpr ⟨_, hm, rfl⟩, rfl, hb⟩

/-! ## What an accepted layout gives -/

private theorem rodataAddrs_length (hX : lay.structuralOkExt spec X = true) :
    lay.rodataAddrs.length = spec.rodataSecs.length := by
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, decide_eq_true_eq] at hX
  exact hX.1.1.1.1.2

/-- **Each byte of each table at its label**: the host has the byte `i` of table `j` in a placed byte array, at the
address of the table's label plus `i`. -/
theorem X64ElfLayout.structuralOkExt_table_byte (hX : lay.structuralOkExt spec X = true) {j : Nat}
    (hj : j < spec.rodataSecs.length) {i : Nat} {b : UInt8} (hb : spec.rodataSecs[j].2[i]? = some b) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ l, ∃ bs : List UInt8, ∃ k n, Placed [.label l, .byteArray ⟨bs.toArray⟩] k ∧ bs[n]? = some b ∧
      Host.addrOf k + Int64.ofNat n = Kraken.label! spec.rodataSecs[j].1 + Int64.ofNat i := by
  letI : Host := mkX64HostExt spec lay X hX
  obtain ⟨l, bs, a, n, hm, hx, hn⟩ := X64ElfLayout.rodataSections_byteIn (rodataAddrs_length hX) hj hb
  obtain ⟨k, hP, hk⟩ := X64ElfLayout.structuralOkExt_addrOf hX
    (List.mem_append_left X (List.mem_append_right _ (List.mem_append_left _ hm)))
  have h0 := hk 0 (Nat.zero_le _)
  have hl := (X64ElfLayout.structuralOkExt_layout hX).2.1 j hj
  refine ⟨l, bs, k, n, hP, hn, ?_⟩
  rw [hl, ← Int64.ofNat_add, ← hx, Int64.ofNat_add]
  congr 1

private theorem pairwise_mem {α : Type} {R : α → α → Prop} (hR : ∀ x y, R x y → R y x) {xs : List α}
    (h : xs.Pairwise R) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) : x = y ∨ R x y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact .inr (List.pairwise_iff_getElem.mp h i j hi hj hij)
  · exact .inl rfl
  · exact .inr (hR _ _ (List.pairwise_iff_getElem.mp h j i hj hi hij))

/-- **The tables of an accepted layout are compatible**: two of them hold the same byte at each address that both
cover. -/
theorem X64ElfLayout.structuralOkExt_tablesAgree (hX : lay.structuralOkExt spec X = true) {j j' : Nat}
    (hj : j < spec.rodataSecs.length) (hj' : j' < spec.rodataSecs.length) :
    TablesAgree (lay.rodataAddrs.getD j 0) spec.rodataSecs[j].2 (lay.rodataAddrs.getD j' 0) spec.rodataSecs[j'].2 := by
  intro x h1 h2 h3 h4
  have hR := rodataAddrs_length hX
  have e := List.getElem?_eq_getElem (l := spec.rodataSecs[j].2) (i := x - lay.rodataAddrs.getD j 0) (by omega)
  have e' := List.getElem?_eq_getElem (l := spec.rodataSecs[j'].2) (i := x - lay.rodataAddrs.getD j' 0) (by omega)
  obtain ⟨l, bs, a, i, hm, hx, hb⟩ := X64ElfLayout.rodataSections_byteIn hR hj e
  obtain ⟨l', bs', a', i', hm', hx', hb'⟩ := X64ElfLayout.rodataSections_byteIn hR hj' e'
  rw [e, e', ← hb, ← hb']
  have hin : ∀ {s}, s ∈ lay.rodataSections spec → s ∈ lay.rawSectionsExt spec X := fun hs =>
    List.mem_append_left X (List.mem_append_right _ (List.mem_append_left _ hs))
  have hi := (List.getElem?_eq_some_iff.mp hb).1
  have hi' := (List.getElem?_eq_some_iff.mp hb').1
  rcases pairwise_mem (fun _ _ => Or.symm) (X64ElfLayout.structuralOkExt_pairwise hX) (hin hm) (hin hm') with h | h
  · have ha : a = a' := congrArg FlatSec.vaddr h
    have hp := congrArg FlatSec.prog h
    have hbs : bs = bs' := by simpa [x64RodataFlatSec] using (List.cons.inj hp).2
    subst ha hbs
    rw [show i = i' by omega]
  · simp only [x64RodataFlatSec] at h
    omega

/-- **No byte of a table is a byte of another kind of section**: of a function, of a GOT slot or of `X`. -/
theorem X64ElfLayout.structuralOkExt_table_apart (hX : lay.structuralOkExt spec X = true) {j : Nat}
    (hj : j < spec.rodataSecs.length) {s : FlatSec Instr ConstExpr} (hs : s ∈ lay.otherSections spec X) {x : Nat}
    (h1 : lay.rodataAddrs.getD j 0 ≤ x) (h2 : x < lay.rodataAddrs.getD j 0 + spec.rodataSecs[j].2.length) :
    x < s.vaddr ∨ s.vaddr + s.byteLen ≤ x := by
  have e := List.getElem?_eq_getElem (l := spec.rodataSecs[j].2) (i := x - lay.rodataAddrs.getD j 0) (by omega)
  obtain ⟨l, bs, a, i, hm, hx, hb⟩ := X64ElfLayout.rodataSections_byteIn (rodataAddrs_length hX) hj e
  have hi := (List.getElem?_eq_some_iff.mp hb).1
  have hp := X64ElfLayout.structuralOkExt_pairwise hX
  have h : a + bs.length ≤ s.vaddr ∨ s.vaddr + s.byteLen ≤ a := by
    simp only [X64ElfLayout.rawSectionsExt, X64ElfLayout.rawSections, List.pairwise_append] at hp
    obtain ⟨⟨-, ⟨-, -, hG⟩, hC⟩, -, hE⟩ := hp
    simp only [X64ElfLayout.otherSections, List.mem_append] at hs
    rcases hs with (hs | hs) | hs
    · exact (hC s hs _ (List.mem_append_left _ hm)).symm
    · exact hG _ hm s hs
    · exact hE _ (List.mem_append_right _ (List.mem_append_left _ hm)) s hs
  omega

/-! ## What an accepted file gives -/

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

/-- **An accepted file has each read-only table's bytes at the table's address**, in a `PT_LOAD` segment that is not
writable. That the process has the file's bytes there is a fact of the loader. -/
theorem verifyX64Elf_table_bytes {bs : ByteArray} (hok : verifyX64Elf spec bs lay = .ok ()) :
    ∃ elf, NativeRustc.Binary.Elf64.parse bs = .ok elf ∧ ∀ j (hj : j < spec.rodataSecs.length), ∃ slice,
      elf.isReadOnly (lay.rodataAddrs.getD j 0) spec.rodataSecs[j].2.length = true ∧
      elf.vaddrToSlice (lay.rodataAddrs.getD j 0) spec.rodataSecs[j].2.length = some slice ∧
      slice.data.toList = spec.rodataSecs[j].2 := by
  have h := verifyX64Elf_bytes hok
  unfold verifyX64ElfBytes at h
  obtain ⟨elf, hp, h⟩ := bind_ok h
  have h := (of_check (of_check (of_check h).2).2).2
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, hc, -⟩ := bind_ok h
  have key := forIn_all (P := fun x ↦ ∃ slice, elf.isReadOnly x.2 x.1.2.length = true ∧
    elf.vaddrToSlice x.2 x.1.2.length = some slice ∧ slice.data.toList = x.1.2) (fun x u r hx ↦ ?_) _ _ _ hc
  · refine ⟨elf, hp, fun j hj ↦ ?_⟩
    have hlen := rodataAddrs_length (X := []) ((X64ElfLayout.structuralOkExt_nil _ _).trans (verifyX64Elf_structuralOk hok))
    have hjZ : j < (spec.rodataSecs.zip lay.rodataAddrs).length := by simp [hlen, hj]
    have h := key _ (List.getElem_mem hjZ)
    simp only [List.getElem_zip] at h
    rw [show lay.rodataAddrs.getD j 0 = lay.rodataAddrs[j] by simp [List.getD, show j < lay.rodataAddrs.length by omega]]
    exact h
  · obtain ⟨⟨lbl, want⟩, vaddr⟩ := x
    obtain ⟨h1, hx⟩ := of_check hx
    have hx := (of_check hx).2
    split at hx
    · next slice hsl =>
      split at hx
      · obtain ⟨_, ht, -⟩ := bind_ok hx; cases ht
      · next hne =>
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
        simp only [pure, Except.pure, Except.ok.injEq] at hx
        exact ⟨⟨slice, by simpa using h1, hsl, hne⟩, _, hx.symm⟩
    · obtain ⟨_, ht, -⟩ := bind_ok hx; cases ht

end

end NativeRustcX64.BinaryBridge
