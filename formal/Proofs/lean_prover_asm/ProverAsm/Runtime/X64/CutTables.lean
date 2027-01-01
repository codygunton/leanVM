module

public import ProverAsm.Runtime.X64.LoadedBytes
import ProverAsm.Heavy

/-!
# Whole read-only tables, from a specification that has them cut

The checker refuses two sections that share a byte. A linker that merges equal constants puts tables on the same bytes.
A specification can have such tables cut, each up to the place where the next one starts. A label whose place another
label has too keeps no byte.

Here an accepted file gives the WHOLE tables back. For whole tables `W`, each at its address, `wholesOk al spec lay W`
is a check on numbers and bytes only, with no file: the pieces from a table's label on, without a gap, begin with all the
table's bytes, and the address is a multiple of `al` of the label. Then (`wholes_of_verify`), for each table of `W`:

- the full range is in one readable segment that is not writable (`isReadOnly`);
- the file has exactly the table's bytes there (`vaddrToSlice`);
- no relocation writes a byte of the full range (`Quiet`);
- the address has the alignment, and it is the label's address on the host.

`tablesIn_of_cut` is the conclusion of `tablesIn_of_verify`, for the whole tables.

**What the pieces do not give.** `noRelasInRange` of the full range also refuses a relocation of type `NONE`, which writes
nothing, strictly inside. One exactly at a cut passes. A table that goes over a page boundary exactly at a cut is
refused by `wholesOk`: its two pieces could be in two segments.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime

@[expose] public section

/-- Tables with their addresses. -/
abbrev AtAddrs := List ((Label × List UInt8) × Nat)

/-- The bytes from `a` on in the pieces, as long as each starts where the one before ends. It ends at a page boundary
between two pieces. -/
def chain : Nat → AtAddrs → List UInt8
  | _, [] => []
  | a, ((_, b), a') :: r =>
    bif Nat.beq a a' then
      bif b.isEmpty then chain a r
      else bif Nat.beq ((a + b.length) % 4096) 0 then b else b ++ chain (a + b.length) r
    else []

/-- The pieces have the label of `w` at its address, and from there on all its bytes. -/
def startOk (w : (Label × List UInt8) × Nat) : AtAddrs → Bool
  | [] => false
  | t :: r => (t.1.1 == w.1.1 && Nat.beq t.2 w.2 && w.1.2.isPrefixOf (chain w.2 (t :: r))) || startOk w r

/-- **The whole tables `W` are in the cut tables of `spec` at the addresses of `lay`**, with the alignments `al`. -/
def wholesOk (al : Label → Nat) (spec : X64ElfSpec) (lay : X64ElfLayout) (W : AtAddrs) : Bool :=
  W.all fun w ↦ Nat.blt 0 w.1.2.length && Nat.beq (w.2 % al w.1.1) 0 && startOk w (spec.rodataSecs.zip lay.rodataAddrs)

/-- No relocation of the file writes a byte of `[a, a + n)`. -/
def Quiet (f : File) (a n : Nat) : Prop :=
  ∀ r ∈ f.relas, ∀ w, relaWidth f.ehdr.eMachine f.dynsym r = some w → 0 < w → r.offset + w ≤ a ∨ a + n ≤ r.offset

/-- **What an accepted file says of a table with all its bytes**, at the address `w.2`. -/
structure WholeTable (al : Label → Nat) (f : File) (w : (Label × List UInt8) × Nat) : Prop where
  readOnly : f.isReadOnly w.2 w.1.2.length = true
  bytes : ∃ s, f.vaddrToSlice w.2 w.1.2.length = some s ∧ s.data.toList = w.1.2
  quiet : Quiet f w.2 w.1.2.length
  align : w.2 % al w.1.1 = 0

/-- The segment `p`, readable and not writable, has the bytes `bs` at the address `a`. -/
def Has (f : File) (p : Phdr) (a : Nat) (bs : List UInt8) : Prop :=
  p ∈ f.loadSegments ∧ ((p.pFlags &&& PF_R) != 0 && (p.pFlags &&& PF_W) == 0) = true ∧ p.pVaddr ≤ a ∧
    a + bs.length ≤ p.pVaddr + p.pFilesz ∧
    ∀ (i : Nat) (b : UInt8), bs[i]? = some b → f.bytes.data[p.pOffset + (a - p.pVaddr) + i]? = some b

end

public section

variable {f : File} {p q : Phdr} {a : Nat} {bs bs' : List UInt8}

/-! ## One segment -/

theorem bounds_of_disjoint (hd : f.loadSegmentsDisjoint = true) (hp : p ∈ f.loadSegments) :
    p.pFilesz ≤ p.pMemsz ∧ p.pOffset + p.pFilesz ≤ f.bytes.size := by
  unfold File.loadSegmentsDisjoint at hd
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hd).1 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.2, h.1.1.2⟩

/-- Two segments with a byte on one page are the same. -/
theorem seg_unique (hd : f.loadSegmentsDisjoint = true) (hp : p ∈ f.loadSegments) (hq : q ∈ f.loadSegments)
    {x y : Nat} (h1 : p.pVaddr ≤ x) (h2 : x < p.pVaddr + p.pFilesz) (h3 : q.pVaddr ≤ y) (h4 : y < q.pVaddr + q.pFilesz)
    (hxy : x / 4096 = y / 4096) : p = q := by
  have bp := (bounds_of_disjoint hd hp).1
  have bq := (bounds_of_disjoint hd hq).1
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
  by_cases hij : i = j
  · subst hij
    rfl
  · unfold File.loadSegmentsDisjoint at hd
    have h := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hd).2 i (List.mem_range.mpr hi)) j
      (List.mem_range.mpr hj)
    simp only [beq_iff_eq, hij, ite_false, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at h
    have h := of_decide_eq_true h
    simp only [pageAlignUp, pageAlignDown, PAGE_SIZE] at h
    omega

/-- What the checker reads is in one segment. -/
theorem has_of_slice {s : ByteArray} (hr : f.isReadOnly a bs.length = true)
    (hs : f.vaddrToSlice a bs.length = some s) (hb : s.data.toList = bs) : ∃ p, Has f p a bs := by
  unfold File.isReadOnly File.vaddrFlags at hr
  unfold File.vaddrToSlice at hs
  cases hp : f.findLoadSegment a bs.length with
  | none => rw [hp] at hs; cases hs
  | some p =>
    rw [hp] at hr hs
    simp only [Option.map_some] at hr
    dsimp only at hs
    unfold File.findLoadSegment at hp
    have hm := List.mem_of_find?_eq_some hp
    have hc := List.find?_some hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    unfold sliceBytes at hs
    rw [ite_eq_left hc.2] at hs
    cases hs
    refine ⟨p, hm, hr, hc.1.1, hc.1.2, fun i b hi ↦ ?_⟩
    rw [← hb] at hi
    simp only [ByteArray.data_extract, Array.getElem?_toList, Array.getElem?_extract] at hi
    split at hi
    · exact hi
    · cases hi

private theorem has_prefix (h : Has f p a bs) (hb : bs' <+: bs) : Has f p a bs' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hl := hb.length_le
  refine ⟨h1, h2, h3, by omega, fun i b hi ↦ h5 i b ?_⟩
  obtain ⟨t, rfl⟩ := hb
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]

/-- Two pieces, one after the other and not at a page boundary, are in one segment. -/
private theorem has_append (hd : f.loadSegmentsDisjoint = true) (h : Has f p a bs) (h' : Has f q (a + bs.length) bs')
    (h0 : 0 < bs.length) (h0' : 0 < bs'.length) (hpg : (a + bs.length) % 4096 ≠ 0) : Has f p a (bs ++ bs') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨g1, g2, g3, g4, g5⟩ := h'
  obtain rfl := seg_unique hd h1 g1 (x := a + bs.length - 1) (y := a + bs.length) (by omega) (by omega) g3 (by omega)
    (by omega)
  refine ⟨h1, h2, h3, by rw [List.length_append]; omega, fun i b hi ↦ ?_⟩
  by_cases hlt : i < bs.length
  · rw [List.getElem?_append_left hlt] at hi
    exact h5 i b hi
  · rw [List.getElem?_append_right (by omega)] at hi
    have := g5 _ b hi
    rwa [show p.pOffset + (a + bs.length - p.pVaddr) + (i - bs.length) = p.pOffset + (a - p.pVaddr) + i by omega] at this

/-- The bytes of a segment, taken from the file. -/
theorem Has.extract (hd : f.loadSegmentsDisjoint = true) (h : Has f p a bs) :
    (f.bytes.extract (p.pOffset + (a - p.pVaddr)) (p.pOffset + (a - p.pVaddr) + bs.length)).data.toList = bs := by
  obtain ⟨h1, -, h3, h4, h5⟩ := h
  have hsz := (bounds_of_disjoint hd h1).2
  refine List.ext_getElem? fun i ↦ ?_
  simp only [ByteArray.data_extract, Array.getElem?_toList, Array.getElem?_extract]
  split
  · next hi =>
    obtain ⟨b, hb⟩ : ∃ b, bs[i]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [h5 i b hb, hb]
  · next hi =>
    rw [List.getElem?_eq_none]
    have : f.bytes.data.size = f.bytes.size := rfl
    omega

/-- The bytes of a segment, as the checker reads them. -/
private theorem slice_of_has (hd : f.loadSegmentsDisjoint = true) (h : Has f p a bs) (h0 : 0 < bs.length) :
    f.isReadOnly a bs.length = true ∧ ∃ s, f.vaddrToSlice a bs.length = some s ∧ s.data.toList = bs := by
  have he := h.extract hd
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hsz := (bounds_of_disjoint hd h1).2
  have hf : f.findLoadSegment a bs.length = some p := by
    cases hq : f.findLoadSegment a bs.length with
    | none =>
      unfold File.findLoadSegment at hq
      have := List.find?_eq_none.mp hq p h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      omega
    | some q =>
      unfold File.findLoadSegment at hq
      have hc := List.find?_some hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [seg_unique hd h1 (List.mem_of_find?_eq_some hq) (x := a) (y := a) h3 (by omega) hc.1.1 (by omega) rfl]
  have hle : p.pOffset + (a - p.pVaddr) + bs.length ≤ f.bytes.size := by omega
  refine ⟨?_, _, ?_, he⟩
  · unfold File.isReadOnly File.vaddrFlags
    rw [hf]
    exact h2
  · unfold File.vaddrToSlice
    rw [hf]
    dsimp only
    unfold sliceBytes
    rw [ite_eq_left hle]

/-! ## The chain of pieces -/

/-- The pieces that an accepted file gives. -/
private def Pieces (f : File) (c : AtAddrs) : Prop :=
  ∀ t ∈ c, 0 < t.1.2.length → (∃ p, Has f p t.2 t.1.2) ∧ Quiet f t.2 t.1.2.length

private theorem chain_has (hd : f.loadSegmentsDisjoint = true) : ∀ {c : AtAddrs} {a : Nat}, Pieces f c →
    0 < (chain a c).length → (∃ p, Has f p a (chain a c)) ∧ Quiet f a (chain a c).length
  | [], _, _, h => absurd h (Nat.lt_irrefl 0)
  | ((l, b), a') :: r, a, hc, h => by
    have hr : Pieces f r := fun t ht ↦ hc t (List.mem_cons_of_mem _ ht)
    unfold chain at h ⊢
    cases ha : Nat.beq a a' <;> rw [ha] at h
    · exact absurd h (Nat.lt_irrefl 0)
    · obtain rfl := Nat.eq_of_beq_eq_true ha
      cases b with
      | nil => exact chain_has hd hr h
      | cons x xs =>
        obtain ⟨⟨p, hp⟩, hq⟩ := hc _ List.mem_cons_self (Nat.succ_pos xs.length)
        simp only [Bool.cond_true, List.isEmpty_cons, Bool.cond_false] at h ⊢
        cases hg : Nat.beq ((a + (x :: xs).length) % 4096) 0
        · simp only [Bool.cond_false]
          by_cases h0 : 0 < (chain (a + (x :: xs).length) r).length
          · obtain ⟨⟨q, hq'⟩, hw⟩ := chain_has hd hr h0
            refine ⟨⟨p, has_append hd hp hq' (Nat.succ_pos _) h0 (Nat.ne_of_beq_eq_false hg)⟩, fun s hs w he hw0 ↦ ?_⟩
            have g1 := hq s hs w he hw0
            have g2 := hw s hs w he hw0
            rw [List.length_append]
            dsimp only at g1
            omega
          · rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0), List.append_nil]
            exact ⟨⟨p, hp⟩, hq⟩
        · exact ⟨⟨p, hp⟩, hq⟩

private theorem whole_of_start (hd : f.loadSegmentsDisjoint = true) {w : (Label × List UInt8) × Nat}
    (h0 : 0 < w.1.2.length) : ∀ {c : AtAddrs}, Pieces f c → startOk w c = true →
      (∃ t ∈ c, t.1.1 = w.1.1 ∧ t.2 = w.2) ∧ (∃ p, Has f p w.2 w.1.2) ∧ Quiet f w.2 w.1.2.length
  | [], _, h => by cases h
  | t :: r, hc, h => by
    unfold startOk at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have hb := List.isPrefixOf_iff_prefix.mp h3
      obtain ⟨⟨p, hp⟩, hq⟩ := chain_has hd hc (Nat.lt_of_lt_of_le h0 hb.length_le)
      refine ⟨⟨t, List.mem_cons_self, h1, Nat.eq_of_beq_eq_true h2⟩, ⟨p, has_prefix hp hb⟩, fun s hs x he hx ↦ ?_⟩
      have := hq s hs x he hx
      have := hb.length_le
      omega
    · obtain ⟨⟨t', ht, e⟩, h⟩ := whole_of_start hd h0 (fun t ht ↦ hc t (List.mem_cons_of_mem _ ht)) h
      exact ⟨⟨t', List.mem_cons_of_mem _ ht, e⟩, h⟩

/-! ## The accepted file -/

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

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}

private theorem quiet_of_noRelas {n : Nat} (h : f.noRelasInRange a n = true) : Quiet f a n := fun r hr w hw _ ↦ by
  have := List.all_eq_true.mp h r hr
  unfold File.relaTouches at this
  rw [hw] at this
  simpa using this

/-- An accepted file has disjoint segments, and the pieces. -/
private theorem pieces_of_verify (hok : verifyX64Elf spec bs lay = .ok ()) :
    ∃ f, NativeRustc.Binary.Elf64.parse bs = .ok f ∧ f.loadSegmentsDisjoint = true ∧
      Pieces f (spec.rodataSecs.zip lay.rodataAddrs) := by
  have h := verifyX64Elf_bytes hok
  unfold verifyX64ElfBytes at h
  obtain ⟨f, hp, h⟩ := bind_ok h
  have h := of_check (of_check h).2
  have hd : f.loadSegmentsDisjoint = true := by simpa using h.1
  have h := (of_check h.2).2
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, hc, -⟩ := bind_ok h
  refine ⟨f, hp, hd, fun t ht _ ↦ ?_⟩
  refine forIn_all (P := fun x ↦ (∃ p, Has f p x.2 x.1.2) ∧ Quiet f x.2 x.1.2.length) (fun x u r hx ↦ ?_) _ _ _ hc t ht
  obtain ⟨⟨lbl, want⟩, vaddr⟩ := x
  obtain ⟨h1, hx⟩ := of_check hx
  obtain ⟨h2, hx⟩ := of_check hx
  split at hx
  · next slice hsl =>
    split at hx
    · obtain ⟨_, ht, -⟩ := bind_ok hx; cases ht
    · next hne =>
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
      simp only [pure, Except.pure, Except.ok.injEq] at hx
      exact ⟨⟨has_of_slice (by simpa using h1) hsl hne, quiet_of_noRelas (by simpa using h2)⟩, _, hx.symm⟩
  · obtain ⟨_, ht, -⟩ := bind_ok hx; cases ht

/-- **An accepted file has each WHOLE table**: all its bytes, in a read-only segment, that no relocation writes. -/
theorem wholes_of_verify {al : Label → Nat} {W : AtAddrs} (hok : verifyX64Elf spec bs lay = .ok ())
    (h : wholesOk al spec lay W = true) :
    ∃ f, NativeRustc.Binary.Elf64.parse bs = .ok f ∧ ∀ w ∈ W, WholeTable al f w ∧
      ∃ t ∈ spec.rodataSecs.zip lay.rodataAddrs, t.1.1 = w.1.1 ∧ t.2 = w.2 := by
  obtain ⟨f, hp, hd, hc⟩ := pieces_of_verify hok
  refine ⟨f, hp, fun w hw ↦ ?_⟩
  have h := List.all_eq_true.mp h w hw
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h0, ha⟩, hs⟩ := h
  have h0 : 0 < w.1.2.length := Nat.le_of_ble_eq_true h0
  obtain ⟨ht, ⟨p, hp⟩, hq⟩ := whole_of_start hd h0 hc hs
  obtain ⟨s1, s2⟩ := slice_of_has hd hp h0
  exact ⟨⟨s1, s2, hq, Nat.eq_of_beq_eq_true ha⟩, ht⟩

/-- **The checker's own relocation check on the full range**, in a file with no relocation of type `NONE` (width `0`). -/
theorem WholeTable.noRelas {al : Label → Nat} {w : (Label × List UInt8) × Nat} (h : WholeTable al f w)
    (h0 : (f.relas.all fun r ↦ match relaWidth f.ehdr.eMachine f.dynsym r with
      | some n => Nat.blt 0 n
      | none => false) = true) : f.noRelasInRange w.2 w.1.2.length = true := by
  refine List.all_eq_true.mpr fun r hr ↦ ?_
  have hn := List.all_eq_true.mp h0 r hr
  unfold File.relaTouches
  cases hx : relaWidth f.ehdr.eMachine f.dynsym r with
  | none => rw [hx] at hn; cases hn
  | some n =>
    rw [hx] at hn
    simpa using h.quiet r hr n hx (Nat.le_of_ble_eq_true hn)

/-- **Each whole table's label is at the table's address** on the host of the cut layout. -/
theorem whole_addr {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {w : (Label × List UInt8) × Nat}
    (h : ∃ t ∈ spec.rodataSecs.zip lay.rodataAddrs, t.1.1 = w.1.1 ∧ t.2 = w.2) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    (addrOf w.1.1).toNat = w.2 := by
  obtain ⟨t, ht, e1, e2⟩ := h
  rw [← e1, ← e2]
  exact section_addr hX (s := x64RodataFlatSec t.1.1 t.1.2 t.2) (List.mem_append_left X (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))) rfl

/-- **`tablesIn_of_verify` for the whole tables**, from a specification that has them cut. -/
theorem tablesIn_of_cut {al : Label → Nat} {W : AtAddrs} {Lb Rf tp} (hok : verifyX64Elf spec bs lay = .ok ())
    (hX : lay.structuralOkExt spec X = true) (h : wholesOk al spec lay W = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ f, NativeRustc.Binary.Elf64.parse bs = .ok f ∧ TablesIn f (W.map (·.1)) ∧
      ∀ w ∈ W, WholeTable al f w ∧ (addrOf w.1.1).toNat = w.2 := by
  letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨f, hp, hw⟩ := wholes_of_verify hok h
  have key := fun w hm ↦ whole_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX (hw w hm).2
  refine ⟨f, hp, fun t ht ↦ ?_, fun w hm ↦ ⟨(hw w hm).1, key w hm⟩⟩
  obtain ⟨w, hm, rfl⟩ := List.mem_map.mp ht
  rw [key w hm]
  exact ⟨(hw w hm).1.readOnly, (hw w hm).1.bytes⟩

end

#guard_axioms wholes_of_verify
#guard_axioms WholeTable.noRelas
#guard_axioms whole_addr
#guard_axioms tablesIn_of_cut

end ProverAsm.Runtime.X64
