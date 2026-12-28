module

public import ProverAsm.Runtime.FinishSite
public import ProverAsm.Runtime.FixupsTable
public import ProverAsm.Model.Segments.PassFixups
public import ProverX64V3Clmul.Execute.WalkMem.RowsMove
public import ProverX64V3Clmul.Execute.WalkMem.RowsApart
public import ProverX64V3Clmul.Execute.WalkMem.RowChunkProof
import ProverAsm.Heavy

/-!
# A segment's rows after its fixups (x86-64)

`finish` adds a segment's fixups, one after the other, to words of its rows. `RowSetHolds.fixed`: a `RowSet`
that holds the rows `F` holds, after the fixups `l`, `F` with the fixed fields increased.

- `rmws_off`, `rmws_word`: the words of `l` share no byte, so each is increased once and no other byte moves;
- `FixPlace`: where a fixup's word lies: a field of 4 bytes of a row of a table;
- `layRows_spec`: the fixups of a segment's rows in order (`layRow`), by the row's index in its table;
- `fixPlace_of`: `SegFixupsAt`'s addresses are such places.
-/

namespace ProverAsm.Model.Segments

public section

theorem mem_pendOf {own : Nat → Bool} {l : List Nat} {q : Nat × Nat} :
    q ∈ pendOf own l ↔ l[q.1]? = some q.2 ∧ own q.2 = false := by
  obtain ⟨i, c⟩ := q
  unfold pendOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨c', i'⟩, hm, h⟩
    rw [List.mk_mem_zipIdx_iff_getElem?] at hm
    dsimp only at h
    split at h
    · cases h
    · next ho =>
      cases h
      exact ⟨hm, Bool.eq_false_iff.2 ho⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(c, i), List.mk_mem_zipIdx_iff_getElem?.2 h1, by simp [show own c = false from h2]⟩

theorem pendOf_pairwise (own : Nat → Bool) (l : List Nat) :
    (pendOf own l).Pairwise fun q q' ↦ q.1 ≠ q'.1 := by
  induction l using List.reverseRecOn with
  | nil => exact List.Pairwise.nil
  | append_singleton l c ih =>
    rw [pendOf_snoc, List.pairwise_append]
    refine ⟨ih, ?_, fun q hq q' hq' ↦ ?_⟩
    · split
      · exact List.Pairwise.nil
      · exact List.pairwise_singleton _ _
    · split at hq'
      · cases hq'
      · rw [List.mem_singleton.1 hq']
        exact Nat.ne_of_lt (List.getElem?_eq_some_iff.1 (mem_pendOf.1 hq).1).1

/-- **The fixups and the rows of the rows `xs`** (a table and cells each), in order: table `t` has the rows of
`xs` on it; the fixups are the cells that are not the segment's own, each in its row, by the row's index in its
table, and at its place; no two are at one place. -/
theorem layRows_spec (own : Nat → Bool) (xs : List (Nat × List Nat)) :
    (∀ t, (xs.foldl (layRow own) ([], fun _ ↦ 0)).2 t = (xs.filter fun x ↦ x.1 = t).length) ∧
    (∀ f, f ∈ (xs.foldl (layRow own) ([], fun _ ↦ 0)).1 ↔
      ∃ y, (xs.filter fun x ↦ x.1 = f.table)[f.row]? = some y ∧ y.2[f.field]? = some f.cell ∧
        own f.cell = false) ∧
    (xs.foldl (layRow own) ([], fun _ ↦ 0)).1.Pairwise fun f f' ↦
      ¬ (f.table = f'.table ∧ f.row = f'.row ∧ f.field = f'.field) := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨fun _ ↦ rfl, fun f ↦ by simp, List.Pairwise.nil⟩
  | append_singleton xs x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize xs.foldl (layRow own) ([], fun _ ↦ 0) = G at ih ⊢
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨fun t ↦ ?_, fun f ↦ ?_, ?_⟩
    · show setAt G.2 x.1 (G.2 x.1 + 1) t = _
      unfold setAt
      rw [List.filter_append, List.length_append]
      by_cases ht : t = x.1
      · subst ht
        rw [ite_eq_left rfl, h1, List.filter_singleton]
        simp
      · rw [ite_eq_right ht, h1, List.filter_singleton]
        simp [Ne.symm ht]
    · show f ∈ G.1 ++ (pendOf own x.2).map (fun q ↦ (⟨x.1, G.2 x.1, q.1, q.2⟩ : Fixup)) ↔ _
      rw [List.mem_append, h2, List.filter_append, List.mem_map, List.filter_singleton]
      constructor
      · rintro (⟨y, a1, a2⟩ | ⟨q, hq, rfl⟩)
        · exact ⟨y, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 a1).1]; exact a1, a2⟩
        · refine ⟨x, ?_, mem_pendOf.1 hq⟩
          dsimp only
          rw [h1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          simp
      · rintro ⟨y, a1, a2⟩
        rw [List.getElem?_append] at a1
        split at a1
        · exact .inl ⟨y, a1, a2⟩
        · next hlt =>
          right
          by_cases ht : x.1 = f.table
          · have a1 : [x][f.row - (xs.filter fun x ↦ x.1 = f.table).length]? = some y := by
              simpa [ht] using a1
            generalize hz : f.row - (xs.filter fun x ↦ x.1 = f.table).length = z at a1
            obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 a1
            have hl : z < 1 := hl
            obtain rfl : z = 0 := by omega
            have e : x = y := e
            subst e
            refine ⟨(f.field, f.cell), mem_pendOf.2 a2, ?_⟩
            have hr : G.2 x.1 = f.row := by rw [h1, ht]; omega
            dsimp only
            rw [hr, ht]
          · simp [ht] at a1
    · show (G.1 ++ (pendOf own x.2).map (fun q ↦ (⟨x.1, G.2 x.1, q.1, q.2⟩ : Fixup))).Pairwise _
      rw [List.pairwise_append]
      refine ⟨h3, ?_, fun f hf f' hf' ↦ ?_⟩
      · rw [List.pairwise_map]
        exact (pendOf_pairwise own x.2).imp fun h h' ↦ h h'.2.2
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hf'
        rintro ⟨e1, e2, -⟩
        dsimp only at e1 e2
        obtain ⟨y, a1, -⟩ := (h2 f).1 hf
        have := (List.getElem?_eq_some_iff.1 a1).1
        rw [e1, ← h1, ← e2] at this
        exact Nat.lt_irrefl _ this

end

end ProverAsm.Model.Segments

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (inRange_off0 inRange_sub)

/-! ## Read-modify-writes of words that share no byte -/

theorem inRange_word (a : BitVec 64) {i : Nat} (hi : i < 4) : InRange a 4 (a + BitVec.ofNat 64 i) := by
  unfold InRange
  bv_omega

/-- A word after one read-modify-write. -/
theorem wordAt_rmw32 {d : DataMem} {a : BitVec 64} {v δ : Nat} (h : WordAt d a 4 v) :
    WordAt (rmw32 a δ d) a 4 ((v + δ) % 2 ^ 32) := by
  have hb : ∀ i < 4, (rmw32 a δ d).get? (a + BitVec.ofNat 64 i) = some (u32Byte (v + δ) i) := fun i hi ↦ by
    rw [get?_rmw32, ite_eq_left (inRange_word a hi), h.2,
      show (a + BitVec.ofNat 64 i - a).toNat = i by bv_omega]
  exact wordAt_of_digits (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.two_pow_pos 32)) (by decide)) fun i hi ↦ by
    rw [hb i hi, u32Byte_mod _ _ hi]

theorem rmws_off {l : List (BitVec 64 × Nat)} {q : BitVec 64} (h : ∀ x ∈ l, ¬ InRange x.1 4 q) (d : DataMem) :
    (l.foldl (fun d x ↦ rmw32 x.1 x.2 d) d).get? q = d.get? q := by
  induction l generalizing d with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)), get?_rmw32,
      ite_eq_right (h x List.mem_cons_self)]

public section

/-- **Each word is increased once**: after the read-modify-writes `l`, of words that share no byte. -/
theorem rmws_word {l : List (BitVec 64 × Nat)}
    (hp : l.Pairwise fun x y ↦ ∀ p, InRange x.1 4 p → ¬ InRange y.1 4 p) {x : BitVec 64 × Nat} (hx : x ∈ l)
    {v : Nat} {d : DataMem} (h : WordAt d x.1 4 v) :
    WordAt (l.foldl (fun d x ↦ rmw32 x.1 x.2 d) d) x.1 4 ((v + x.2) % 2 ^ 32) := by
  induction l generalizing d with
  | nil => cases hx
  | cons y l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hp
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact WordAt.of_shift (wordAt_rmw32 h) fun i hi ↦
        rmws_off (fun z hz hr ↦ h1 z hz _ (inRange_word _ hi) hr) _
    · refine ih h2 hx (WordAt.of_shift h fun i hi ↦ ?_)
      rw [get?_rmw32, ite_eq_right fun hr ↦ h1 x hx _ hr (inRange_word _ hi)]

/-- A byte of none of the words stays. -/
theorem rmws_same {l : List (BitVec 64 × Nat)} {q : BitVec 64} (h : ∀ x ∈ l, ¬ InRange x.1 4 q) (d : DataMem) :
    (l.foldl (fun d x ↦ rmw32 x.1 x.2 d) d).get? q = d.get? q := rmws_off h d

end

/-! ## The rows -/

@[expose] public section

/-- A place in a `RowSet`'s rows: a table, a row of it, 4 bytes of the row from an offset. -/
structure FixPlace where
  tab : Nat
  row : Nat
  off : Nat

/-- The place's address. -/
def FixPlace.addr (rh : List RowsHdr) (x : FixPlace) : BitVec 64 :=
  rowAddr (tableHdr rh x.tab) (rowBytes.getD x.tab 0) x.row + BitVec.ofNat 64 x.off

/-- The two share no byte: another table, another row, or 4 other bytes. -/
def FixPlace.Off (x y : FixPlace) : Prop :=
  x.tab ≠ y.tab ∨ x.row ≠ y.row ∨ x.off + 4 ≤ y.off ∨ y.off + 4 ≤ x.off

end

public section

/-- A field of a row and a place of the `RowSet` in another row, or at other bytes of it, share no byte. -/
theorem field_off {d : DataMem} {rw : BitVec 64} {rh : List RowsHdr} {F : Nat → List (List (Nat × Nat × Nat))}
    (H : RowSetHolds d rw rh F) (hd : Disjoint (rowSetBlocks rh)) {j i o n : Nat} (hj : j < 6)
    (hi : i < (F j).length) (ho : o + n ≤ rowBytes.getD j 0) {x : FixPlace} (ht : x.tab < 6)
    (hr : x.row < (F x.tab).length) (hx : x.off + 4 ≤ rowBytes.getD x.tab 0)
    (h : j ≠ x.tab ∨ i ≠ x.row ∨ o + n ≤ x.off ∨ x.off + 4 ≤ o) {p : BitVec 64}
    (h1 : InRange (rowAddr (tableHdr rh j) (rowBytes.getD j 0) i + BitVec.ofNat 64 o) n p)
    (h2 : InRange (x.addr rh) 4 p) : False := by
  obtain ⟨hl, H⟩ := H
  have p1 := inRange_sub ho h1
  have p2 := inRange_sub hx h2
  by_cases hne : j ≠ x.tab ∨ i ≠ x.row
  · exact rows_off hl hd hj ht (H j hj).1 (H x.tab ht).1 hi hr hne p1 p2
  · obtain ⟨rfl, rfl⟩ : j = x.tab ∧ i = x.row := by
      constructor
      · by_contra e; exact hne (.inl e)
      · by_contra e; exact hne (.inr e)
    have h : o + n ≤ x.off ∨ x.off + 4 ≤ o := by
      rcases h with h | h | h
      · exact absurd rfl h
      · exact absurd rfl h
      · exact h
    have hs : rowBytes.getD x.tab 0 ≤ 176 := by
      have : ∀ j < 6, rowBytes.getD j 0 ≤ 176 := by decide
      exact this _ ht
    unfold FixPlace.addr at h2
    generalize rowAddr (tableHdr rh x.tab) (rowBytes.getD x.tab 0) x.row = a at h1 h2
    generalize rowBytes.getD x.tab 0 = s at ho hx hs
    obtain ⟨tab, row, off⟩ := x
    dsimp only at *
    unfold InRange at h1 h2
    bv_omega

/-- **A `RowSet`'s rows after fixups of words of its rows**: each field at a fixup's place is increased by it,
every other kept. -/
theorem RowSetHolds.fixed {d : DataMem} {rw : BitVec 64} {rh : List RowsHdr}
    {F F' : Nat → List (List (Nat × Nat × Nat))} (H : RowSetHolds d rw rh F)
    (hd : Disjoint (rowSetBlocks rh)) {L : List (FixPlace × Nat)}
    (hL : ∀ x ∈ L, x.1.tab < 6 ∧ x.1.row < (F x.1.tab).length ∧ x.1.off + 4 ≤ rowBytes.getD x.1.tab 0)
    (hP : L.Pairwise fun x y ↦ x.1.Off y.1)
    (hF : ∀ (j i : Nat) (fs : List (Nat × Nat × Nat)), (F j)[i]? = some fs →
      ∀ f ∈ fs, f.1 + f.2.1 ≤ rowBytes.getD j 0)
    (hF' : ∀ j < 6, ∀ (i : Nat) (fs' : List (Nat × Nat × Nat)), (F' j)[i]? = some fs' →
      ∃ fs, (F j)[i]? = some fs ∧ ∀ f' ∈ fs', ∃ v, (f'.1, f'.2.1, v) ∈ fs ∧
        ((f'.2.2 = v ∧ ∀ x ∈ L, x.1.tab = j → x.1.row = i → f'.1 + f'.2.1 ≤ x.1.off ∨ x.1.off + 4 ≤ f'.1) ∨
          (f'.2.1 = 4 ∧ ∃ δ, (⟨j, i, f'.1⟩, δ) ∈ L ∧ f'.2.2 = (v + δ) % 2 ^ 32)))
    {j : Nat} (hj : j < 6) {i : Nat} {fs' : List (Nat × Nat × Nat)} (hi : (F' j)[i]? = some fs')
    {f : Nat × Nat × Nat} (hf : f ∈ fs') :
    WordAt ((L.map fun x ↦ (x.1.addr rh, x.2)).foldl (fun d x ↦ rmw32 x.1 x.2 d) d)
      (rowAddr (tableHdr rh j) (rowBytes.getD j 0) i + BitVec.ofNat 64 f.1) f.2.1 f.2.2 := by
  obtain ⟨fs, h1, h2⟩ := hF' j hj i fs' hi
  obtain ⟨v, hv, hc⟩ := h2 f hf
  have hil := (List.getElem?_eq_some_iff.1 h1).1
  have hw := (H.2 j hj).2 i fs h1 _ hv
  have hle := hF j i fs h1 _ hv
  dsimp only at hw hle
  rcases hc with ⟨e, hoff⟩ | ⟨e, δ, hm, e'⟩
  · rw [e]
    refine WordAt.of_shift hw fun k hk ↦ rmws_same (fun y hy hr ↦ ?_) _
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨a1, a2, a3⟩ := hL x hx
    refine field_off H hd hj hil hle a1 a2 a3 ?_ (inRange_off0 hk) hr
    by_cases e1 : j = x.1.tab
    · by_cases e2 : i = x.1.row
      · exact .inr (.inr (hoff x hx e1.symm e2.symm))
      · exact .inr (.inl e2)
    · exact .inl e1
  · rw [e, e']
    rw [e] at hw
    refine rmws_word (x := (FixPlace.addr rh ⟨j, i, f.1⟩, δ)) ?_ (List.mem_map.2 ⟨_, hm, rfl⟩) hw
    rw [List.pairwise_map]
    refine hP.imp_of_mem fun {x y} hx hy ho p p1 p2 ↦ ?_
    obtain ⟨a1, a2, a3⟩ := hL x hx
    obtain ⟨b1, b2, b3⟩ := hL y hy
    exact field_off H hd a1 a2 a3 b1 b2 b3 ho p1 p2

/-- **A fixup's address is a place of its segment's rows**, at its count's offset. -/
theorem fixPlace_of {d : DataMem} {o : BitVec 64} {s : ProverAsm.Model.Segments.Segment} {fp ctrl : BitVec 64}
    {t : ProverAsm.Model.Segments.RawTable ProverAsm.Model.Segments.Over} {cp : Nat → BitVec 64}
    {nch : Nat → Nat} {addr : Nat → BitVec 64} {l : List (BitVec 64 × Nat)}
    (hS : SegFixupsAt d o s fp ctrl t cp nch addr l) {rh : List RowsHdr} {N : Nat → Nat}
    (hR : ∀ j < 6, RowsAt d (o + 48#64 + BitVec.ofNat 64 (32 * j)) (tableHdr rh j) (N j)) {i : Nat}
    (hi : i < s.fixups.size) :
    addr i = FixPlace.addr rh ⟨s.fixups[i].table, s.fixups[i].row, countOff s.fixups[i].table s.fixups[i].field⟩ ∧
      countOff s.fixups[i].table s.fixups[i].field + 4 ≤ rowBytes.getD s.fixups[i].table 0 := by
  have ht := (hS.fixup i hi).tableLt
  obtain ⟨h1, h2, dp, len, w8, w16, h3, ha⟩ := hS.count i hi
  have hz : ∀ j < 6, rowSize j = rowBytes.getD j 0 := by decide
  have h4 := countOff_add_four h2
  rw [hz _ ht] at h4
  refine ⟨?_, h4⟩
  rw [ha]
  generalize s.fixups[i] = f at *
  obtain ⟨c1, c2⟩ := hS.chunks f.table ht
  obtain ⟨hO, -, -, hC⟩ := hR f.table ht
  have e : ∀ k n, 48 + 32 * f.table + k = n →
      o + 48#64 + BitVec.ofNat 64 (32 * f.table) + BitVec.ofNat 64 k = o + BitVec.ofNat 64 n := fun k n hn ↦ by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← hn, Nat.add_assoc]
  have p1 := hO.2.1
  have p2 := hO.2.2.1
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, e 8 (56 + 32 * f.table) (by omega)] at p1
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, e 16 (64 + 32 * f.table) (by omega)] at p2
  have ecp : cp f.table = (tableHdr rh f.table).outer.ptr := BitVec.eq_of_toNat_eq (c1.2.symm.trans p1.2)
  have enc : nch f.table = (tableHdr rh f.table).chunks.length := c2.2.symm.trans p2.2
  rw [enc] at h1
  rw [ecp, BitVec.ofNat_add, ← BitVec.add_assoc] at w8
  have hch := (hC _ h1).2.2.1
  have edp : dp = ((tableHdr rh f.table).chunks[f.row / 2 ^ 14]).ptr.toNat := w8.2.symm.trans hch.2
  unfold FixPlace.addr
  dsimp only
  rw [rowAddr_eq (h := tableHdr rh f.table) (i := f.row) h1, edp, hz _ ht, BitVec.ofNat_add, BitVec.ofNat_add,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

end

#guard_axioms RowSetHolds.fixed
#guard_axioms fixPlace_of

end ProverX64V3Clmul.Execute.WalkMem
