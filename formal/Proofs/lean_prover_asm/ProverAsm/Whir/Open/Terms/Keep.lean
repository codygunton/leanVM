module

public import ProverAsm.Contract.Whir.OpenTerms
public import ProverAsm.Whir.Rec.Kit.Objects
import ProverAsm.Bus.X64.Kit
import NativeProver.Transcript.Bytes
import ProverAsm.Heavy

/-!
# The terms in a later memory

An object of the terms stays where its header and the bytes of its blocks do, and it names the same blocks.

- `VecOfAt.words`, `VecOfAt.block`, `VecOfAt.room`: what a `Vec`'s header says of its block. `vecBlock_same`, `VecOfAt.keep`: both later.
- `VecEOf.keep`, `PackedAt.keep`, `PatternAt.keep`, `RingAt.keep`, `patternBlocks_same`, `ringBlocks_same`: the parts.
- `patternsBlocks`, `ringsBlocks`: the blocks of the two vectors whose elements have blocks; `patterns_keep`, `rings_keep`.
- `TermsAt.keep`, `termsBlocks_same`: all of it.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Whir (EsAt)
open ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverAsm.Bus.X64 (wordAt_of_usizeAt)
open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- The blocks of `np` patterns in the `Vec` at `a`, and the `Vec`'s. -/
def patternsBlocks (d : DataMem) (a : BitVec 64) (np : Nat) : List (BitVec 64 × Nat) := vecBlock d a 120 ++ (List.range np).flatMap fun i ↦ patternBlocks d (elemAt d a i)

/-- The blocks of `nr` rings in the `Vec` at `a`, and the `Vec`'s. -/
def ringsBlocks (d : DataMem) (a : BitVec 64) (nr : Nat) : List (BitVec 64 × Nat) := vecBlock d a 120 ++ (List.range nr).flatMap fun i ↦ ringBlocks d (elemAt d a i)

/-- The `n` bytes from `a` in `d` are from `b` in `d'`. -/
def Moves (d d' : DataMem) (a b : BitVec 64) (n : Nat) : Prop := ∀ i < n, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

end

public section

section
variable {d d' : DataMem} {a b : BitVec 64} {n o k : Nat}

theorem Moves.sub (h : Moves d d' a b n) (hk : o + k ≤ n) : Moves d d' (off a o) (off b o) k := fun i hi ↦ by
  rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

theorem Moves.mono (h : Moves d d' a b n) (hk : k ≤ n) : Moves d d' a b k := fun i hi ↦ h i (by omega)

theorem Moves.bytes {bs : List UInt8} (h : Moves d d' a b n) (hl : bs.length ≤ n) (hb : BytesAt d a bs) : BytesAt d' b bs := fun i hi ↦ (h i (by omega)).trans (hb i hi)

theorem Moves.usize {v : Nat} (h : Moves d d' a b 8) (hw : UsizeAt d a v) : UsizeAt d' b v := ⟨hw.1, h.bytes (Nat.le_refl _) hw.2⟩

theorem Moves.word (h : Moves d d' a b 8) : wordOf d' b 8 = wordOf d a 8 := by
  unfold wordOf
  refine congrArg _ (List.map_congr_left fun i hi ↦ ?_)
  rw [h i (List.mem_range.mp hi)]

end

section
variable {α : Type} {d d' : DataMem} {a b p : BitVec 64} {size align n k : Nat} {elem elem' : BitVec 64 → α → Prop} {xs : List α} {bs : List (BitVec 64 × Nat)}

theorem ofNat_toNat' (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The header of a `Vec`.** -/
theorem _root_.ProverAsm.Contract.Whir.VecOfAt.words (h : VecOfAt d a p size align elem xs) :
    wordOf d (off a 8) 8 = p.toNat ∧ wordOf d (off a 16) 8 = xs.length ∧ xs.length ≤ wordOf d a 8 ∧ wordOf d a 8 < 2 ^ 63 := by
  obtain ⟨⟨cap, h0, h1, h2⟩, h3, h4, -⟩ := h
  rw [usize_word h3, usize_word h4, usize_word h0]
  exact ⟨rfl, rfl, h1, h2⟩

theorem _root_.ProverAsm.Contract.Whir.VecOfAt.block (h : VecOfAt d a p size align elem xs) : vecBlock d a size = if wordOf d a 8 = 0 then [] else [(p, size * wordOf d a 8)] := by
  unfold vecBlock
  rw [h.words.1, ofNat_toNat']

theorem _root_.ProverAsm.Contract.Whir.VecOfAt.base (h : VecOfAt d a p size align elem xs) (i : Nat) (hs : size = 120) : elemAt d a i = off p (size * i) := by
  unfold elemAt
  rw [h.words.1, ofNat_toNat', hs]

/-- **The elements are in the `Vec`'s block.** -/
theorem _root_.ProverAsm.Contract.Whir.VecOfAt.held (h : VecOfAt d a p size align elem xs) : Held (vecBlock d a size) p (size * xs.length) := by
  obtain ⟨-, -, h1, -⟩ := h.words
  rw [h.block]
  by_cases h0 : wordOf d a 8 = 0
  · exact .inl (by rw [show xs.length = 0 by omega]; rfl)
  · rw [ite_eq_right h0]
    exact .inr ⟨_, List.mem_singleton_self _, rfl, Nat.mul_le_mul_left _ h1⟩

theorem vecBlock_same (h : Moves d d' a b 24) (size : Nat) : vecBlock d' b size = vecBlock d a size := by
  unfold vecBlock
  rw [(h.mono (by omega)).word, (h.sub (o := 8) (by omega)).word]

theorem elemAt_same (h : Moves d d' a b 24) (i : Nat) : elemAt d' b i = elemAt d a i := by
  unfold elemAt
  rw [(h.sub (o := 8) (by omega)).word]

/-- **A `Vec` later**, each element by itself. -/
theorem _root_.ProverAsm.Contract.Whir.VecOfAt.keep (h : VecOfAt d a p size align elem xs) (he : Moves d d' a b 24) (hx : ∀ i (hi : i < xs.length), elem (off p (size * i)) xs[i] → elem' (off p (size * i)) xs[i]) :
    VecOfAt d' b p size align elem' xs := by
  obtain ⟨⟨cap, h0, h1, h2⟩, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨⟨cap, (he.mono (by omega)).usize h0, h1, h2⟩, (he.sub (by omega)).usize h3, (he.sub (by omega)).usize h4, h5, h6, h7, fun i hi ↦ hx i hi (h8 i hi)⟩

/-- The bytes of element `i`. -/
theorem elem_same (h : VecOfAt d a p size align elem xs) (ho : OwnSame (vecBlock d a size) d d') {i : Nat} (hi : i < xs.length) : Eqs d d' (off p (size * i)) size :=
  (Eqs.ofOwn ho h.held).sub (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi)

/-- **A `Vec` of plain elements later**: no element names a block. -/
theorem vec_keep_plain (h : VecOfAt d a p size align elem xs) (he : Moves d d' a b 24) (ho : OwnSame (vecBlock d a size) d d') (hx : ∀ c x, Eqs d d' c size → elem c x → elem' c x) :
    VecOfAt d' b p size align elem' xs := h.keep he fun _ hi ↦ hx _ _ (elem_same h ho hi)

theorem eAt_keep {x : E} (h : Eqs d d' a 24) (hx : EAt d a x) : EAt d' a x := h.bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes x)) hx

theorem boolAt_keep {b : Bool} (h : Eqs d d' a 1) (hx : BoolAt d a b) : BoolAt d' a b := h.bytes (Nat.le_refl _) hx

theorem factorAt_keep {f : Factor} (h : Eqs d d' a 32) (hx : FactorAt d a f) : FactorAt d' a f := by
  cases f with
  | fixed b => exact ⟨(h.mono (k := 1) (by omega)).bytes (Nat.le_refl _) hx.1, boolAt_keep (h.sub (by omega)) hx.2⟩
  | eq p => exact ⟨(h.mono (k := 1) (by omega)).bytes (Nat.le_refl _) hx.1, eAt_keep (h.sub (by omega)) hx.2⟩

theorem rangeAt_keep {r : Nat × Nat} (h : Moves d d' a b 16) (hx : UsizeAt d a r.1 ∧ UsizeAt d (off a 8) r.2) : UsizeAt d' b r.1 ∧ UsizeAt d' (off b 8) r.2 :=
  ⟨(h.mono (by omega)).usize hx.1, (h.sub (by omega)).usize hx.2⟩

theorem _root_.ProverAsm.Contract.Whir.VecEOf.keep {xs : List E} (h : VecEOf d a xs) (he : Moves d d' a b 24) (ho : OwnSame (vecBlock d a 24) d d') : VecEOf d' b xs :=
  let ⟨p, h⟩ := h
  ⟨p, vec_keep_plain h he ho fun _ _ h hx ↦ eAt_keep h hx⟩

/-- The bytes of packed elements, in the `Vec`'s block. -/
theorem packed_keep {bytes : List UInt8} (h : VecOfAt d a p size align (fun _ (_ : Unit) ↦ True) (List.replicate n ())) (hl : bytes.length = size * n) (he : Moves d d' a b 24)
    (ho : OwnSame (vecBlock d a size) d d') (hb : BytesAt d p bytes) : VecOfAt d' b p size align (fun _ _ ↦ True) (List.replicate n ()) ∧ BytesAt d' p bytes :=
  ⟨h.keep he fun _ _ _ ↦ trivial, (Eqs.ofOwn ho h.held).bytes (by rw [List.length_replicate, hl]) hb⟩

theorem _root_.ProverAsm.Contract.Whir.PackedAt.keep {bytes : List UInt8} (h : PackedAt d a size n bytes) (hl : bytes.length = size * n) (he : Moves d d' a b 24) (ho : OwnSame (vecBlock d a size) d d') :
    PackedAt d' b size n bytes :=
  let ⟨p, h, hb⟩ := h
  ⟨p, packed_keep h hl he ho hb⟩

end

/-! ## The bytes of the packed forms -/

theorem length_flat {α β : Type} {f : α → List β} {n : Nat} (xs : List α) (h : ∀ x ∈ xs, (f x).length = n) : (xs.flatMap f).length = n * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self, ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy), List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem planar8_length (t : Array E) : (planar8 t).length = 192 * (t.size / 8) := by
  unfold planar8
  refine (length_flat (n := 192) _ fun g _ ↦ ?_).trans (by rw [List.length_range])
  refine (length_flat (n := 96) _ fun h _ ↦ ?_).trans rfl
  refine (length_flat (n := 32) _ fun k _ ↦ ?_).trans rfl
  exact (length_flat (n := 8) _ fun i _ ↦ K_length _).trans rfl

theorem pairs8_length (t : Array E) : (pairs8 t).length = 192 * (t.size / 8) := by
  unfold pairs8
  refine (length_flat (n := 192) _ fun g _ ↦ ?_).trans (by rw [List.length_range])
  dsimp only
  rw [List.length_append, List.length_append, length_flat (n := 16) _ fun _ _ ↦ by rw [List.length_append, K_length, K_length],
    length_flat (n := 16) _ fun _ _ ↦ by rw [List.length_append, K_length, K_length], length_flat (n := 16) _ fun _ _ ↦ by rw [List.length_append, K_length, K_length]]
  rfl

theorem lookupTables_length (w : Array E) : ((lookupTables w).flatMap E.toBytes).length = 24 * 259 * (w.size / 8) := by
  rw [length_flatMap NativeProver.Transcript.length_toBytes]
  have : (lookupTables w).length = 259 * (w.size / 8) := by
    unfold lookupTables
    exact (length_flat (n := 259) _ fun c _ ↦ by rw [List.length_append, List.length_map, List.length_range]; rfl).trans (by rw [List.length_range])
  rw [this, Nat.mul_assoc]

theorem nibbleTables_length (w : Array E) : (nibbleTables w).length = 64 * (24 * (w.size / 8)) := by
  unfold nibbleTables
  refine (length_flat (n := 1536) _ fun c _ ↦ ?_).trans (by rw [List.length_range]; omega)
  refine (length_flat (n := 64) _ fun o _ ↦ ?_).trans rfl
  exact (length_flat (n := 32) _ fun h _ ↦ by rw [List.length_map, List.length_range]).trans rfl

/-! ## The patterns and the rings -/

section
variable {d d' : DataMem} {a b : BitVec 64}

theorem ownSame_append {bs bs' : List (BitVec 64 × Nat)} : OwnSame (bs ++ bs') d d' ↔ OwnSame bs d d' ∧ OwnSame bs' d d' :=
  ⟨fun h ↦ ⟨h.sub fun _ hb ↦ List.mem_append_left _ hb, h.sub fun _ hb ↦ List.mem_append_right _ hb⟩, fun h b hb ↦ (List.mem_append.mp hb).elim (h.1 b) (h.2 b)⟩

theorem off_off (x : BitVec 64) (i j : Nat) : off (off x i) j = off x (i + j) := by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem patternBlocks_same (h : Moves d d' a b 120) : patternBlocks d' b = patternBlocks d a := by
  unfold patternBlocks
  rw [vecBlock_same (h.mono (by omega)), vecBlock_same (h.sub (o := 24) (by omega)), vecBlock_same (h.sub (o := 48) (by omega)), vecBlock_same (h.sub (o := 72) (by omega)),
    vecBlock_same (h.sub (o := 96) (by omega))]

theorem ringBlocks_same (h : Moves d d' a b 120) : ringBlocks d' b = ringBlocks d a := by
  unfold ringBlocks
  rw [vecBlock_same (h.mono (by omega)), vecBlock_same (h.sub (o := 24) (by omega)), vecBlock_same (h.sub (o := 56) (by omega)), vecBlock_same (h.sub (o := 80) (by omega))]

theorem _root_.ProverAsm.Contract.Whir.PatternAt.keep {p : Pattern} (h : PatternAt d a p) (he : Moves d d' a b 120) (ho : OwnSame (patternBlocks d a) d d') : PatternAt d' b p := by
  unfold patternBlocks at ho
  simp only [ownSame_append] at ho
  obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩ := ho
  obtain ⟨⟨p1, h1⟩, ⟨p2, h2⟩, h3, h4, ⟨p5, h5⟩⟩ := h
  exact ⟨⟨p1, vec_keep_plain h1 (he.mono (by omega)) o1 fun _ _ h hx ↦ factorAt_keep h hx⟩, ⟨p2, vec_keep_plain h2 (he.sub (by omega)) o2 fun _ _ h hx ↦ h.usize hx⟩,
    h3.keep (planar8_length _) (he.sub (by omega)) o3, h4.keep (pairs8_length _) (he.sub (by omega)) o4, ⟨p5, vec_keep_plain h5 (he.sub (by omega)) o5 fun _ _ h hx ↦ boolAt_keep h hx⟩⟩

theorem _root_.ProverAsm.Contract.Whir.RingAt.keep {r : Ring} (h : RingAt d a r) (he : Moves d d' a b 120) (ho : OwnSame (ringBlocks d a) d d') : RingAt d' b r := by
  unfold ringBlocks at ho
  simp only [ownSame_append] at ho
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := ho
  obtain ⟨⟨⟨p1, h1, b1⟩, ⟨p2, h2, b2⟩, h3⟩, h4, h5, h6, h7⟩ := h
  exact ⟨⟨⟨p1, packed_keep h1 (lookupTables_length _) (he.mono (by omega)) o1 b1⟩, ⟨p2, packed_keep h2 (nibbleTables_length _) (he.sub (by omega)) o2 b2⟩, (he.sub (by omega)).usize h3⟩,
    h4.keep (he.sub (by omega)) o3, h5.keep (he.sub (by omega)) o4, (he.sub (by omega)).usize h6, (he.sub (by omega)).usize h7⟩

end

section
variable {d d' : DataMem} {a p : BitVec 64} {α : Type} {elem : DataMem → BitVec 64 → α → Prop} {blk : DataMem → BitVec 64 → List (BitVec 64 × Nat)} {xs : List α}

/-- **A `Vec` of elements of 120 bytes that name blocks**, later, and its blocks. -/
theorem nested_keep (hk : ∀ b x, elem d b x → Eqs d d' b 120 → OwnSame (blk d b) d d' → elem d' b x) (hb : ∀ b, Eqs d d' b 120 → blk d' b = blk d b) (h : VecOfAt d a p 120 8 (elem d) xs) (he : Eqs d d' a 24)
    (ho : OwnSame (vecBlock d a 120 ++ (List.range xs.length).flatMap fun i ↦ blk d (elemAt d a i)) d d') :
    VecOfAt d' a p 120 8 (elem d') xs ∧ (vecBlock d' a 120 ++ (List.range xs.length).flatMap fun i ↦ blk d' (elemAt d' a i)) = vecBlock d a 120 ++ (List.range xs.length).flatMap fun i ↦ blk d (elemAt d a i) := by
  obtain ⟨o1, o2⟩ := ownSame_append.mp ho
  have hi : ∀ i < xs.length, Eqs d d' (elemAt d a i) 120 := fun i hi ↦ by rw [h.base i rfl]; exact elem_same h o1 hi
  refine ⟨h.keep he fun i hi' hx ↦ hk _ _ hx (elem_same h o1 hi') (o2.sub fun b hb ↦ ?_), ?_⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi', by rw [h.base i rfl]; exact hb⟩
  · rw [vecBlock_same he]
    congr 1
    refine List.flatMap_congr fun i hi' ↦ ?_
    rw [elemAt_same he, hb _ (hi i (List.mem_range.mp hi'))]

theorem patterns_keep {ps : List Pattern} (h : VecOfAt d a p 120 8 (PatternAt d) ps) (he : Eqs d d' a 24) (ho : OwnSame (patternsBlocks d a ps.length) d d') :
    VecOfAt d' a p 120 8 (PatternAt d') ps ∧ patternsBlocks d' a ps.length = patternsBlocks d a ps.length :=
  nested_keep (elem := PatternAt) (blk := patternBlocks) (fun _ _ h he ho ↦ h.keep he ho) (fun _ h ↦ patternBlocks_same h) h he ho

theorem rings_keep {rs : List Ring} (h : VecOfAt d a p 120 8 (RingAt d) rs) (he : Eqs d d' a 24) (ho : OwnSame (ringsBlocks d a rs.length) d d') :
    VecOfAt d' a p 120 8 (RingAt d') rs ∧ ringsBlocks d' a rs.length = ringsBlocks d a rs.length :=
  nested_keep (elem := RingAt) (blk := ringBlocks) (fun _ _ h he ho ↦ h.keep he ho) (fun _ h ↦ ringBlocks_same h) h he ho

end

section
variable {d d' : DataMem} {a : BitVec 64} {T : Terms}

theorem termsBlocks_perm (d : DataMem) (a : BitVec 64) (np nr : Nat) :
    (termsBlocks d a np nr).Perm (vecBlock d a 24 ++ (vecBlock d (off a 24) 16 ++ (patternsBlocks d (off a 48) np ++ (ringsBlocks d (off a 72) nr ++ vecBlock d (off a 96) 1)))) := by
  unfold termsBlocks patternsBlocks ringsBlocks
  refine List.perm_iff_count.mpr fun b ↦ ?_
  simp only [List.count_append]
  omega

/-- The blocks of the terms, by part. -/
theorem mem_termsBlocks {np nr : Nat} {b : BitVec 64 × Nat} : b ∈ termsBlocks d a np nr ↔
    b ∈ vecBlock d a 24 ∨ b ∈ vecBlock d (off a 24) 16 ∨ b ∈ patternsBlocks d (off a 48) np ∨ b ∈ ringsBlocks d (off a 72) nr ∨ b ∈ vecBlock d (off a 96) 1 := by
  rw [(termsBlocks_perm d a np nr).mem_iff]
  simp only [List.mem_append]

/-- **The terms later**, and their blocks. -/
theorem _root_.ProverAsm.Contract.Whir.TermsAt.keep (h : TermsAt d a T) (he : Eqs d d' a 136) (ho : OwnSame (termsBlocks d a T.patterns.length T.rings.length) d d') :
    TermsAt d' a T ∧ termsBlocks d' a T.patterns.length T.rings.length = termsBlocks d a T.patterns.length T.rings.length := by
  obtain ⟨h1, ⟨p2, h2⟩, ⟨p3, h3⟩, ⟨p4, h4⟩, ⟨p5, h5⟩, h6, h7⟩ := h
  have o := fun (L : List (BitVec 64 × Nat)) (hL : ∀ b ∈ L, b ∈ termsBlocks d a T.patterns.length T.rings.length) ↦ ho.sub hL
  have k3 := patterns_keep h3 (he.sub (by omega)) (o _ fun b hb ↦ mem_termsBlocks.mpr (.inr (.inr (.inl hb))))
  have k4 := rings_keep h4 (he.sub (by omega)) (o _ fun b hb ↦ mem_termsBlocks.mpr (.inr (.inr (.inr (.inl hb)))))
  refine ⟨⟨h1.keep (he.mono (by omega)) (o _ fun b hb ↦ mem_termsBlocks.mpr (.inl hb)),
    ⟨p2, vec_keep_plain h2 (he.sub (by omega)) (o _ fun b hb ↦ mem_termsBlocks.mpr (.inr (.inl hb))) fun _ _ h hx ↦ rangeAt_keep h hx⟩, ⟨p3, k3.1⟩, ⟨p4, k4.1⟩,
    ⟨p5, vec_keep_plain h5 (he.sub (by omega)) (o _ fun b hb ↦ mem_termsBlocks.mpr (.inr (.inr (.inr (.inr hb))))) fun _ _ h hx ↦ boolAt_keep h hx⟩, (he.sub (by omega)).usize h6, (he.sub (by omega)).usize h7⟩, ?_⟩
  have e3 := k3.2
  have e4 := k4.2
  unfold patternsBlocks at e3
  unfold ringsBlocks at e4
  rw [vecBlock_same (he.sub (o := 48) (by omega))] at e3
  rw [vecBlock_same (he.sub (o := 72) (by omega))] at e4
  unfold termsBlocks
  rw [List.append_cancel_left e3, List.append_cancel_left e4, vecBlock_same (he.mono (by omega)), vecBlock_same (he.sub (o := 24) (by omega)), vecBlock_same (he.sub (o := 48) (by omega)),
    vecBlock_same (he.sub (o := 72) (by omega)), vecBlock_same (he.sub (o := 96) (by omega))]

end

#guard_axioms TermsAt.keep

end

end ProverAsm.Whir.Open
