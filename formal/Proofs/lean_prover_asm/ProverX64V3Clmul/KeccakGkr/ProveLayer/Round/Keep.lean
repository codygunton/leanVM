module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.CutState
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunCtx
import ProverAsm.Heavy

/-!
# The cuts of `prove_layer` across a change of memory

Each structure of `CutState` speaks of some words of the frame (`…R`, ranges of the code's offsets) and of some heap blocks. It holds in every memory that has the same bytes there:
`Words0.congr`, `Words1.congr`, `Words3.congr`, `Words4.congr`, `FieldOk.congr`, `RoundOk.congr`, `QuadOk.congr`, `TableOk.congr`; and the forms of an element, `ElemAt.congr`, `SplitAt.congr`, `KarAt.congr`.

`FrB m0 R q`: the byte `q` is one of the frame's in the ranges `R`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees (toF WRow zeroRow TailStateW)
open ProverX64V3Clmul.Field.Powers (F192At)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)

@[expose] public section

/-- **A byte of the frame in the ranges `R`** of the code's offsets. -/
def FrB (m0 : MachineData) (R : List (Nat × Nat)) (q : BitVec 64) : Prop := ∃ ab ∈ R, ∃ j, ab.1 ≤ j ∧ j < ab.2 ∧ q = lf m0 j

/-- The word at `o` is in one of the ranges. -/
def inR (R : List (Nat × Nat)) (o n : Nat) : Bool := R.any fun ab ↦ decide (ab.1 ≤ o) && decide (o + n ≤ ab.2)

/-- Each range of `R` is in one of `R'`. -/
def subR (R R' : List (Nat × Nat)) : Bool := R.all fun ab ↦ inR R' ab.1 (ab.2 - ab.1)

/-- The bytes that the two memories have alike. -/
def Same (X : BitVec 64 → Prop) (d d' : DataMem) : Prop := ∀ q, X q → d'.get? q = d.get? q

/-- The bytes of the blocks `L`. -/
def BlB (L : List Region) (q : BitVec 64) : Prop := ∃ b ∈ L, InRange b.1 b.2 q

abbrev words0R : List (Nat × Nat) := [(1968, 1976), (592, 608), (1072, 1080), (320, 328), (1088, 1104)]
abbrev words1R : List (Nat × Nat) := [(24, 32), (152, 160), (560, 568)]
abbrev words3R : List (Nat × Nat) := [(8, 16), (312, 320), (344, 352), (1552, 1568), (1576, 1592), (1416, 1456), (992, 1000)]
abbrev fieldR : List (Nat × Nat) := [(1560, 1576), (1592, 1624), (1640, 1648)]
abbrev words4R : List (Nat × Nat) := [(832, 840), (680, 696), (1136, 1152), (1160, 1176), (1184, 1200)]
abbrev roundR : List (Nat × Nat) := [(1152, 1160), (1176, 1184), (1200, 1216)]
abbrev quadR : List (Nat × Nat) := [(704, 705), (608, 624), (1216, 1224), (896, 912), (416, 424), (1472, 1488), (432, 448), (464, 480), (928, 944), (240, 256), (1824, 1840), (1392, 1408), (1056, 1072), (1872, 1888), (864, 880), (816, 832), (1040, 1056)]
abbrev tableR : List (Nat × Nat) := [(848, 856), (656, 664), (584, 592), (984, 992), (800, 808), (288, 296), (456, 464), (32, 40), (64, 72), (160, 168), (1408, 1416)]

end

public section

variable {m0 m m' : MachineData} {d d' : DataMem} {R R' : List (Nat × Nat)}

theorem inRange_at {b : BitVec 64} {i n : Nat} (h : i < n) : InRange b n (b + BitVec.ofNat 64 i) := by
  show (b + BitVec.ofNat 64 i - b).toNat < n
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

theorem lf_add (m0 : MachineData) (o n : Nat) : lf m0 o + BitVec.ofNat 64 n = lf m0 (o + n) := by
  unfold lf
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem Same.mono {X Y : BitVec 64 → Prop} (h : Same X d d') (hY : ∀ q, Y q → X q) : Same Y d d' := fun q hq ↦ h q (hY q hq)

theorem inR_byte {o n : Nat} (h : inR R o n = true) {i : Nat} (hi : i < n) : FrB m0 R (lf m0 (o + i)) := by
  obtain ⟨ab, hab, h⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact ⟨ab, hab, o + i, by omega, by omega, rfl⟩

theorem FrB.sub (hs : subR R R' = true) {q : BitVec 64} (h : FrB m0 R q) : FrB m0 R' q := by
  obtain ⟨ab, hab, j, h1, h2, rfl⟩ := h
  have := inR_byte (m0 := m0) (List.all_eq_true.1 hs ab hab) (i := j - ab.1) (by omega)
  rwa [show ab.1 + (j - ab.1) = j by omega] at this

/-- A word with the same bytes. -/
theorem wordSame {X : BitVec 64 → Prop} (hd : Same X d d') {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) (hX : ∀ i < n, X (a + BitVec.ofNat 64 i)) :
    WordAt d' a n v := h.of_agree fun i hi ↦ hd _ (hX i hi)

/-- A word of the frame with the same bytes. -/
theorem fwSame (hd : Same (FrB m0 R) d d') {o n v : Nat} (ho : inR R o n = true) (h : WordAt d (lf m0 o) n v) : WordAt d' (lf m0 o) n v :=
  wordSame hd h fun i hi ↦ by rw [lf_add]; exact inR_byte ho hi

/-- The same bytes of an element's three words. -/
theorem elemSame {X : BitVec 64 → Prop} (hd : Same X d d') {p : BitVec 64} {x : E} (h : ElemAt d p x) (hX : ∀ i < 24, X (p + BitVec.ofNat 64 i)) : ElemAt d' p x := by
  have w : ∀ {o : Nat} {v : BitVec 64}, o + 8 ≤ 24 → KeccakF.WordAt d (p + BitVec.ofNat 64 o) v → KeccakF.WordAt d' (p + BitVec.ofNat 64 o) v := fun {o v} ho hw i hi ↦ by
    refine (hd _ ?_).trans (hw i hi)
    rw [List.length_map, List.length_range] at hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hX _ (by omega)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, w (o := 8) (by decide) h2, w (o := 16) (by decide) h3⟩
  have := w (o := 0) (by decide) (by rw [BitVec.add_zero]; exact h1)
  rwa [BitVec.add_zero] at this

theorem ElemAt.congr (hd : Same (FrB m0 R) d d') {o : Nat} {x : E} (ho : inR R o 24 = true) (h : ElemAt d (lf m0 o) x) : ElemAt d' (lf m0 o) x :=
  elemSame hd h fun i hi ↦ by rw [lf_add]; exact inR_byte ho hi

theorem wordSame8 (hd : Same (FrB m0 R) d d') {o v : Nat} (ho : inR R (o + 8) 8 = true) (h : WordAt d (lf m0 o + 8#64) 8 v) : WordAt d' (lf m0 o + 8#64) 8 v := by
  rw [show lf m0 o + 8#64 = lf m0 (o + 8) from lf_add m0 o 8] at h ⊢
  exact fwSame hd ho h

theorem SplitAt.congr (hd : Same (FrB m0 R) d d') {lo hi : Nat} {x : E} (h1 : inR R lo 8 = true) (h2 : inR R (lo + 8) 8 = true) (h3 : inR R hi 8 = true)
    (h : SplitAt d (lf m0 lo) (lf m0 hi) x) : SplitAt d' (lf m0 lo) (lf m0 hi) x :=
  ⟨fwSame hd h1 h.1, wordSame8 hd h2 h.2.1, fwSame hd h3 h.2.2⟩

theorem KarAt.congr (hd : Same (FrB m0 R) d d') {lo mid cr : Nat} {x : E}
    (ho : (inR R lo 8 && inR R (lo + 8) 8 && inR R mid 8 && inR R (mid + 8) 8 && inR R cr 8 && inR R (cr + 8) 8) = true)
    (h : KarAt d (lf m0 lo) (lf m0 mid) (lf m0 cr) x) : KarAt d' (lf m0 lo) (lf m0 mid) (lf m0 cr) x := by
  simp only [Bool.and_eq_true] at ho
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩ := ho
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨fwSame hd o1 h1, wordSame8 hd o2 h2, fwSame hd o3 h3, wordSame8 hd o4 h4, fwSame hd o5 h5, wordSame8 hd o6 h6⟩

theorem elemsSame {X : BitVec 64 → Prop} (hd : Same X d d') {p : BitVec 64} {n : Nat} {f : Nat → E} (h : ElemsAt d p n f) (hX : ∀ i < 24 * n, X (p + BitVec.ofNat 64 i)) :
    ElemsAt d' p n f := fun i hi ↦ elemSame hd (h i hi) fun j hj ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hX _ (by omega)

theorem wordsSame {X : BitVec 64 → Prop} (hd : Same X d d') {p : BitVec 64} {n : Nat} {f : ℕ → ℕ} (h : Layer.RoundAdd.WordsAt d p n f) (hX : ∀ i < 8 * n, X (p + BitVec.ofNat 64 i)) :
    Layer.RoundAdd.WordsAt d' p n f := ⟨h.1, fun j hj ↦ wordSame hd (h.2 j hj) fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hX _ (by omega)⟩

theorem skipWordsSame {X : BitVec 64 → Prop} (hd : Same X d d') {p : BitVec 64} {n : Nat} {f : ℕ → BitVec 64} (h : Skip.WordsAt d p n f) (hX : ∀ i < 8 * n, X (p + BitVec.ofNat 64 i)) :
    Skip.WordsAt d' p n f := fun j hj ↦ wordSame hd (h j hj) fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hX _ (by omega)

/-- A byte of a block that the list has. -/
theorem blB_of {L : List Region} {p : BitVec 64} {n : Nat} (h : (p, n) ∈ L) {i : Nat} (hi : i < n) : BlB L (p + BitVec.ofNat 64 i) :=
  ⟨_, h, inRange_at hi⟩

variable {a : LayerArgs}

theorem Words0.congr {P : Ptrs1} (h : Words0 a m0 P m) (hd : Same (FrB m0 words0R) m.dmem m'.dmem) : Words0 a m0 P m' :=
  ⟨fwSame hd (by decide) h.1, fwSame hd (by decide) h.2, fwSame hd (by decide) h.3, fwSame hd (by decide) h.4, fwSame hd (by decide) h.5, fwSame hd (by decide) h.6,
    fwSame hd (by decide) h.7⟩

theorem Words1.congr [Kraken.Labels] (h : Words1 a m0 m) (hd : Same (FrB m0 words1R) m.dmem m'.dmem) : Words1 a m0 m' :=
  ⟨fwSame hd (by decide) h.1, fwSame hd (by decide) h.2, fwSame hd (by decide) h.3⟩

theorem Words3.congr {P : Ptrs2} {x : LayerState} (h : Words3 a m0 P x m) (hx : x.rs.length ≤ a.claim.point.length) (hd : Same (FrB m0 words3R) m.dmem m'.dmem)
    (hp : Same (InRange P.point (24 * a.claim.point.length)) m.dmem m'.dmem) : Words3 a m0 P x m' where
  packW := fwSame hd (by decide) h.packW
  sumsCap := fwSame hd (by decide) h.sumsCap
  polys := fwSame hd (by decide) h.polys
  basis := ⟨fwSame hd (by decide) h.basis.1, fwSame hd (by decide) h.basis.2⟩
  toField := ⟨fwSame hd (by decide) h.toField.1, fwSame hd (by decide) h.toField.2⟩
  s := h.s.congr hd (by decide) (by decide) (by decide)
  pointCap := fwSame hd (by decide) h.pointCap
  point := fwSame hd (by decide) h.point
  nRs := fwSame hd (by decide) h.nRs
  rs := elemsSame hp h.rs fun i hi ↦ inRange_at (by omega)

theorem Words4.congr {P : Ptrs3} (h : Words4 m0 P m) (hd : Same (FrB m0 words4R) m.dmem m'.dmem) : Words4 m0 P m' :=
  ⟨fwSame hd (by decide) h.1, ⟨fwSame hd (by decide) h.2.1, fwSame hd (by decide) h.2.2⟩, ⟨fwSame hd (by decide) h.3.1, fwSame hd (by decide) h.3.2⟩,
    ⟨fwSame hd (by decide) h.4.1, fwSame hd (by decide) h.4.2⟩, ⟨fwSame hd (by decide) h.5.1, fwSame hd (by decide) h.5.2⟩⟩

/-- The blocks of the `PowerField` and the weights. -/
@[expose] def fieldBl (P : Ptrs2) : List Region := [(P.basis, 147456), (P.toField, 147456), (P.polys, 38400)]

theorem FieldOk.congr {P : Ptrs2} {s : E} (h : FieldOk a m0 P s m) (hd : Same (FrB m0 fieldR) m.dmem m'.dmem) (hb : Same (BlB (fieldBl P)) m.dmem m'.dmem) :
    FieldOk a m0 P s m' := by
  obtain ⟨⟨f1, f2, f3, f4, f5, f6, f7⟩, h2, h3, h4⟩ := h
  have u : ∀ {o v : Nat}, inR fieldR (1552 + o) 8 = true → UsizeAt m.dmem (lf m0 1552 + BitVec.ofNat 64 o) v → UsizeAt m'.dmem (lf m0 1552 + BitVec.ofNat 64 o) v := fun ho hu ↦
    ⟨hu.1, fun i hi ↦ (hd _ (by rw [lf_add, lf_add]; exact inR_byte ho (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi))).trans (hu.2 i hi)⟩
  have w : ∀ {o v : Nat}, inR fieldR (1552 + o) 8 = true → WordAt m.dmem (lf m0 1552 + BitVec.ofNat 64 o) 8 v → WordAt m'.dmem (lf m0 1552 + BitVec.ofNat 64 o) 8 v := fun ho hu ↦ by
    rw [lf_add] at hu ⊢
    exact fwSame hd ho hu
  refine ⟨⟨u (o := 8) (by decide) f1, u (o := 16) (by decide) f2, wordsSame hd f3 fun i hi ↦ ?_, w (o := 88) (by decide) f4,
    wordsSame hb f5 fun i hi ↦ blB_of (n := 147456) (by simp [fieldBl]) (by omega), f6, f7⟩, fwSame hd (by decide) h2,
    elemsSame hb h3 fun i hi ↦ blB_of (n := 147456) (by simp [fieldBl]) (by omega), fun j hj ↦ skipWordsSame hb (h4 j hj) fun i hi ↦ ?_⟩
  · rw [show lf m0 1552 + 48#64 = lf m0 1600 from lf_add m0 1552 48, lf_add]
    exact ⟨(1592, 1624), by simp, 1600 + i, by omega, by omega, rfl⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact blB_of (n := 38400) (by simp [fieldBl]) (by omega)

/-- The blocks of the `Round`. -/
@[expose] def roundBl (P : Ptrs3) : List Region := [(P.eval, 442368), (P.split, 115200), (P.consts, 38400)]

theorem RoundOk.congr {P : Ptrs3} {s : E} (h : RoundOk a m0 P s m) (hd : Same (FrB m0 roundR) m.dmem m'.dmem) (hb : Same (BlB (roundBl P)) m.dmem m'.dmem) :
    RoundOk a m0 P s m' where
  lens := ⟨fwSame hd (by decide) h.lens.1, fwSame hd (by decide) h.lens.2.1, fwSame hd (by decide) h.lens.2.2⟩
  field := fwSame hd (by decide) h.field
  eval := elemsSame hb h.eval fun i hi ↦ blB_of (n := 442368) (by simp [roundBl]) (by omega)
  split := wordsSame hb h.split fun i hi ↦ blB_of (n := 115200) (by simp [roundBl]) (by omega)
  consts := wordsSame hb h.consts fun i hi ↦ blB_of (n := 38400) (by simp [roundBl]) (by omega)

theorem QuadOk.congr {q : Option ProverAsm.Model.KeccakGkr.Layer.Quad} (h : QuadOk m0 q m) (hd : Same (FrB m0 quadR) m.dmem m'.dmem) : QuadOk m0 q m' where
  flag := fwSame hd (by decide) h.flag
  some x hx := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.some x hx
    exact ⟨h1.congr hd (by decide) (by decide) (by decide), h2.congr hd (by decide) (by decide) (by decide), h3.congr hd (by decide), h4.congr hd (by decide), h5.congr hd (by decide),
      h6.congr hd (by decide)⟩

theorem rowsSame {X : BitVec 64 → Prop} (hd : Same X d d') {p : BitVec 64} {A : Array WRow} {n : Nat} (h : RowsAt d p A n) (hX : ∀ i < 38400 * n, X (p + BitVec.ofNat 64 i)) :
    RowsAt d' p A n := fun z hz ↦ wordsSame hd (h z hz) fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hX _ (by omega)

/-- The table's words in the frame and its rows with the same bytes. -/
theorem TableOk.congr {h : Bool} {tw : TailStateW} {pads : Array WRow} (H : TableOk a m0 h tw pads m) (hd : Same (FrB m0 tableR) m.dmem m'.dmem)
    (hr : Same (InRange (half a h).1 (38400 * tw.layout.len)) m.dmem m'.dmem) (hp : Same (InRange a.pads.1 76800) m.dmem m'.dmem) : TableOk a m0 h tw pads m' where
  src := ⟨fwSame hd (by decide) H.src.1, fwSame hd (by decide) H.src.2⟩
  dst := ⟨fwSame hd (by decide) H.dst.1, fwSame hd (by decide) H.dst.2⟩
  room := H.room
  live := H.live
  layout := ⟨fwSame hd (by decide) H.layout.1, fwSame hd (by decide) H.layout.2.1, fwSame hd (by decide) H.layout.2.2.1, fwSame hd (by decide) H.layout.2.2.2⟩
  rows := rowsSame hr H.rows fun _ hi ↦ inRange_at hi
  padWords := ⟨fwSame hd (by decide) H.padWords.1, fwSame hd (by decide) H.padWords.2.1, fwSame hd (by decide) H.padWords.2.2⟩
  padRows := rowsSame hp H.padRows fun _ hi ↦ inRange_at hi

/-- **The frame's bytes off what a stretch writes**: from the kit's state, whose ranges `dr` are the code's offsets and `16`. -/
theorem LSt.sameFr [Kraken.Labels] {c : LCall} (h0 : c.m0 = m0) {r : Nat} {X : BitVec 64 → Prop} {dr : List (Nat × Nat)} {σ : RtState}
    (h : LSt c.dc r X dr m σ m') (hR : (R.all fun ab ↦ decide (ab.2 + 16 ≤ 74480) && dr.all fun cd ↦ decide (ab.2 + 16 ≤ cd.1) || decide (cd.2 ≤ ab.1 + 16)) = true) :
    Same (FrB m0 R) m.dmem m'.dmem := by
  subst h0
  rintro q ⟨ab, hab, j, h1, h2, rfl⟩
  have := List.all_eq_true.1 hR ab hab
  rw [Bool.and_eq_true, decide_eq_true_eq] at this
  rw [lf_eq]
  refine h.frame (j + 16) (by omega) fun cd hcd h' ↦ ?_
  have := List.all_eq_true.1 this.2 cd hcd
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
  omega

/-- The caller's bytes of the kit's state. -/
theorem LSt.sameX [Kraken.Labels] {c : DispKit.DispCtx} {r : Nat} {X : BitVec 64 → Prop} {dr : List (Nat × Nat)} {σ : RtState} (h : LSt c r X dr m σ m') : Same X m.dmem m'.dmem :=
  fun q hq ↦ (h.keep q hq).1

end

#guard_axioms FieldOk.congr
#guard_axioms TableOk.congr
#guard_axioms LSt.sameFr

end ProverX64V3Clmul.KeccakGkr.ProveLayer
