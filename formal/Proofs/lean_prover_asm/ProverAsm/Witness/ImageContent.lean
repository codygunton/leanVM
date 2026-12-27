module

public import ProverAsm.Contract.Prove.ImageReturn
public import ProverAsm.Witness.ImageWindows
public import ProverAsm.Witness.Bits
public import Bridge.Elf.ElfWitness
import ProverAsm.Heavy

/-!
# The combined witness, part 2: one content for each label

Several lists of an image can name one label: two contracts that read the same table, or a table's bytes and a word in
the same object. A memory with all of them exists only if they agree. This module states the check and the memory.

- `Piece`: bytes, a relocated word, a jump table or a `Once` word, at an offset of a label. `pieces I` are the image's.
- `checkAll`: the check of a list. It compares only pieces whose label comes twice.
- `agree`: two pieces are of different labels, do not overlap, or have the same bytes where they do. `agree_sound` gives
  the meaning. `Consistent`: all pieces of a list agree in this sense.
- `imgByte`: the byte at each address of the windows: the first piece that covers it, or `0`. `Holds`: a memory with
  these bytes.
- `fileAt`, `onceAt`: a memory that `Holds` a consistent image has `FileAt`, and each listed `Once` word is `3`.
-/

namespace ProverAsm.Witness.ImageWindows

open NativeRustcX64 ProverAsm.Runtime
open NativeRustc.ElfWitness (labelKey)
open ProverAsm.Witness.Bits
open ProverAsm.Statement (tableAlign)
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-! ## The pieces -/

/-- What a piece holds: bytes, a label's address, or a jump table with these targets. -/
inductive Src where
  | bytes (bs : List UInt8)
  | word (l : Label)
  | rel (ts : List Label)

/-- The size of a piece. -/
def Src.len : Src → Nat
  | .bytes bs => bs.length
  | .word _ => 8
  | .rel ts => 4 * ts.length

/-- The byte `i` of a piece of the object at `tbl`. -/
def Src.byte [Kraken.Labels] (tbl : BitVec 64) : Src → Nat → UInt8
  | .bytes bs, i => bs.getD i 0
  | .word l, i => UInt8.ofNat ((addrOf l).toNat / 256 ^ i)
  | .rel ts, i => UInt8.ofNat (((addrOf (ts.getD (i / 4) "") - tbl).setWidth 32).toNat / 256 ^ (i % 4))

/-- A piece of the object `label`, at the offset `off`. -/
structure Piece where
  label : Label
  off : Nat
  src : Src

/-- The bytes of a `Once` that has not started: the word `3`. -/
def onceNew : List UInt8 := [3, 0, 0, 0]

/-- The pieces of an image. -/
def pieces (I : Image) : List Piece :=
  I.tables.map (fun t ↦ ⟨t.1, 0, .bytes t.2⟩) ++ (I.parts.map (fun p ↦ ⟨p.1, p.2.1, .bytes p.2.2⟩) ++
    (I.slots.map (fun s ↦ ⟨s.1, s.2.1, .word s.2.2⟩) ++ (I.jumps.map (fun j ↦ ⟨j.1, 0, .rel j.2⟩) ++
      I.onces.map fun o ↦ ⟨o.1, o.2, .bytes onceNew⟩)))

/-- The byte `o` of the object `l` is in the piece `p`. -/
def covers (l : Label) (o : Nat) (p : Piece) : Bool :=
  p.label == l && (decide (p.off ≤ o) && decide (o < p.off + p.src.len))

theorem covers_iff {l : Label} {o : Nat} {p : Piece} :
    covers l o p = true ↔ p.label = l ∧ p.off ≤ o ∧ o < p.off + p.src.len := by
  unfold covers
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq]

/-! ## Agreement -/

/-- The bytes of two pieces are the same where the pieces overlap. -/
def sameSrc (o : Nat) (s : Src) (o' : Nat) (s' : Src) : Bool :=
  match s, s' with
  | .bytes a, .bytes b =>
    (a.drop (o' - o)).isPrefixOf (b.drop (o - o')) || (b.drop (o - o')).isPrefixOf (a.drop (o' - o))
  | .word l, .word l' => o == o' && l == l'
  | .rel ts, .rel ts' => o == o' && ts == ts'
  | _, _ => false

/-- The check of two pieces. -/
def agree (p q : Piece) : Bool :=
  !(Nat.beq (labelKey p.label) (labelKey q.label)) || (decide (p.off + p.src.len ≤ q.off) ||
    (decide (q.off + q.src.len ≤ p.off) || sameSrc p.off p.src q.off q.src))

/-- **What the check means**: a byte that both pieces cover is the same in both. -/
def Agrees [Kraken.Labels] (p q : Piece) : Prop :=
  ∀ l o, covers l o p = true → covers l o q = true →
    p.src.byte (addrOf p.label) (o - p.off) = q.src.byte (addrOf q.label) (o - q.off)

theorem prefix_get {a b : List UInt8} (h : a <+: b) {k : Nat} (hk : k < a.length) : a[k]? = b[k]? := by
  obtain ⟨t, rfl⟩ := h
  exact (List.getElem?_append_left hk).symm

theorem sameSrc_byte [Kraken.Labels] {o o' k : Nat} {s s' : Src} {tbl : BitVec 64} (h : sameSrc o s o' s' = true)
    (h1 : o ≤ k) (h2 : k < o + s.len) (h3 : o' ≤ k) (h4 : k < o' + s'.len) :
    s.byte tbl (k - o) = s'.byte tbl (k - o') := by
  cases s with
  | bytes a =>
    cases s' with
    | bytes b =>
      have h2 : k < o + a.length := h2
      have h4 : k < o' + b.length := h4
      have ea : (a.drop (o' - o))[k - max o o']? = a[k - o]? := by
        rw [List.getElem?_drop, show o' - o + (k - max o o') = k - o by omega]
      have eb : (b.drop (o - o'))[k - max o o']? = b[k - o']? := by
        rw [List.getElem?_drop, show o - o' + (k - max o o') = k - o' by omega]
      have la : k - max o o' < (a.drop (o' - o)).length := by rw [List.length_drop]; omega
      have lb : k - max o o' < (b.drop (o - o')).length := by rw [List.length_drop]; omega
      have e : a[k - o]? = b[k - o']? := by
        rw [← ea, ← eb]
        have h : ((a.drop (o' - o)).isPrefixOf (b.drop (o - o')) ||
          (b.drop (o - o')).isPrefixOf (a.drop (o' - o))) = true := h
        rcases (Bool.or_eq_true _ _).mp h with h | h
        · exact prefix_get (List.isPrefixOf_iff_prefix.mp h) la
        · exact (prefix_get (List.isPrefixOf_iff_prefix.mp h) lb).symm
      show a.getD (k - o) 0 = b.getD (k - o') 0
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, e]
    | word _ => exact absurd (show false = true from h) (by decide)
    | rel _ => exact absurd (show false = true from h) (by decide)
  | word l =>
    cases s' with
    | bytes _ => exact absurd (show false = true from h) (by decide)
    | word l' =>
      have h : (o == o' && l == l') = true := h
      obtain ⟨e, e'⟩ := (Bool.and_eq_true _ _).mp h
      rw [beq_iff_eq.mp e, beq_iff_eq.mp e']
    | rel _ => exact absurd (show false = true from h) (by decide)
  | rel ts =>
    cases s' with
    | bytes _ => exact absurd (show false = true from h) (by decide)
    | word _ => exact absurd (show false = true from h) (by decide)
    | rel ts' =>
      have h : (o == o' && ts == ts') = true := h
      obtain ⟨e, e'⟩ := (Bool.and_eq_true _ _).mp h
      rw [beq_iff_eq.mp e, beq_iff_eq.mp e']

theorem agree_sound [Kraken.Labels] {p q : Piece} (h : agree p q = true) : Agrees p q := by
  intro l o hp hq
  obtain ⟨p1, p2, p3⟩ := covers_iff.mp hp
  obtain ⟨q1, q2, q3⟩ := covers_iff.mp hq
  have e : p.label = q.label := p1.trans q1.symm
  unfold agree at h
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · rw [congrArg labelKey e, Nat.beq_refl] at h
    exact absurd h (by decide)
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · have := of_decide_eq_true h
    omega
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · have := of_decide_eq_true h
    omega
  rw [e]
  exact sameSrc_byte h p2 p3 q2 q3

theorem Agrees.refl [Kraken.Labels] (p : Piece) : Agrees p p := fun _ _ _ _ => rfl

theorem Agrees.symm [Kraken.Labels] {p q : Piece} (h : Agrees p q) : Agrees q p := fun l o hq hp => (h l o hp hq).symm

/-- Pieces of labels with different numbers agree. -/
theorem agrees_of_key [Kraken.Labels] {p q : Piece} (h : labelKey p.label ≠ labelKey q.label) : Agrees p q :=
  fun _ _ hp hq => absurd (congrArg labelKey ((covers_iff.mp hp).1.trans (covers_iff.mp hq).1.symm)) h

/-- All pieces of `P` agree. -/
def Consistent [Kraken.Labels] (P : List Piece) : Prop := ∀ p ∈ P, ∀ q ∈ P, Agrees p q

/-! ## The check, only for labels that come twice

Most labels have one piece, and a piece agrees with itself. So the check first finds the labels that come twice, as the
bits of a number, and compares only their pieces. No byte of another piece is evaluated. -/

/-- The bit of a piece: its label's number modulo `65537`. Two labels with one bit only make the check longer. -/
def pieceBit (p : Piece) : Nat := Nat.mod (labelKey p.label) 65537

/-- The bits of all pieces. -/
noncomputable def keyBits (P : List Piece) : Nat :=
  @List.rec Piece (fun _ ↦ Nat) 0 (fun p _ s ↦ addBit s (pieceBit p)) P

/-- The bits that come twice. -/
noncomputable def dupBits (P : List Piece) : Nat :=
  @List.rec Piece (fun _ ↦ Nat) 0
    (fun p ps s ↦ cond (hasBit (keyBits ps) (pieceBit p)) (addBit s (pieceBit p)) s) P

theorem keyBits_mem : ∀ {P : List Piece} {p : Piece}, p ∈ P → hasBit (keyBits P) (pieceBit p) = true
  | [], _, h => absurd h List.not_mem_nil
  | a :: P, p, h => by
    show hasBit (addBit (keyBits P) (pieceBit a)) (pieceBit p) = true
    rcases List.mem_cons.mp h with e | h
    · rw [e, hasBit_self]
    · rw [hasBit_add, keyBits_mem h, Bool.true_or]

/-- Two pieces with one bit that does not come twice are the same piece. -/
theorem dup_unique : ∀ {P : List Piece} {p q : Piece}, p ∈ P → q ∈ P → pieceBit p = pieceBit q →
    hasBit (dupBits P) (pieceBit p) = false → p = q
  | [], _, _, h, _, _, _ => absurd h List.not_mem_nil
  | a :: P, p, q, hp, hq, he, h => by
    have h : hasBit (cond (hasBit (keyBits P) (pieceBit a)) (addBit (dupBits P) (pieceBit a)) (dupBits P))
      (pieceBit p) = false := h
    have hold : hasBit (dupBits P) (pieceBit p) = false := by
      cases hc : hasBit (keyBits P) (pieceBit a) with
      | true =>
        rw [hc] at h
        exact hasBit_old h
      | false =>
        rw [hc] at h
        exact h
    have hnew : ∀ {r}, r ∈ P → pieceBit r = pieceBit a → pieceBit p = pieceBit a → False := fun hr hra hpa => by
      have hc := keyBits_mem hr
      rw [hra] at hc
      rw [hc, hpa] at h
      exact Bool.noConfusion ((hasBit_self (dupBits P) (pieceBit a)).symm.trans h)
    rcases List.mem_cons.mp hp with e | hp
    · rcases List.mem_cons.mp hq with e' | hq
      · rw [e, e']
      · exact (hnew hq (he.symm.trans (congrArg pieceBit e)) (congrArg pieceBit e)).elim
    · rcases List.mem_cons.mp hq with e' | hq
      · exact (hnew hp (he.trans (congrArg pieceBit e')) (he.trans (congrArg pieceBit e'))).elim
      · exact dup_unique hp hq he hold

/-- Each piece agrees with those after it. -/
def checkPairs : List Piece → Bool
  | [] => true
  | p :: ps => ps.all (agree p) && checkPairs ps

theorem checkPairs_sound [Kraken.Labels] : ∀ {P : List Piece}, checkPairs P = true → Consistent P
  | [], _, _, h, _, _ => absurd h List.not_mem_nil
  | a :: P, h, p, hp, q, hq => by
    have h : (P.all (agree a) && checkPairs P) = true := h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    rcases List.mem_cons.mp hp with e | hp
    · rcases List.mem_cons.mp hq with e' | hq
      · rw [e, e']
        exact Agrees.refl a
      · rw [e]
        exact agree_sound (List.all_eq_true.mp h1 q hq)
    · rcases List.mem_cons.mp hq with e' | hq
      · rw [e']
        exact (agree_sound (List.all_eq_true.mp h1 p hp)).symm
      · exact checkPairs_sound h2 p hp q hq

/-- **The check of a list of pieces.** -/
noncomputable def checkAll (P : List Piece) : Bool :=
  checkPairs (P.filter fun p ↦ hasBit (dupBits P) (pieceBit p))

theorem consistent_of_check [Kraken.Labels] {P : List Piece} (h : checkAll P = true) : Consistent P := by
  intro p hp q hq
  by_cases he : labelKey p.label = labelKey q.label
  · have hb : pieceBit p = pieceBit q := congrArg (Nat.mod · 65537) he
    cases hd : hasBit (dupBits P) (pieceBit p) with
    | false =>
      rw [dup_unique hp hq hb hd]
      exact Agrees.refl q
    | true => exact checkPairs_sound h p (List.mem_filter.mpr ⟨hp, hd⟩) q (List.mem_filter.mpr ⟨hq,
      (congrArg (hasBit (dupBits P)) hb).symm.trans hd⟩)
  · exact agrees_of_key he

/-! ## The memory -/

section
variable [Kraken.Labels] {I : Image} {L : List Label} {P : List Piece} {d : DataMem}

/-- **The byte at the address `a`** of the windows of `L`: the first piece of `P` that covers it, or `0`. -/
def imgByte (L : List Label) (P : List Piece) (a : Nat) : UInt8 :=
  match P.find? (covers (L.getD ((a - 0x1000000) / 0x4000) "") ((a - 0x1000000) % 0x4000)) with
  | some q => q.src.byte (addrOf q.label) ((a - 0x1000000) % 0x4000 - q.off)
  | none => 0

/-- The memory `d` holds the pieces `P` in the windows of `L`. -/
def Holds (L : List Label) (P : List Piece) (d : DataMem) : Prop :=
  ∀ a, 0x1000000 ≤ a → a < 0x1000000 + 0x4000 * L.length → d.get? (BitVec.ofNat 64 a) = some (imgByte L P a)

omit [Kraken.Labels] in
theorem getD_idxOf {l : Label} (hl : l ∈ L) : L.getD (L.idxOf l) "" = l := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hl),
    List.getElem_idxOf (List.idxOf_lt_length_of_mem hl), Option.getD_some]

/-- **Each piece's bytes are in the memory.** -/
theorem piece_at (hd : Holds L P d) (hc : Consistent P) {p : Piece} (hp : p ∈ P) (hl : p.label ∈ L)
    (ha : addrOf p.label = BitVec.ofNat 64 (idxAddr L p.label)) (hn : p.off + p.src.len ≤ 0x4000) {i : Nat}
    (hi : i < p.src.len) :
    d.get? (addrOf p.label + BitVec.ofNat 64 (p.off + i)) = some (p.src.byte (addrOf p.label) i) := by
  have hx := List.idxOf_lt_length_of_mem hl
  have e1 : (idxAddr L p.label + (p.off + i) - 0x1000000) / 0x4000 = L.idxOf p.label := by unfold idxAddr; omega
  have e2 : (idxAddr L p.label + (p.off + i) - 0x1000000) % 0x4000 = p.off + i := by unfold idxAddr; omega
  have hcov : covers p.label (p.off + i) p = true := covers_iff.mpr ⟨rfl, Nat.le_add_right _ _, by omega⟩
  have h0 : 0x1000000 ≤ idxAddr L p.label + (p.off + i) := by unfold idxAddr; omega
  have h1 : idxAddr L p.label + (p.off + i) < 0x1000000 + 0x4000 * L.length := by unfold idxAddr; omega
  rw [ha, ← BitVec.ofNat_add, hd _ h0 h1, ← ha]
  refine congrArg some ?_
  unfold imgByte
  rw [e1, e2, getD_idxOf hl]
  cases hf : P.find? (covers p.label (p.off + i)) with
  | none => exact absurd hcov (List.find?_eq_none.mp hf p hp)
  | some q =>
    have := hc q (List.mem_of_find?_eq_some hf) p hp p.label (p.off + i) (List.find?_some hf) hcov
    rw [Nat.add_sub_cancel_left] at this
    exact this

omit [Kraken.Labels] in
/-- The code reaches a jump's target: the 32-bit distance of two addresses below `2 ^ 31`, sign-extended, is exact. -/
theorem rel_exact {a b : BitVec 64} (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) :
    a + ((b - a).setWidth 32).signExtend 64 = b := by
  have hs : (b - a).toNat < 2 ^ 31 ∨ 2 ^ 64 - 2 ^ 31 ≤ (b - a).toNat := by
    rw [BitVec.toNat_sub]
    omega
  have hlt := (b - a).isLt
  have e : ((b - a).setWidth 32).signExtend 64 = b - a := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (show 32 ≤ 64 by decide), BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_bmod,
      Int.bmod_def, Int.bmod_def]
    split <;> split <;> omega
  rw [e, BitVec.add_comm, BitVec.sub_add_cancel]

omit [Kraken.Labels] in
theorem tableAlign_window (l : Label) : tableAlign l ∣ 0x4000 := by
  unfold tableAlign
  repeat' split
  all_goals decide

/-- **`FileAt` from the memory**, when the pieces agree, fit and are at the windows, and the jumps' targets are near. -/
theorem fileAt (hd : Holds L (pieces I) d) (hc : Consistent (pieces I)) (hF : Fits I (idxAddr L) (fun _ ↦ 0x4000))
    (hL : ∀ l ∈ labels I, l ∈ L) (hlen : L.length ≤ 0x10000)
    (ha : ∀ l ∈ L, addrOf l = BitVec.ofNat 64 (idxAddr L l))
    (hnear : ∀ j ∈ I.jumps, ∀ l ∈ j.2, (addrOf l).toNat < 2 ^ 31) : FileAt I d := by
  have hnat : ∀ l ∈ L, (addrOf l).toNat = idxAddr L l ∧ idxAddr L l < 2 ^ 31 := fun l hl => by
    have h1 := List.idxOf_lt_length_of_mem hl
    have h2 : idxAddr L l < 2 ^ 31 := by unfold idxAddr; omega
    exact ⟨by rw [ha l hl, toNat_ofNat (by omega)], h2⟩
  have hmem : ∀ {l}, l ∈ fixedLabels I → l ∈ L := fun h => hL _ (fixed_labels h)
  exact {
    table := fun t ht => by
      have hp : (⟨t.1, 0, .bytes t.2⟩ : Piece) ∈ pieces I := List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
      have hl : t.1 ∈ L := hmem (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩))))
      have hw : t.2.length ≤ 0x4000 := hF.tables t ht
      refine ⟨fun i hi => ?_, ?_⟩
      · have h := piece_at hd hc hp hl (ha _ hl) (show 0 + t.2.length ≤ 0x4000 by omega) (i := i) hi
        have h : d.get? (addrOf t.1 + BitVec.ofNat 64 (0 + i)) = some (t.2.getD i 0) := h
        rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h
        exact h
      · show (addrOf t.1).toNat % tableAlign t.1 = 0
        rw [(hnat _ hl).1]
        exact idxAddr_align L t.1 (tableAlign_window t.1)
    part := fun p hp' => by
      have hp : (⟨p.1, p.2.1, .bytes p.2.2⟩ : Piece) ∈ pieces I :=
        List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp', rfl⟩))
      have hl : p.1 ∈ L := hmem (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp', rfl⟩))))
      intro i hi
      have h := piece_at hd hc hp hl (ha _ hl) (hF.parts p hp') (i := i) hi
      have h : d.get? (addrOf p.1 + BitVec.ofNat 64 (p.2.1 + i)) = some (p.2.2.getD i 0) := h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact h
    slot := fun s hs => by
      have hp : (⟨s.1, s.2.1, .word s.2.2⟩ : Piece) ∈ pieces I :=
        List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩)))
      have hl : s.1 ∈ L := hmem (List.mem_append_left _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩))))
      refine wordAt_of_digits (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)) fun i hi => ?_
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact piece_at hd hc hp hl (ha _ hl) (hF.slots s hs) (i := i) hi
    jump := fun j hj i hi => by
      have hp : (⟨j.1, 0, .rel j.2⟩ : Piece) ∈ pieces I := List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, hj, rfl⟩))))
      have hl : j.1 ∈ L := hmem (List.mem_append_left _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, hj, rfl⟩)))))
      have hw : 4 * j.2.length ≤ 0x4000 := hF.jumps j hj
      have hj1 : (addrOf j.1).toNat < 2 ^ 31 := by rw [(hnat _ hl).1]; exact (hnat _ hl).2
      refine ⟨(addrOf j.2[i] - addrOf j.1).setWidth 32, ?_,
        rel_exact hj1 (hnear j hj _ (List.getElem_mem hi))⟩
      refine wordAt_of_digits (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)) fun k hk => ?_
      have h := piece_at hd hc hp hl (ha _ hl) (show 0 + 4 * j.2.length ≤ 0x4000 by omega) (i := 4 * i + k)
        (show 4 * i + k < 4 * j.2.length by omega)
      have h : d.get? (addrOf j.1 + BitVec.ofNat 64 (0 + (4 * i + k))) = some (UInt8.ofNat
        (((addrOf (j.2.getD ((4 * i + k) / 4) "") - addrOf j.1).setWidth 32).toNat / 256 ^ ((4 * i + k) % 4))) := h
      rw [Nat.zero_add, show (4 * i + k) / 4 = i by omega, show (4 * i + k) % 4 = k by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact h }

/-- **Each listed `Once` word is the file's `3`** in that memory. -/
theorem onceAt (hd : Holds L (pieces I) d) (hc : Consistent (pieces I))
    (hon : ∀ o ∈ I.onces, o.1 ∈ L ∧ o.2 + 4 ≤ 0x4000) (ha : ∀ l ∈ L, addrOf l = BitVec.ofNat 64 (idxAddr L l)) :
    ∀ o ∈ I.onces, ProverAsm.Runtime.WordAt d (addrOf o.1 + BitVec.ofNat 64 o.2) 4 3 := by
  intro o ho
  have hp : (⟨o.1, o.2, .bytes onceNew⟩ : Piece) ∈ pieces I := List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨o, ho, rfl⟩))))
  refine wordAt_of_digits (by decide) fun i hi => ?_
  have h := piece_at hd hc hp (hon o ho).1 (ha _ (hon o ho).1) (hon o ho).2 (i := i) hi
  rw [ProverAsm.Runtime.add_ofNat_add]
  refine h.trans (congrArg some ?_)
  show onceNew.getD i 0 = UInt8.ofNat (3 / 256 ^ i)
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide

end

end

#guard_axioms consistent_of_check
#guard_axioms piece_at
#guard_axioms rel_exact
#guard_axioms fileAt
#guard_axioms onceAt

end ProverAsm.Witness.ImageWindows

-- rebuild
