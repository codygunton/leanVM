module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.CellStore

/-!
# `Rows::push` in memory (x86-64)

Each op handler of `walk::<Mem>` inlines `Rows::push` (`trace.rs`) on its table of the `RowSet` in
the loop's frame: when the table's `n` rows fill its chunks (`n % CHUNK = 0`), a new chunk
(`malloc` of `CHUNK` rows, the chunks' `Vec` perhaps grown); then the row at the end of the last
chunk, the chunk's length and the table's row count advanced.

`RowPushed.of_inChunk`: the push without a new chunk, from the memory it leaves: the row's fields,
the chunk's length `n % CHUNK + 1`, the row count `n + 1`, every other byte kept. It is
`RowPushed` (`WalkMem/Rows.lean`) when the `RowSet`'s bytes and its blocks are apart
(`Disjoint ((rw, 192) :: rowSetBlocks rh)`, which the loop's `Held.disj` gives).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (inRange_off inRange_sub)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)

@[expose] public section

/-! ## Two members of a list pairwise apart -/

/-- Two members of a pairwise list, `x` before `y`, are related. -/
theorem pairwise_of_sublist {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R)
    {x y : α} (hs : [x, y].Sublist l) : R x y := by
  have := h.sublist hs
  simpa using this

/-- `x` of the first list and `y` of the second, in order in their concatenation. -/
theorem sublist_pair_append {α : Type} {l1 l2 : List α} {x y : α} (hx : x ∈ l1) (hy : y ∈ l2) :
    [x, y].Sublist (l1 ++ l2) :=
  (List.singleton_sublist.mpr hx).append (List.singleton_sublist.mpr hy)

/-- `x` from the `i`th list and `y` from the `j`th, `i < j`, in order in the lists' `flatMap`. -/
theorem sublist_pair_flatMap {α β : Type} (f : α → List β) {l : List α} {i j : Nat}
    (hij : i < j) (hj : j < l.length) {x y : β} (hx : x ∈ f (l[i]'(by omega))) (hy : y ∈ f l[j]) :
    [x, y].Sublist (l.flatMap f) := by
  have e : l = l.take j ++ l.drop j := (List.take_append_drop j l).symm
  rw [e, List.flatMap_append]
  refine sublist_pair_append ?_ ?_
  · exact List.mem_flatMap.mpr ⟨l[i]'(by omega), List.mem_iff_getElem.mpr
      ⟨i, by simp [List.length_take]; omega, by simp [List.getElem_take]⟩, hx⟩
  · exact List.mem_flatMap.mpr ⟨l[j], List.mem_iff_getElem.mpr
      ⟨0, by simp [List.length_drop]; omega, by simp [List.getElem_drop]⟩, hy⟩

/-! ## The `RowSet`'s blocks -/

/-- `rowSetBlocks` table by table, with its rows' size. -/
theorem rowSetBlocks_eq (rh : List RowsHdr) :
    rowSetBlocks rh = (rh.zip rowBytes).flatMap fun p ↦ p.1.blocks p.2 := rfl

theorem zip_get {rh : List RowsHdr} (hl : rh.length = 6) {j : Nat} (hj : j < 6) :
    (rh.zip rowBytes)[j]'(by simp [hl, rowBytes]; omega) = (rh[j]'(by omega), rowBytes.getD j 0) := by
  simp only [List.getElem_zip, List.getD_eq_getElem?_getD]
  congr
  have : j < rowBytes.length := by simp [rowBytes]; omega
  simp [List.getElem?_eq_getElem this]

/-- Two blocks of tables `i ≠ j` of the `RowSet`, or the chunks' `Vec`'s block of a table and a
chunk's of the same table, are apart. -/
theorem rowSet_apart {rh : List RowsHdr} (hl : rh.length = 6)
    (hd : (rowSetBlocks rh).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) {i j : Nat} (hi : i < 6)
    (hj : j < 6) {x y : Region}
    (hx : x ∈ (rh[i]'(by omega)).outer.block 24)
    (hy : (i ≠ j ∧ y ∈ (rh[j]'(by omega)).outer.block 24) ∨
      y ∈ (rh[j]'(by omega)).chunks.flatMap (·.block (rowBytes.getD j 0))) :
    Apart x.1 x.2 y.1 y.2 := by
  have hz : (rh.zip rowBytes).length = 6 := by simp [hl, rowBytes]
  have mx : x ∈ (rh[i]'(by omega)).blocks (rowBytes.getD i 0) := List.mem_append_left _ hx
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · have my : y ∈ (rh[j]'(by omega)).blocks (rowBytes.getD j 0) := by
      rcases hy with ⟨-, hy⟩ | hy
      · exact List.mem_append_left _ hy
      · exact List.mem_append_right _ hy
    refine pairwise_of_sublist hd (sublist_pair_flatMap (l := rh.zip rowBytes)
      (fun p ↦ p.1.blocks p.2) hij (by omega) ?_ ?_)
    · rw [zip_get hl hi]; exact mx
    · rw [zip_get hl hj]; exact my
  · rcases hy with ⟨hne, -⟩ | hy
    · exact absurd rfl hne
    · have hs : [x, y].Sublist ((rh[i]'(by omega)).blocks (rowBytes.getD i 0)) :=
        sublist_pair_append hx hy
      -- The table's blocks are a contiguous piece of `rowSetBlocks`.
      have e : rh.zip rowBytes = (rh.zip rowBytes).take i ++ (rh.zip rowBytes)[i]'(by omega) ::
          (rh.zip rowBytes).drop (i + 1) := by
        rw [← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
      have hs' : [x, y].Sublist (rowSetBlocks rh) := by
        rw [rowSetBlocks_eq, e, List.flatMap_append, List.flatMap_cons, zip_get hl hi]
        exact (hs.trans (List.sublist_append_left _ _)).trans (List.sublist_append_right _ _)
      exact pairwise_of_sublist hd hs'
  · have my : y ∈ (rh[j]'(by omega)).blocks (rowBytes.getD j 0) := by
      rcases hy with ⟨-, hy⟩ | hy
      · exact List.mem_append_left _ hy
      · exact List.mem_append_right _ hy
    have := pairwise_of_sublist hd (sublist_pair_flatMap (l := rh.zip rowBytes)
      (fun p ↦ p.1.blocks p.2) hij (by omega) (by rw [zip_get hl hj]; exact my)
      (by rw [zip_get hl hi]; exact mx))
    unfold Apart at this ⊢
    omega

/-- A block of the `RowSet`'s tables is one of `rowSetBlocks`. -/
theorem mem_rowSetBlocks {rh : List RowsHdr} (hl : rh.length = 6) {j : Nat} (hj : j < 6)
    {b : Region} (hb : b ∈ (rh[j]'(by omega)).blocks (rowBytes.getD j 0)) : b ∈ rowSetBlocks rh :=
  List.mem_flatMap.mpr ⟨_, List.getElem_mem (l := rh.zip rowBytes) (n := j)
    (by simp [hl, rowBytes]; omega), by rw [zip_get hl hj]; exact hb⟩

/-! ## Ranges as intervals -/

/-- Two offsets from one base, as one. -/
theorem add_ofNat_ofNat (a : BitVec 64) (o o' : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 o' = a + BitVec.ofNat 64 (o + o') := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## A push inside the last chunk -/

/-- **`Rows::push` without a new chunk** (`n % CHUNK ≠ 0`), from the memory it leaves: the
table's row count `n + 1`, the last chunk's length `n % CHUNK + 1`, the row's fields `fs`; every
other byte kept. -/
theorem RowPushed.of_inChunk {d d' : DataMem} {rw : BitVec 64} {rh : List RowsHdr} {j n : Nat}
    {fs : List (Nat × Nat × Nat)} (hrs : RowSetAt d rw rh) (hj : j < 6)
    (hn : RowsAt d (rw + BitVec.ofNat 64 (32 * j)) (tableHdr rh j) n)
    (hmod : n % chunkRows ≠ 0) (hdisj : Disjoint ((rw, 192) :: rowSetBlocks rh))
    (hcnt : WordAt d' (rw + BitVec.ofNat 64 (32 * j) + 24#64) 8 (n + 1))
    (hclen : WordAt d' ((tableHdr rh j).outer.ptr + BitVec.ofNat 64 (24 * (n / chunkRows)) + 16#64)
      8 (n % chunkRows + 1))
    (hfs : ∀ f ∈ fs, WordAt d' (rowAddr (tableHdr rh j) (rowBytes.getD j 0) n +
      BitVec.ofNat 64 f.1) f.2.1 f.2.2)
    (hsame : ∀ p, ¬ InRange (rw + BitVec.ofNat 64 (32 * j) + 24#64) 8 p →
      ¬ InRange ((tableHdr rh j).outer.ptr + BitVec.ofNat 64 (24 * (n / chunkRows)) + 16#64) 8 p →
      ¬ InRange (rowAddr (tableHdr rh j) (rowBytes.getD j 0) n) (rowBytes.getD j 0) p →
      d'.get? p = d.get? p) :
    RowPushed d d' rw rh rh j fs := by
  obtain ⟨hl, hall⟩ := hrs
  have hj' : j < rh.length := by omega
  have hh : tableHdr rh j = rh[j] := by simp [tableHdr, List.getD_eq_getElem?_getD, hj']
  rw [hh] at hn hclen hfs hsame
  have hOm0 : ∀ b ∈ rh[j].blocks (rowBytes.getD j 0), b ∈ rowSetBlocks rh :=
    fun b hb ↦ mem_rowSetBlocks hl hj hb
  have hap0 : ∀ (i : Nat) (hi : i < 6) (b y : Region), b ∈ (rh[i]'(by omega)).outer.block 24 →
      (i ≠ j ∧ y ∈ rh[j].outer.block 24) ∨ y ∈ rh[j].chunks.flatMap (·.block (rowBytes.getD j 0)) →
      Apart b.1 b.2 y.1 y.2 :=
    fun i hi b y hb hy ↦ rowSet_apart hl (List.pairwise_cons.mp hdisj.2).2 hi hj hb hy
  have hmem : ∀ (i : Nat) (hi : i < 6) (b : Region), b ∈ (rh[i]'(by omega)).outer.block 24 →
      b ∈ rowSetBlocks rh := fun i hi b hb ↦ mem_rowSetBlocks hl hi (List.mem_append_left _ hb)
  have hOj : ∀ b ∈ rh[j].outer.block 24, ∀ y, y ∈ rh[j].chunks.flatMap (·.block (rowBytes.getD j 0)) →
      Apart b.1 b.2 y.1 y.2 := fun b hb y hy ↦ hap0 j hj b y hb (.inr hy)
  generalize hhd : rh[j] = h at hh hn hclen hfs hsame hOm0 hap0 hOj
  set k := n / chunkRows with hk
  set size := rowBytes.getD j 0 with hsize
  have hsz : 16 ≤ size ∧ size ≤ 176 := by
    rw [hsize]; interval_cases j <;> decide
  obtain ⟨hout, hn24, hlen, hch⟩ := hn
  have hlenk : h.chunks.length = k + 1 := by rw [hlen, hk]; unfold chunkRows at *; omega
  have hkl : k < h.chunks.length := by omega
  obtain ⟨hcapk, hhdrk⟩ := hch k hkl
  set ch := h.chunks[k] with hchdef
  have hmin : min chunkRows (n - chunkRows * k) = n % chunkRows := by
    rw [hk]; unfold chunkRows at *; omega
  have hocap : k + 1 ≤ h.outer.cap.toNat := hlenk ▸ hout.2.2.2
  have hoc0 : h.outer.cap ≠ 0 := fun h0 ↦ by simp [h0] at hocap
  have hcc0 : ch.cap ≠ 0 := fun h0 ↦ by simp [h0, chunkRows] at hcapk
  -- The regions and their order.
  set O : Region := (h.outer.ptr, 24 * h.outer.cap.toNat) with hO
  set Ck : Region := (ch.ptr, size * ch.cap.toNat) with hCk
  have hOk : 24 * k + 24 ≤ O.2 := by simp only [hO]; omega
  have hOb : h.outer.block 24 = [O] := by simp only [VecHdr.block, hoc0, ite_false, hO]
  have hCb : ch.block size = [Ck] := by simp only [VecHdr.block, hcc0, ite_false, hCk]
  have hOin : O ∈ h.outer.block 24 := by rw [hOb]; exact List.mem_singleton_self _
  have hCin : Ck ∈ h.chunks.flatMap (·.block size) :=
    List.mem_flatMap.mpr ⟨ch, List.getElem_mem hkl, by rw [hCb]; exact List.mem_singleton_self _⟩
  have hOm : O ∈ rowSetBlocks rh := hOm0 _ (List.mem_append_left _ hOin)
  have hCm : Ck ∈ rowSetBlocks rh := hOm0 _ (List.mem_append_right _ hCin)
  have hnw : ∀ r ∈ (rw, 192) :: rowSetBlocks rh, NoWrap r.1 r.2 := hdisj.1
  have hpw := List.pairwise_cons.mp hdisj.2
  have hR0 : NoWrap rw 192 := hnw _ (List.mem_cons_self ..)
  have hOnw : NoWrap O.1 O.2 := hnw _ (List.mem_cons_of_mem _ hOm)
  have hCnw : NoWrap Ck.1 Ck.2 := hnw _ (List.mem_cons_of_mem _ hCm)
  have hR0O : Apart rw 192 O.1 O.2 := hpw.1 _ hOm
  have hR0C : Apart rw 192 Ck.1 Ck.2 := hpw.1 _ hCm
  have hOC : Apart O.1 O.2 Ck.1 Ck.2 := hOj _ hOin _ hCin
  -- The three written ranges, as intervals.
  have hcapC : ch.cap.toNat = chunkRows := hcapk
  have hrowk : rowAddr h size n = ch.ptr + BitVec.ofNat 64 (size * (n % chunkRows)) := by
    unfold rowAddr
    rw [← hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some]
  have hW1 : ∀ p, InRange (rw + BitVec.ofNat 64 (32 * j) + 24#64) 8 p ↔
      rw.toNat + (32 * j + 24) ≤ p.toNat ∧ p.toNat < rw.toNat + (32 * j + 24) + 8 := fun p ↦ by
    rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, add_ofNat_ofNat]
    exact inRange_off_iff hR0 (by omega)
  have hW2 : ∀ p, InRange (h.outer.ptr + BitVec.ofNat 64 (24 * k) + 16#64) 8 p ↔
      O.1.toNat + (24 * k + 16) ≤ p.toNat ∧ p.toNat < O.1.toNat + (24 * k + 16) + 8 := fun p ↦ by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_ofNat]
    exact inRange_off_iff hOnw (by simp only [hO]; omega)
  have hW3 : ∀ p, InRange (rowAddr h size n) size p ↔
      Ck.1.toNat + size * (n % chunkRows) ≤ p.toNat ∧
        p.toNat < Ck.1.toNat + size * (n % chunkRows) + size := fun p ↦ by
    rw [hrowk]
    refine inRange_off_iff hCnw ?_ (by omega)
    simp only [hCk, hcapC]
    have : n % chunkRows < chunkRows := Nat.mod_lt _ (by decide)
    have : size * (n % chunkRows + 1) ≤ size * chunkRows := Nat.mul_le_mul_left _ this
    rw [Nat.mul_succ] at this
    exact this
  -- Everything apart, as numbers.
  unfold NoWrap at hR0 hOnw hCnw
  unfold Apart at hR0O hR0C hOC
  -- The table's `Rows` after the push.
  have hRows' : RowsAt d' (rw + BitVec.ofNat 64 (32 * j)) h (n + 1) := by
    refine ⟨ProverX64V3Clmul.Hints.VecHdrAt.of_agree hout fun p hp ↦ ?_, hcnt, ?_, fun i hi ↦ ⟨(hch i hi).1, ?_⟩⟩
    · rw [inRange_off_iff hR0 (by omega)] at hp
      refine hsame p (fun h1 ↦ ?_) (fun h2 ↦ ?_) (fun h3 ↦ ?_)
      · rw [hW1] at h1; omega
      · rw [hW2] at h2; omega
      · rw [hW3] at h3
        have : size * (n % chunkRows) + size ≤ Ck.2 := by
          simp only [hCk, hcapC]
          have : n % chunkRows < chunkRows := Nat.mod_lt _ (by decide)
          have : size * (n % chunkRows + 1) ≤ size * chunkRows := Nat.mul_le_mul_left _ this
          rw [Nat.mul_succ] at this
          exact this
        omega
    · rw [hlenk, hk]; unfold chunkRows at *; omega
    · have hil : i ≤ k := by omega
      have hiO : 24 * i + 24 ≤ O.2 := by simp only [hO]; omega
      have hagree : ∀ p, InRange (h.outer.ptr + BitVec.ofNat 64 (24 * i)) 24 p →
          ¬ InRange (h.outer.ptr + BitVec.ofNat 64 (24 * k) + 16#64) 8 p →
          d'.get? p = d.get? p := fun p hp h2 ↦ by
        rw [inRange_off_iff hOnw hiO] at hp
        refine hsame p (fun h1 ↦ ?_) h2 (fun h3 ↦ ?_)
        · rw [hW1] at h1; omega
        · rw [hW3] at h3
          have : size * (n % chunkRows) + size ≤ Ck.2 := by
            simp only [hCk, hcapC]
            have : n % chunkRows < chunkRows := Nat.mod_lt _ (by decide)
            have : size * (n % chunkRows + 1) ≤ size * chunkRows := Nat.mul_le_mul_left _ this
            rw [Nat.mul_succ] at this
            exact this
          omega
      rcases Nat.lt_or_ge i k with hik | hik
      · -- An earlier chunk: full before and after.
        have e : min chunkRows (n + 1 - chunkRows * i) = min chunkRows (n - chunkRows * i) := by
          rw [hk] at hik; unfold chunkRows at *; omega
        rw [e]
        refine ProverX64V3Clmul.Hints.VecHdrAt.of_agree (hch i hi).2 fun p hp ↦ hagree p hp fun h2 ↦ ?_
        rw [inRange_off_iff hOnw hiO] at hp
        rw [hW2] at h2
        omega
      · -- The last chunk: its length advanced.
        have hik' : i = k := by omega
        subst hik'
        have e : min chunkRows (n + 1 - chunkRows * k) = n % chunkRows + 1 := by
          rw [hk]; unfold chunkRows at *; omega
        rw [e]
        obtain ⟨h0, h8, -, hle⟩ := hhdrk
        have hag : ∀ p, InRange (h.outer.ptr + BitVec.ofNat 64 (24 * k)) 16 p →
            d'.get? p = d.get? p := fun p hp ↦ by
          have hp' := inRange_mono (by decide : 16 ≤ 24) hp
          refine hagree p hp' fun h2 ↦ ?_
          rw [inRange_off_iff hOnw (by simp only [hO]; omega : 24 * k + 16 ≤ O.2)] at hp
          rw [hW2] at h2
          omega
        have e0 : h.outer.ptr + BitVec.ofNat 64 (24 * k) =
            h.outer.ptr + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
        refine ⟨?_, ProverX64V3Clmul.Hints.WordAt.of_agreeIn (o := 8) h8 (by decide) hag, hclen, ?_⟩
        · rw [e0] at h0 ⊢; exact ProverX64V3Clmul.Hints.WordAt.of_agreeIn h0 (by decide) hag
        · rw [hcapC]; have := Nat.mod_lt n (show 0 < chunkRows by decide); omega
  refine ⟨n, ⟨hl, hall⟩, ⟨hl, fun i hi ↦ ?_⟩, hj, by rw [hh]; exact ⟨hout, hn24, hlen, hch⟩,
    by rw [hh]; exact hRows', fun _ _ ↦ rfl, ⟨[], by simp, by simp [hmod]⟩,
    by rw [hh]; exact hfs, fun p hp h1 h2 h3 ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; exact ⟨n + 1, hhd ▸ hRows'⟩
    obtain ⟨ni, hni⟩ := hall i hi
    refine ⟨ni, rowsAt_of_agree hni fun p hp ↦ hsame p (fun h1 ↦ ?_) (fun h2 ↦ ?_) (fun h3 ↦ ?_)⟩
    · rw [hW1] at h1
      rcases hp with hp | ⟨b, hb, hp⟩
      · rw [inRange_off_iff hR0 (by omega)] at hp; omega
      · have hbm : b ∈ rowSetBlocks rh := mem_rowSetBlocks hl (by omega)
          (List.mem_append_left _ hb)
        have := hpw.1 _ hbm
        have hbn := hnw _ (List.mem_cons_of_mem _ hbm)
        unfold Apart at this; unfold NoWrap at hbn; dsimp only at this
        rw [inRange_nw_iff hbn] at hp; omega
    · rw [hW2] at h2
      rcases hp with hp | ⟨b, hb, hp⟩
      · rw [inRange_off_iff hR0 (by omega)] at hp; omega
      · have := hap0 i (by omega) b O hb (.inl ⟨hij, hOin⟩)
        have hbn := hnw _ (List.mem_cons_of_mem _ (hmem i (by omega) b hb))
        unfold Apart at this; unfold NoWrap at hbn
        rw [inRange_nw_iff hbn] at hp
        have : 24 * k + 24 ≤ O.2 := by simp only [hO]; omega
        omega
    · rw [hW3] at h3
      have : size * (n % chunkRows) + size ≤ Ck.2 := by
        simp only [hCk, hcapC]
        have : n % chunkRows < chunkRows := Nat.mod_lt _ (by decide)
        have : size * (n % chunkRows + 1) ≤ size * chunkRows := Nat.mul_le_mul_left _ this
        rw [Nat.mul_succ] at this
        exact this
      rcases hp with hp | ⟨b, hb, hp⟩
      · rw [inRange_off_iff hR0 (by omega)] at hp; omega
      · have := hap0 i (by omega) b Ck hb (.inr hCin)
        have hbn := hnw _ (List.mem_cons_of_mem _ (hmem i (by omega) b hb))
        unfold Apart at this; unfold NoWrap at hbn
        rw [inRange_nw_iff hbn] at hp
        omega
  · rw [hh] at h2 h3
    refine hsame p (fun w1 ↦ h1 ?_) (fun w2 ↦ h2 ⟨O, hOin, ?_⟩) h3
    · rw [hW1] at w1; rw [inRange_off_iff hR0 (by omega)]; omega
    · rw [hW2] at w2; rw [inRange_nw_iff hOnw]
      have : 24 * k + 24 ≤ O.2 := by simp only [hO]; omega
      omega

/-! ## A push into a new chunk -/

/-- The table `j`'s shape after a push into a new chunk at `cp`, the chunks' `Vec` now `o'`. -/
def RowsHdr.withChunk (h : RowsHdr) (o' : VecHdr) (cp : BitVec 64) : RowsHdr :=
  ⟨o', h.chunks ++ [⟨BitVec.ofNat 64 chunkRows, cp⟩]⟩

/-- **The tables' chunks lie as the build reads them after a push into a new chunk**: the chunks' `Vec` and the
chunk at allocated, 8-byte aligned addresses. -/
theorem RowSetForm.withChunk {rh : List RowsHdr} (h : RowSetForm rh) {j : Nat}
    {o' : VecHdr} {cp : BitVec 64} (ho : o'.ptr ≠ 0 ∧ o'.ptr.toNat % 8 = 0) (hc : cp ≠ 0 ∧ cp.toNat % 8 = 0) :
    RowSetForm (rh.set j ((tableHdr rh j).withChunk o' cp)) := by
  intro r hr
  rcases List.mem_or_eq_of_mem_set hr with hr | rfl
  · exact h r hr
  · refine ⟨ho, fun x hx ↦ ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · by_cases hl : j < rh.length
      · exact (h _ (List.getElem_mem hl)).2 x (by
          simpa [tableHdr, List.getD_eq_getElem?_getD, hl] using hx)
      · simp [tableHdr, List.getD_eq_getElem?_getD, Nat.not_lt.1 hl] at hx
    · rw [List.mem_singleton.1 hx]; exact hc

/-- **`Rows::push` into a new chunk** (`n % CHUNK = 0`), from the memory it leaves: the chunks'
`Vec` `o'` (the old one, or grown), its old chunks' headers full and the new chunk's (`CHUNK` rows
at `cp`, one of them), the row count `n + 1`, the row's fields at `cp`; memory changed only in the
table's 32 bytes, the old and the new `Vec`'s blocks and the new chunk, of the `RowSet`'s bytes and
its blocks; the new `Vec`'s block's
bytes the old one's or apart from the `RowSet` and its blocks, the new chunk's apart. -/
theorem RowPushed.of_newChunk {d d' : DataMem} {rw : BitVec 64} {rh : List RowsHdr} {j n : Nat}
    {fs : List (Nat × Nat × Nat)} {o' : VecHdr} {cp : BitVec 64} (hrs : RowSetAt d rw rh)
    (hj : j < 6) (hn : RowsAt d (rw + BitVec.ofNat 64 (32 * j)) (tableHdr rh j) n)
    (hmod : n % chunkRows = 0) (hdisj : Disjoint ((rw, 192) :: rowSetBlocks rh))
    (hout' : VecHdrAt d' (rw + BitVec.ofNat 64 (32 * j)) o' ((tableHdr rh j).chunks.length + 1))
    (hcnt : WordAt d' (rw + BitVec.ofNat 64 (32 * j) + 24#64) 8 (n + 1))
    (hold : ∀ i (hi : i < (tableHdr rh j).chunks.length),
      VecHdrAt d' (o'.ptr + BitVec.ofNat 64 (24 * i)) (tableHdr rh j).chunks[i] chunkRows)
    (hnew : VecHdrAt d' (o'.ptr + BitVec.ofNat 64 (24 * (tableHdr rh j).chunks.length))
      ⟨BitVec.ofNat 64 chunkRows, cp⟩ 1)
    (hfs : ∀ f ∈ fs, WordAt d' (cp + BitVec.ofNat 64 f.1) f.2.1 f.2.2)
    (hO' : ∀ p, InRegions (o'.block 24) p → InRegions ((tableHdr rh j).outer.block 24) p ∨
      (¬ InRange rw 192 p ∧ ¬ InRegions (rowSetBlocks rh) p))
    (hC' : ∀ p, InRange cp (rowBytes.getD j 0 * chunkRows) p →
      ¬ InRange rw 192 p ∧ ¬ InRegions (rowSetBlocks rh) p)
    (hsame : ∀ p, InRange rw 192 p ∨ InRegions (rowSetBlocks rh) p →
      ¬ InRange (rw + BitVec.ofNat 64 (32 * j)) 32 p →
      ¬ InRegions ((tableHdr rh j).outer.block 24) p → ¬ InRegions (o'.block 24) p →
      ¬ InRange cp (rowBytes.getD j 0 * chunkRows) p → d'.get? p = d.get? p) :
    RowPushed d d' rw rh (rh.set j ((tableHdr rh j).withChunk o' cp)) j fs := by
  obtain ⟨hl, hall⟩ := hrs
  have hj' : j < rh.length := by omega
  have hh : tableHdr rh j = rh[j] := by simp [tableHdr, List.getD_eq_getElem?_getD, hj']
  have hh' : tableHdr (rh.set j ((tableHdr rh j).withChunk o' cp)) j =
      (tableHdr rh j).withChunk o' cp := by
    simp [tableHdr, List.getD_eq_getElem?_getD, hj']
  have hnw : ∀ r ∈ (rw, 192) :: rowSetBlocks rh, NoWrap r.1 r.2 := hdisj.1
  have hpw := List.pairwise_cons.mp hdisj.2
  have hR0 : NoWrap rw 192 := hnw _ (List.mem_cons_self ..)
  have hsz : 16 ≤ rowBytes.getD j 0 := by interval_cases j <;> decide
  -- Footprints of the other tables miss what the push writes.
  have hother : ∀ i (hi : i < 6), i ≠ j → ∀ p,
      InRange (rw + BitVec.ofNat 64 (32 * i)) 32 p ∨ InRegions ((rh[i]'(by omega)).outer.block 24) p →
      d'.get? p = d.get? p := by
    intro i hi hij p hp
    have hin : InRange rw 192 p ∨ InRegions (rowSetBlocks rh) p := by
      rcases hp with hp | ⟨b, hb, hp⟩
      · exact .inl (inRange_sub (o := 32 * i) (by omega) hp)
      · exact .inr ⟨b, mem_rowSetBlocks hl hi (List.mem_append_left _ hb), hp⟩
    have hnotj : ¬ InRegions ((tableHdr rh j).outer.block 24) p := by
      rintro ⟨b', hb', hp'⟩
      rw [hh] at hb'
      rcases hp with hp | ⟨b, hb, hp⟩
      · have hap := hpw.1 b' (mem_rowSetBlocks hl hj (List.mem_append_left _ hb'))
        have hbn := hnw _ (List.mem_cons_of_mem _ (mem_rowSetBlocks hl hj (List.mem_append_left _ hb')))
        unfold Apart at hap; unfold NoWrap at hbn hR0; dsimp only at hap
        rw [inRange_off_iff hR0 (by omega)] at hp
        rw [inRange_nw_iff hbn] at hp'
        omega
      · have hap := rowSet_apart hl hpw.2 hi hj hb (.inl ⟨hij, hb'⟩)
        have hbn := hnw _ (List.mem_cons_of_mem _ (mem_rowSetBlocks hl hi (List.mem_append_left _ hb)))
        have hbn' := hnw _ (List.mem_cons_of_mem _ (mem_rowSetBlocks hl hj (List.mem_append_left _ hb')))
        unfold Apart at hap; unfold NoWrap at hbn hbn'
        rw [inRange_nw_iff hbn] at hp
        rw [inRange_nw_iff hbn'] at hp'
        omega
    refine hsame p hin (fun h1 ↦ ?_) hnotj (fun h3 ↦ ?_) (fun h4 ↦ ?_)
    · rcases hp with hp | ⟨b, hb, hp⟩
      · unfold NoWrap at hR0
        rw [inRange_off_iff hR0 (by omega)] at hp h1
        omega
      · have hbm := mem_rowSetBlocks hl hi (List.mem_append_left _ hb)
        have hap := hpw.1 b hbm
        have hbn := hnw _ (List.mem_cons_of_mem _ hbm)
        unfold Apart at hap; unfold NoWrap at hbn hR0; dsimp only at hap
        rw [inRange_off_iff hR0 (by omega)] at h1
        rw [inRange_nw_iff hbn] at hp
        omega
    · rcases hO' p h3 with h | ⟨h1, h2⟩
      · exact hnotj h
      · rcases hin with h | h
        · exact h1 h
        · exact h2 h
    · obtain ⟨h1, h2⟩ := hC' p h4
      rcases hin with h | h
      · exact h1 h
      · exact h2 h
  -- The table's `Rows` after the push.
  rw [hh] at hn hout' hold hnew hO' hsame
  obtain ⟨hout, hn24, hlen, hch⟩ := hn
  have hk : rh[j].chunks.length = n / chunkRows := by rw [hlen]; unfold chunkRows at *; omega
  have hRows' : RowsAt d' (rw + BitVec.ofNat 64 (32 * j)) (rh[j].withChunk o' cp) (n + 1) := by
    refine ⟨by simpa [RowsHdr.withChunk] using hout', hcnt, ?_, fun i hi ↦ ?_⟩
    · simp only [RowsHdr.withChunk, List.length_append, List.length_singleton, hk]
      unfold chunkRows at *; omega
    · simp only [RowsHdr.withChunk, List.length_append, List.length_singleton] at hi
      rcases Nat.lt_or_ge i rh[j].chunks.length with hil | hil
      · simp only [RowsHdr.withChunk, List.getElem_append_left hil]
        refine ⟨(hch i hil).1, ?_⟩
        have e : min chunkRows (n + 1 - chunkRows * i) = chunkRows := by
          rw [hk] at hil; unfold chunkRows at *; omega
        rw [e]; exact hold i hil
      · have hie : i = rh[j].chunks.length := by omega
        subst hie
        simp only [RowsHdr.withChunk, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
        refine ⟨by simp [chunkRows], ?_⟩
        have e : min chunkRows (n + 1 - chunkRows * rh[j].chunks.length) = 1 := by
          rw [hk]; unfold chunkRows at *; omega
        rw [e]; exact hnew
  have hrow : rowAddr (rh[j].withChunk o' cp) (rowBytes.getD j 0) n = cp := by
    unfold rowAddr RowsHdr.withChunk
    rw [← hk, hmod, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self]
    simp
  refine ⟨n, ⟨hl, hall⟩, ⟨by simp [hl], fun i hi ↦ ?_⟩, hj, by rw [hh]; exact ⟨hout, hn24, hlen, hch⟩,
    by rw [hh']; rw [hh]; exact hRows', fun i hi ↦ List.getElem?_set_ne (Ne.symm hi),
    ⟨[⟨BitVec.ofNat 64 chunkRows, cp⟩], by rw [hh', hh]; rfl, by simp [hmod]⟩,
    fun f hf ↦ ?_, fun p hp h1 h2 h3 ↦ ?_⟩
  · have hi' : i < 6 := by simpa [hl] using hi
    by_cases hij : i = j
    · subst hij
      exact ⟨n + 1, by rw [List.getElem_set_self, hh]; exact hRows'⟩
    · obtain ⟨ni, hni⟩ := hall i (by omega)
      refine ⟨ni, ?_⟩
      rw [List.getElem_set_ne (Ne.symm hij)]
      exact rowsAt_of_agree hni (hother i hi' hij)
  · rw [hh', hh, hrow]; exact hfs f hf
  · rw [hh] at h2
    rw [hh', hh, hrow] at h3
    refine hsame p hp h1 h2 (fun h4 ↦ ?_) (fun h5 ↦ ?_)
    · rcases hO' p h4 with h | ⟨h6, h7⟩
      · exact h2 h
      · rcases hp with h | h
        · exact h6 h
        · exact h7 h
    · obtain ⟨h6, h7⟩ := hC' p h5
      rcases hp with h | h
      · exact h6 h
      · exact h7 h

end

end ProverX64V3Clmul.Execute.WalkMem
