module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushFin

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: a table before its row's push

`PreRow d a y n`: table `y` at `a` before the push of row `n`, as `RowTableAl` but with
`n / 2^14 + 1` chunks, the last with room (`n % 2^14` rows). Both ways to the last chunk give it:
`preRow_of` (no new chunk, `n % 2^14 ≠ 0`) and `preRow_new` (a new chunk, `n % 2^14 = 0`).
`postRow y n`, the last chunk's length raised and the count `n + 1`, is `RowTableAl` where memory
holds those two words and agrees elsewhere on the table's headers (`postRow_at`); it has `y`'s
blocks (`postRow_blocks`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (inRange_off0)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)

@[expose] public section

/-- **Table `y` at `a` before the push of row `n`.** -/
structure PreRow (d : DataMem) (a : BitVec 64) (y : RowTable) (n : Nat) : Prop where
  outer : VecHdrAt d a y.outer y.chunks.length
  chunks : ∀ i (hi : i < y.chunks.length),
    VecHdrAt d (y.outer.ptr + BitVec.ofNat 64 (24 * i)) y.chunks[i].1 y.chunks[i].2
  count : WordAt d (a + 24#64) 8 n
  caps : ∀ i (hi : i < y.chunks.length), y.chunks[i].1.cap.toNat = chunkRows
  lens : ∀ i (hi : i < y.chunks.length), y.chunks[i].2 = min chunkRows (n - chunkRows * i)
  nChunks : y.chunks.length = n / chunkRows + 1
  cap : 24 * y.outer.cap.toNat < 2 ^ 63
  align : y.Aligned

/-- The last chunk's header (`VecHdr.cap` `0` for no chunk). -/
def lastHdr (y : RowTable) (n : Nat) : VecHdr := (y.chunks[n / chunkRows]?.map Prod.fst).getD ⟨0, 0⟩

/-- **The table after the push**: the last chunk's length raised, the count `n + 1`. -/
def postRow (y : RowTable) (n : Nat) : RowTable where
  outer := y.outer
  chunks := y.chunks.set (n / chunkRows) (lastHdr y n, n % chunkRows + 1)
  count := n + 1

end

public section

theorem flatMap_set_fst {α β γ : Type} (g : α → List γ) :
    ∀ (l : List (α × β)) (k : Nat) (v : β) (x : α), l[k]?.map Prod.fst = some x →
      (l.set k (x, v)).flatMap (fun ch ↦ g ch.1) = l.flatMap (fun ch ↦ g ch.1)
  | [], _, _, _, h => by simp at h
  | c :: l, 0, v, x, h => by simp at h; simp [h]
  | c :: l, k + 1, v, x, h => by
    simp only [List.getElem?_cons_succ] at h
    simp [flatMap_set_fst g l k v x h]

theorem postRow_blocks {y : RowTable} {n t : Nat} (h : n / chunkRows < y.chunks.length) :
    (postRow y n).blocks t = y.blocks t := by
  unfold RowTable.blocks postRow
  dsimp only
  rw [flatMap_set_fst (fun c : VecHdr ↦ c.block (rowBytes t))]
  simp [lastHdr, List.getElem?_eq_getElem h]

theorem lastHdr_eq {y : RowTable} {n : Nat} (h : n / chunkRows < y.chunks.length) :
    lastHdr y n = y.chunks[n / chunkRows].1 := by
  simp [lastHdr, List.getElem?_eq_getElem h]

/-- An address at `o` past a base that does not wrap, as a number. -/
theorem toNat_off {b : BitVec 64} {M o : Nat} (hnw : NoWrap b M) (ho : o < M) :
    (b + BitVec.ofNat 64 o).toNat = b.toNat + o := by
  unfold NoWrap at hnw
  exact toNat_add_of_lt (by omega)

theorem toNat_off2 {b : BitVec 64} {M o o' : Nat} (hnw : NoWrap b M) (ho : o + o' < M) :
    (b + BitVec.ofNat 64 o + BitVec.ofNat 64 o').toNat = b.toNat + o + o' := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_off hnw ho]; omega

/-- **The table after the push**, from the count `n + 1`, the last chunk's length, and memory
agreeing elsewhere on the outer header and the chunks' headers. -/
theorem postRow_at {d d' : DataMem} {a : BitVec 64} {y : RowTable} {n : Nat}
    (hT : PreRow d a y n) (hO : NoWrap y.outer.ptr (24 * y.chunks.length))
    (hcnt : WordAt d' (a + 24#64) 8 (n + 1))
    (hlen : WordAt d' (y.outer.ptr + BitVec.ofNat 64 (24 * (n / chunkRows)) + 16#64) 8
      (n % chunkRows + 1))
    (hagA : ∀ i < 24, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hagO : ∀ p, InRange y.outer.ptr (24 * y.chunks.length) p →
      ¬ InRange (y.outer.ptr + BitVec.ofNat 64 (24 * (n / chunkRows) + 16)) 8 p →
      d'.get? p = d.get? p) :
    RowTableAl d' a (postRow y n) := by
  have hL := hT.nChunks
  set k := n / chunkRows with hk
  have hkL : k < y.chunks.length := by omega
  have hmod : n % chunkRows < chunkRows := Nat.mod_lt _ (by decide)
  have hlast := hT.lens k hkL
  have hmin : min chunkRows (n - chunkRows * k) = n % chunkRows := by
    rw [hk]; unfold chunkRows at *; omega
  have hlenL : (postRow y n).chunks.length = y.chunks.length := by simp [postRow]
  -- a chunk header's bytes
  have hhdr : ∀ i < y.chunks.length, ∀ p, InRange (y.outer.ptr + BitVec.ofNat 64 (24 * i)) 24 p →
      InRange y.outer.ptr (24 * y.chunks.length) p ∧
        (i ≠ k → ¬ InRange (y.outer.ptr + BitVec.ofNat 64 (24 * k + 16)) 8 p) := by
    intro i hi p hp
    have e1 := toNat_off hO (o := 24 * i) (by omega)
    have e2 := toNat_off hO (o := 24 * k + 16) (by omega)
    unfold NoWrap at hO
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1] at hp
    refine ⟨(ProverX64V3Clmul.Runtime.inRange_iff hO).2 ⟨by omega, by omega⟩, fun hne hq ↦ ?_⟩
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega), e2] at hq
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : 24 * i + 24 ≤ 24 * k := by omega
      omega
    · have : 24 * k + 24 ≤ 24 * i := by omega
      omega
  refine ⟨⟨?_, fun i hi ↦ ?_, hcnt, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, hT.cap⟩, hT.align.1, fun ch hch ↦ ?_⟩
  · rw [hlenL]
    exact ProverX64V3Clmul.Hints.VecHdrAt.of_agree hT.outer fun p hp ↦ by
      rw [← base_off a p]; unfold InRange at hp; exact hagA _ hp
  · rw [hlenL] at hi
    simp only [postRow, List.getElem_set]
    split
    · next hik =>
      subst hik
      obtain ⟨w0, w8, -, -⟩ := hT.chunks k hkL
      have hag : ∀ p, InRange (y.outer.ptr + BitVec.ofNat 64 (24 * k)) 16 p →
          d'.get? p = d.get? p := fun p hp ↦ by
        have hp24 : InRange (y.outer.ptr + BitVec.ofNat 64 (24 * k)) 24 p := by
          unfold InRange at hp ⊢; omega
        refine hagO p (hhdr k hkL p hp24).1 fun hq ↦ ?_
        have e1 := toNat_off hO (o := 24 * k) (by omega)
        have e2 := toNat_off hO (o := 24 * k + 16) (by omega)
        unfold NoWrap at hO
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1] at hp
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega), e2] at hq
        omega
      have e0 : y.outer.ptr + BitVec.ofNat 64 (24 * k) =
          y.outer.ptr + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
      rw [lastHdr_eq hkL]
      refine ⟨?_, ProverX64V3Clmul.Hints.WordAt.of_agreeIn (o := 8) w8 (by decide) hag, ?_, ?_⟩
      · rw [e0] at w0 ⊢; exact ProverX64V3Clmul.Hints.WordAt.of_agreeIn w0 (by decide) hag
      · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl] at hlen ⊢; exact hlen
      · rw [hT.caps k hkL]; omega
    · next hik =>
      exact ProverX64V3Clmul.Hints.VecHdrAt.of_agree (hT.chunks i hi) fun p hp ↦
        hagO p (hhdr i hi p hp).1 ((hhdr i hi p hp).2 (Ne.symm hik))
  · rw [hlenL] at hi
    simp only [postRow, List.getElem_set]
    split
    · next hik => subst hik; rw [lastHdr_eq hkL]; exact hT.caps k hkL
    · exact hT.caps i hi
  · rw [hlenL] at hi
    simp only [postRow, List.getElem_set]
    split
    · next hik =>
      subst hik
      show n % chunkRows + 1 = min chunkRows (n + 1 - chunkRows * (n / chunkRows))
      unfold chunkRows; omega
    · next hik =>
      rw [hT.lens i hi]
      have : i < k := by omega
      rw [hk] at this
      have h3 : chunkRows * (n / chunkRows) ≤ n := Nat.mul_div_le n chunkRows
      have h4 : chunkRows * (i + 1) ≤ chunkRows * (n / chunkRows) := Nat.mul_le_mul_left _ this
      show min chunkRows (n - chunkRows * i) = min chunkRows (n + 1 - chunkRows * i)
      rw [Nat.mul_succ] at h4
      omega
  · show (postRow y n).chunks.length = ((n + 1) + chunkRows - 1) / chunkRows
    rw [hlenL, hL, hk]; unfold chunkRows; omega
  · rcases List.mem_or_eq_of_mem_set hch with h | rfl
    · exact hT.align.2 ch h
    · rw [show (lastHdr y n, n % chunkRows + 1).1 = _ from lastHdr_eq hkL]
      exact hT.align.2 _ (List.getElem_mem hkL)

/-- **No new chunk** (`n % 2^14 ≠ 0`): the table at the drain's end. -/
theorem preRow_of {d : DataMem} {a : BitVec 64} {x : RowTable} {n : Nat} (h : RowTableAl d a x)
    (hn : x.count = n) (hm : n % chunkRows ≠ 0) : PreRow d a x n where
  outer := h.outer
  chunks := h.chunks
  count := hn ▸ h.count
  caps := h.caps
  lens i hi := hn ▸ h.lens i hi
  nChunks := by rw [h.nChunks, hn]; unfold chunkRows at *; omega
  cap := h.cap
  align := h.align

/-- The new chunk of `p`, empty. -/
@[expose] def newChunk (p : BitVec 64) : VecHdr × Nat := (⟨BitVec.ofNat 64 chunkRows, p⟩, 0)

/-- **A new chunk** (`n % 2^14 = 0`): the chunks' `Vec` now `o'`, the old chunks' headers
(full) in it, the new chunk's header after them, the count `n`. -/
theorem preRow_new {d d' : DataMem} {a : BitVec 64} {x : RowTable} {n : Nat}
    (h : RowTableAl d a x) (hn : x.count = n) (hm : n % chunkRows = 0) {o' : VecHdr}
    {p : BitVec 64} (hout : VecHdrAt d' a o' (x.chunks.length + 1))
    (hold : ∀ i (hi : i < x.chunks.length),
      VecHdrAt d' (o'.ptr + BitVec.ofNat 64 (24 * i)) x.chunks[i].1 x.chunks[i].2)
    (hnew : VecHdrAt d' (o'.ptr + BitVec.ofNat 64 (24 * x.chunks.length))
      ⟨BitVec.ofNat 64 chunkRows, p⟩ 0)
    (hcnt : WordAt d' (a + 24#64) 8 n) (hcap : 24 * o'.cap.toNat < 2 ^ 63) (ho : o'.ptr ≠ 0 ∧ o'.ptr.toNat % 8 = 0)
    (hp : p.toNat % 8 = 0) : PreRow d' a ⟨o', x.chunks ++ [newChunk p], n⟩ n := by
  have hL : x.chunks.length = n / chunkRows := by
    rw [h.nChunks, hn]; unfold chunkRows at *; omega
  refine ⟨by simpa using hout, fun i hi ↦ ?_, hcnt, fun i hi ↦ ?_, fun i hi ↦ ?_, by simp [hL], hcap,
    ho, fun ch hch ↦ (List.mem_append.1 hch).elim (h.align.2 ch) fun h' ↦ by rw [List.mem_singleton.1 h']; exact hp⟩
  · simp only [List.length_append, List.length_singleton] at hi
    simp only [List.getElem_append]
    split
    · exact hold i (by omega)
    · next =>
      obtain rfl : i = x.chunks.length := by omega
      simpa [newChunk] using hnew
  · simp only [List.length_append, List.length_singleton] at hi
    simp only [List.getElem_append]
    split
    · exact h.caps i (by omega)
    · simp [newChunk, chunkRows]
  · simp only [List.length_append, List.length_singleton] at hi
    simp only [List.getElem_append]
    split
    · next hi' => rw [h.lens i hi', hn]
    · next hi' =>
      obtain rfl : i = x.chunks.length := by omega
      simp only [newChunk, List.getElem_singleton, Nat.sub_self]
      rw [hL]; unfold chunkRows at *
      have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)
      omega

/-- The bytes a `Vec`'s growth copied, at the new block. -/
theorem get?_moved' {d d' : DataMem} {p p' : BitVec 64} {n j : Nat}
    (hb : BytesAt d' p' (bytesOf d p n)) (hj : j < n) (hm : (d.get? (p + BitVec.ofNat 64 j)).isSome) :
    d'.get? (p' + BitVec.ofNat 64 j) = d.get? (p + BitVec.ofNat 64 j) := by
  have := hb j (by simp [bytesOf]; omega)
  rw [this]
  simp only [bytesOf, List.getElem_map, List.getElem_range]
  cases e : d.get? (p + BitVec.ofNat 64 j) with
  | none => rw [e] at hm; cases hm
  | some x => rfl

/-- A word where memory holds another's bytes. -/
theorem wordAt_move {d d' : DataMem} {a a' : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' a' n v := by
  refine ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [he i (by simpa using hi)]

theorem add_lit_ofNat (x : BitVec 64) (c j : Nat) :
    x + BitVec.ofNat 64 c + BitVec.ofNat 64 j = x + BitVec.ofNat 64 (c + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **A header in a copied block**: at offset `24 i` of the old block, at the new one. -/
theorem vecHdr_moved {d d' : DataMem} {p p' : BitVec 64} {N i : Nat} {v : VecHdr} {len : Nat}
    (hb : BytesAt d' p' (bytesOf d p N)) (hi : 24 * i + 24 ≤ N)
    (h : VecHdrAt d (p + BitVec.ofNat 64 (24 * i)) v len) :
    VecHdrAt d' (p' + BitVec.ofNat 64 (24 * i)) v len := by
  obtain ⟨w0, w8, w16, hle⟩ := h
  have hmv : ∀ o < 24, (d.get? (p + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o)).isSome →
      d'.get? (p' + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) =
        d.get? (p + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) := fun o ho hs ↦ by
    rw [add_lit_ofNat] at hs ⊢
    rw [add_lit_ofNat]
    exact get?_moved' hb (by omega) hs
  have e : ∀ (x : BitVec 64) (c j : Nat), x + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 c +
      BitVec.ofNat 64 j = x + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (c + j) :=
    fun x c j ↦ by rw [BitVec.add_assoc _ (BitVec.ofNat 64 c), ← BitVec.ofNat_add]
  refine ⟨wordAt_move w0 fun j hj ↦ hmv j (by omega) (w0.1 j hj), ?_, ?_, hle⟩
  · refine wordAt_move w8 fun j hj ↦ ?_
    have := w8.1 j hj
    simp only [e] at this ⊢
    exact hmv _ (by omega) this
  · refine wordAt_move w16 fun j hj ↦ ?_
    have := w16.1 j hj
    simp only [e] at this ⊢
    exact hmv _ (by omega) this

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
