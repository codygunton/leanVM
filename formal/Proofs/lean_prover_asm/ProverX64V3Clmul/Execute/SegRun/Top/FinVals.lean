module

public import ProverX64V3Clmul.Execute.SegRun.Top.OutLay
public import ProverX64V3Clmul.Execute.SegRun.Top.Site
import ProverAsm.Heavy

/-!
# `finish`'s values at the cut `AtFin` (x86-64)

`finish` takes its values from memory: the outputs' array and count from the frame, the headers from the outputs and the run. `finG` reads them there,
so it is one value of `FinG` for a memory, a pool and the stack's parts; only the outputs' blocks and the fixups' list are given to it.

- `tab_vals`: the words of a table of rows are its header's, its chunks' and its count;
- `count_blocks`: how many blocks of at least `s` bytes can be live at once.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowsAt)
open ProverX64V3Clmul.Pool.FinishCall (ASrc FinG SiteG outA)
open ProverX64V3Clmul.Trace.Append (Tbl centry)

@[expose] public section

/-- The address in the word at `a`. -/
def ptrAt (d : DataMem) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (wordOf d a 8)

/-- The `Vec`'s header at `a`. -/
def hdrAt (d : DataMem) (a : BitVec 64) : VecHdr := ⟨ptrAt d a, ptrAt d (a + 8#64)⟩

/-- The `n` bytes from `a`. -/
def bytesOf (d : DataMem) (a : BitVec 64) (n : Nat) : List UInt8 := (List.range n).map fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0

/-- **What `RowSet::append` reads**, as memory `d` has it: the `RowSet` at `rows`, the `L` outputs from `base`, output `j` owning the blocks `obl j`. -/
def srcOf (d : DataMem) (rows base : BitVec 64) (L : Nat) (obl : Nat → List Region) : ASrc where
  start tb := wordOf d (rows + BitVec.ofNat 64 (tb.H + 24)) 8
  hc0 tb := hdrAt d (rows + BitVec.ofNat 64 tb.H)
  c0 tb := wordOf d (rows + BitVec.ofNat 64 tb.H + 16#64) 8
  cp0 tb c := ptrAt d (centry (hdrAt d (rows + BitVec.ofNat 64 tb.H)).ptr c + 8#64)
  op j := ptrAt d (outA base j + 32#64)
  ol j := wordOf d (outA base j + 40#64) 8
  cp tb j := ptrAt d (outA base j + 48#64 + BitVec.ofNat 64 (tb.H + 8))
  nc tb j := wordOf d (outA base j + 48#64 + BitVec.ofNat 64 (tb.H + 16)) 8
  cl tb j c := wordOf d (ptrAt d (outA base j + 48#64 + BitVec.ofNat 64 (tb.H + 8)) + BitVec.ofNat 64 (24 * c) + 16#64) 8
  src tb j c := ptrAt d (ptrAt d (outA base j + 48#64 + BitVec.ofNat 64 (tb.H + 8)) + BitVec.ofNat 64 (24 * c) + 8#64)
  Bs := (base, 584 * L) :: (List.range L).flatMap obl

/-- **The stacks of `finish`'s callees**: `do_reserve_and_handle`'s, `memcpy`'s, the allocation's, `RowSet::append`'s and its futex wake's. -/
structure StackParts where
  Sr : Nat
  Sm : Nat
  Sa : Nat
  Sap : Nat
  Sw : Nat

variable [Kraken.Labels]

/-- **`finish`'s values at memory `d`**, in the call `c`, the pool at `P`, the runtime at `σ`, the scratches' lines `l`. -/
def finG (c : Ctx) (P : PoolPlace) (σ : RtState) (l : Nat → BitVec 64 × Nat) (d : DataMem) (obl : Nat → List Region)
    (fx : Nat → List (BitVec 64 × Nat)) (z : StackParts) : FinG where
  toSiteG := site c P σ l d
  sv := c.la
  h0 := hdrAt d c.la
  len0 := wordOf d (c.la + 16#64) 8
  B0 := bytesOf d (ptrAt d (c.la + 8#64)) (200 * wordOf d (c.la + 16#64) 8)
  base := ptrAt d (c.R + 24#64)
  L := wordOf d (c.R + 16#64) 8
  ln j := ptrAt d (outA (ptrAt d (c.R + 24#64)) j + 568#64)
  nl j := wordOf d (outA (ptrAt d (c.R + 24#64)) j + 576#64) 8
  rows := c.ra + 48#64
  A := srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl
  fx := fx
  tot := ptrAt d (c.ra + 32#64)
  seg j := ptrAt d (outA (ptrAt d (c.R + 24#64)) j + 32#64)
  P := wordOf d (c.ra + 40#64) 8
  Sr := z.Sr
  Sm := z.Sm
  Sa := z.Sa
  Sap := z.Sap
  Sw := z.Sw

end

public section

variable {d : DataMem}

/-! ## Words -/

theorem word_self {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : WordAt d a 8 (wordOf d a 8) := ⟨h.1, rfl⟩

theorem ptrAt_toNat (d : DataMem) (a : BitVec 64) : (ptrAt d a).toNat = wordOf d a 8 := by
  unfold ptrAt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := wordOf_lt_pow d a 8; norm_num at this ⊢; omega)]

theorem ptr_self {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : WordAt d a 8 (ptrAt d a).toNat := ⟨h.1, (ptrAt_toNat d a).symm⟩

theorem ptrAt_eq {a v : BitVec 64} (h : WordAt d a 8 v.toNat) : ptrAt d a = v := BitVec.eq_of_toNat_eq ((ptrAt_toNat d a).trans h.2)

theorem hdrAt_eq {a : BitVec 64} {h : VecHdr} (h1 : WordAt d a 8 h.cap.toNat) (h2 : WordAt d (a + 8#64) 8 h.ptr.toNat) : hdrAt d a = h := by
  unfold hdrAt
  rw [ptrAt_eq h1, ptrAt_eq h2]

theorem hdrAt_vec {a : BitVec 64} {h : VecHdr} {n : Nat} (hv : VecHdrAt d a h n) : hdrAt d a = h := hdrAt_eq hv.1 hv.2.1

theorem bytesOf_length (d : DataMem) (a : BitVec 64) (n : Nat) : (bytesOf d a n).length = n := by
  unfold bytesOf
  rw [List.length_map, List.length_range]

theorem bytesOf_at {a : BitVec 64} {n : Nat} (h : Mapped d a n) : BytesAt d a (bytesOf d a n) := fun i hi ↦ by
  have hm := h i (by rwa [bytesOf_length] at hi)
  have e : (bytesOf d a n)[i] = (d.get? (a + BitVec.ofNat 64 i)).getD 0 := by simp only [bytesOf, List.getElem_map, List.getElem_range]
  rw [e]
  cases e : d.get? (a + BitVec.ofNat 64 i) with
  | none => rw [e] at hm; exact absurd hm (by simp)
  | some v => rfl

/-! ## A table's words -/

/-- **A table's words**: its header, its chunks' count, its rows' count; chunk `i`'s entry its address and its rows. -/
theorem tab_vals {a : BitVec 64} {x : RowsHdr} {N : Nat} (h : RowsAt d a x N) :
    hdrAt d a = x.outer ∧ wordOf d (a + 16#64) 8 = x.chunks.length ∧ wordOf d (a + 24#64) 8 = N ∧
      ∀ i (hi : i < x.chunks.length), WordAt d (centry x.outer.ptr i + 8#64) 8 x.chunks[i].ptr.toNat ∧
        WordAt d (centry x.outer.ptr i + 16#64) 8 (min 16384 (N - 16384 * i)) ∧ x.chunks[i].cap.toNat = 16384 :=
  ⟨hdrAt_vec h.1, h.1.2.2.1.2, h.2.1.2, fun i hi ↦ ⟨(h.2.2.2 i hi).2.2.1, (h.2.2.2 i hi).2.2.2.1, (h.2.2.2 i hi).1⟩⟩

/-- A table's chunk `i` is a block of its chunks', of `2 ^ 14` rows. -/
theorem chunk_mem {a : BitVec 64} {x : RowsHdr} {N : Nat} (h : RowsAt d a x N) (tb : Tbl) {i : Nat} (hi : i < x.chunks.length) :
    (x.chunks[i].ptr, tb.cb) ∈ x.chunks.flatMap (·.block tb.kind.size) := by
  have hc := (h.2.2.2 i hi).1
  have h0 : x.chunks[i].cap ≠ 0 := fun h0 ↦ by
    rw [h0] at hc
    exact absurd hc (by decide)
  refine List.mem_flatMap.2 ⟨_, List.getElem_mem hi, ?_⟩
  have := mem_vecBlock x.chunks[i] tb.kind.size h0
  rwa [hc, Nat.mul_comm] at this

/-- A table's chunks' blocks are its chunks, one each. -/
theorem chunks_map {a : BitVec 64} {x : RowsHdr} {N : Nat} (h : RowsAt d a x N) (tb : Tbl) :
    x.chunks.flatMap (·.block tb.kind.size) = x.chunks.map fun v ↦ (v.ptr, tb.cb) := by
  rw [← List.flatMap_singleton' (x.chunks.map _), List.flatMap_map]
  refine List.flatMap_congr fun v hv ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hc := (h.2.2.2 i hi).1
  have h0 : x.chunks[i].cap ≠ 0 := fun h0 ↦ by
    rw [h0] at hc
    exact absurd hc (by decide)
  simp only [VecHdr.block, h0, ↓reduceIte, hc, Tbl.cb, Nat.mul_comm]

/-! ## How many blocks are live -/

/-- Live blocks of a list without repetition are apart. -/
theorem apart_of_nodup {σ : RtState} (la : LiveApart σ d) {bs : List Region} (hn : bs.Nodup) (hl : ∀ b ∈ bs, b ∈ σ.live) :
    bs.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 :=
  List.Pairwise.imp_of_mem (fun {a b} ha hb hne ↦ by
    rcases Pool.FinishCall.pairwise_mem' la.2.1 (hl a ha) (hl b hb) hne with h | h
    · exact h
    · unfold Apart at *; omega) hn

/-- Blocks that are apart and do not wrap around have at most `2 ^ 64` bytes together: the bytes of the first ones lie in a set of that size. -/
theorem blocks_card : ∀ {bs : List Region}, bs.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) → (∀ b ∈ bs, NoWrap b.1 b.2) →
    ∃ S : Finset Nat, S.card = (bs.map (·.2)).sum ∧ ∀ x ∈ S, x < 2 ^ 64 ∧ ∃ b ∈ bs, b.1.toNat ≤ x ∧ x < b.1.toNat + b.2
  | [], _, _ => ⟨∅, rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | b :: bs, hp, hw => by
    rw [List.pairwise_cons] at hp
    obtain ⟨S, hS, hm⟩ := blocks_card hp.2 fun b hb ↦ hw b (.tail _ hb)
    have hb := hw b (.head _)
    unfold NoWrap at hb
    have hd : Disjoint (Finset.Ico b.1.toNat (b.1.toNat + b.2)) S := by
      rw [Finset.disjoint_left]
      intro x hx hxS
      obtain ⟨-, b', hb', h1, h2⟩ := hm x hxS
      have := hp.1 b' hb'
      rw [Finset.mem_Ico] at hx
      unfold Apart at this
      omega
    refine ⟨Finset.Ico b.1.toNat (b.1.toNat + b.2) ∪ S, ?_, fun x hx ↦ ?_⟩
    · rw [Finset.card_union_of_disjoint hd, Nat.card_Ico, hS, List.map_cons, List.sum_cons]
      omega
    · rcases Finset.mem_union.1 hx with hx | hx
      · rw [Finset.mem_Ico] at hx
        exact ⟨by omega, b, .head _, hx.1, hx.2⟩
      · obtain ⟨h1, b', hb', h2⟩ := hm x hx
        exact ⟨h1, b', .tail _ hb', h2⟩

/-- **Live blocks of at least `s` bytes each are at most `2 ^ 64 / s`.** -/
theorem count_blocks {σ : RtState} (la : LiveApart σ d) {bs : List Region} (hn : bs.Nodup) (hl : ∀ b ∈ bs, b ∈ σ.live) {s : Nat}
    (hs : ∀ b ∈ bs, s ≤ b.2) : s * bs.length ≤ 2 ^ 64 := by
  obtain ⟨S, hS, hm⟩ := blocks_card (apart_of_nodup la hn hl) fun b hb ↦ (la.2.2 b (hl b hb)).2.1
  have h1 : S.card ≤ 2 ^ 64 := by
    have := Finset.card_le_card (show S ⊆ Finset.range (2 ^ 64) from fun x hx ↦ Finset.mem_range.2 (hm x hx).1)
    rwa [Finset.card_range] at this
  have h2 : ∀ l : List Region, (∀ b ∈ l, s ≤ b.2) → s * l.length ≤ (l.map (·.2)).sum := fun l ↦ by
    induction l with
    | nil => intro _; simp
    | cons b l ih =>
      intro h
      have h3 := ih fun b hb ↦ h b (.tail _ hb)
      have h4 := h b (.head _)
      rw [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
      omega
  exact (h2 bs hs).trans (hS ▸ h1)

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.count_blocks
