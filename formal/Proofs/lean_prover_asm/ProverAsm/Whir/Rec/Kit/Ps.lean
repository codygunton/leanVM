module

public import ProverAsm.Contract.Whir.RecCut
public import ProverAsm.Bus.X64.Kit
public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts

/-!
# The two forms of the `ProverState` in memory

The cuts of the recursive prover name a `ProverState`'s buffers with their capacities (`PsBufs`). The callees of the transcript name the headers of its `Vec`s (`PsHeap`), and ask its blocks live and apart.

- `heapOf`, `blocks_heapOf`: the same blocks.
- `toHeap`: from the cut to a callee, where the blocks are live and apart.
- `ofHeap`: back after a call that may have grown the proof.
-/

namespace ProverAsm.Whir.Rec

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir (PsBufs VecBytesAt)
open ProverAsm.Statement.TranscriptTier (PsHeap VecHdr VecHdrAt BlocksLive BytesVecAt)
open LeanVM.Protocol LeanVM.Protocol.Compile

@[expose] public section

/-- The header of a `Vec<u8>` in a buffer. -/
def hdrOf (b : BitVec 64 × Nat) : VecHdr := ⟨BitVec.ofNat 64 b.2, b.1⟩

/-- The headers of a `ProverState`'s `Vec`s from its buffers. -/
def heapOf (b : PsBufs) : PsHeap := ⟨hdrOf b.proof, hdrOf b.openings, b.each.map hdrOf⟩

/-- The buffers with another proof's. -/
def withProof (b : PsBufs) (v : VecHdr) : PsBufs := { b with proof := (v.ptr, v.cap.toNat) }

end

public section

theorem hdrOf_block {b : BitVec 64 × Nat} (h : b.2 < 2 ^ 63) (k : Nat) (hk : 0 < k) : (hdrOf b).block k = [(b.1, k * b.2)].filter fun r ↦ 0 < r.2 := by
  have e : (BitVec.ofNat 64 b.2).toNat = b.2 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold VecHdr.block hdrOf
  simp only
  by_cases h0 : b.2 = 0
  · simp [h0]
  · rw [ite_eq_right (fun hc ↦ h0 (by rw [← e, hc]; rfl)), e, List.filter_cons_of_pos (by simpa using Nat.mul_pos hk (by omega))]
    rfl

variable {d : DataMem} {p : BitVec 64} {sp : Sponge} {proof proof' : List UInt8} {openings : List (List UInt8)} {b : PsBufs} {σ : RtState}

/-- The capacities are below `2 ^ 63`. -/
theorem caps_lt (h : ProverAsm.Statement.Whir.ProverStateAt d p sp proof openings b) : b.proof.2 < 2 ^ 63 ∧ b.openings.2 < 2 ^ 63 ∧ ∀ e ∈ b.each, e.2 < 2 ^ 63 := by
  obtain ⟨-, ⟨-, -, -, -, h1, -⟩, -, -, -, -, h2, -, -, -, hl, he⟩ := h
  refine ⟨h1, h2, fun e hm ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  exact (he i (by omega) hi).2.2.2.2.1

/-- **The blocks are the same.** -/
theorem blocks_heapOf (h1 : b.proof.2 < 2 ^ 63) (h2 : b.openings.2 < 2 ^ 63) (h3 : ∀ e ∈ b.each, e.2 < 2 ^ 63) : (heapOf b).blocks = b.blocks := by
  have e : ∀ L : List (BitVec 64 × Nat), (∀ e ∈ L, e.2 < 2 ^ 63) → (L.map hdrOf).flatMap (·.block 1) = L.filter fun r ↦ 0 < r.2 := by
    intro L hL
    induction L with
    | nil => rfl
    | cons x L ih =>
      rw [List.map_cons, List.flatMap_cons, hdrOf_block (hL x (by simp)) 1 (by decide), ih fun e he ↦ hL e (List.mem_cons_of_mem _ he), Nat.one_mul, ← List.filter_append]
      rfl
  unfold PsHeap.blocks heapOf PsBufs.blocks
  simp only
  rw [hdrOf_block h1 1 (by decide), hdrOf_block h2 _ (by decide), e _ h3, Nat.one_mul, ← List.filter_append, ← List.filter_append]
  rfl

theorem off_eq (a : BitVec 64) (n : Nat) : off a n = a + BitVec.ofNat 64 n := rfl

/-- A `Vec<u8>` of the cut for a callee. -/
theorem bytesVec_of {a ptr : BitVec 64} {cap : Nat} {bs : List UInt8} (h : VecBytesAt d a ptr cap bs) (hl : BlocksLive σ d ((hdrOf (ptr, cap)).block 1)) :
    BytesVecAt σ d a (hdrOf (ptr, cap)) bs := by
  obtain ⟨h0, h8, h16, hle, hlt, -, -, hb⟩ := h
  have e : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨?_, ProverAsm.Bus.X64.wordAt_of_usizeAt h8, ProverAsm.Bus.X64.wordAt_of_usizeAt h16, ?_⟩, hl, hb⟩
  · show WordAt d a 8 (BitVec.ofNat 64 cap).toNat
    rw [e]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt h0
  · show bs.length ≤ (BitVec.ofNat 64 cap).toNat
    rw [e]; exact hle

/-- **The cut's `ProverState` for a callee**: its blocks live, and apart from each other and from the structure. -/
theorem toHeap (h : ProverAsm.Statement.Whir.ProverStateAt d p sp proof openings b) (hla : LiveApart σ d) (hl : ∀ x ∈ b.blocks, x ∈ σ.live)
    (hdis : TranscriptTier.Disjoint ((p, TranscriptTier.psSize) :: b.blocks)) : TranscriptTier.ProverStateAt σ d p sp proof openings (heapOf b) := by
  obtain ⟨c1, c2, c3⟩ := caps_lt h
  have hB := blocks_heapOf c1 c2 c3
  have live : ∀ bs : List (BitVec 64 × Nat), (∀ x ∈ bs, x ∈ (heapOf b).blocks) → BlocksLive σ d bs := fun bs hbs x hx ↦
    have hm := hl x (hB ▸ hbs x hx)
    ⟨hm, (hla.2.2 x hm).1, (hla.2.2 x hm).2.1⟩
  obtain ⟨hs, hp, ho0, ho8, ho16, hole, holt, -, -, -, hen, he⟩ := h
  have e : (BitVec.ofNat 64 b.openings.2).toNat = b.openings.2 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hs, bytesVec_of hp (live _ fun x hx ↦ ?_), ⟨?_, ?_, ?_, ?_⟩, live _ fun x hx ↦ ?_, ?_, fun i hi hi' ↦ ?_, hB ▸ hdis⟩
  · exact List.mem_append_left _ (List.mem_append_left _ hx)
  · show WordAt d _ 8 (BitVec.ofNat 64 b.openings.2).toNat
    rw [e]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt ho0
  · have := ProverAsm.Bus.X64.wordAt_of_usizeAt ho8
    rwa [off_eq, show BitVec.ofNat 64 272 = BitVec.ofNat 64 264 + 8#64 from rfl, ← BitVec.add_assoc] at this
  · have := ProverAsm.Bus.X64.wordAt_of_usizeAt ho16
    rwa [off_eq, show BitVec.ofNat 64 280 = BitVec.ofNat 64 264 + 16#64 from rfl, ← BitVec.add_assoc] at this
  · show openings.length ≤ (BitVec.ofNat 64 b.openings.2).toNat
    rw [e]; exact hole
  · exact List.mem_append_left _ (List.mem_append_right _ hx)
  · show (b.each.map hdrOf).length = _
    rw [List.length_map, hen]
  · have hj : i < b.each.length := by omega
    have e' : (heapOf b).slots[i] = hdrOf b.each[i] := List.getElem_map _
    rw [e']
    refine bytesVec_of (he i hi hj) (live _ fun x hx ↦ ?_)
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨hdrOf b.each[i], List.mem_map_of_mem (List.getElem_mem hj), hx⟩)

/-- A `Vec<u8>` of a callee for the cut. -/
theorem vecBytes_of {a : BitVec 64} {v : VecHdr} {bs : List UInt8} (h : BytesVecAt σ d a v bs) (hla : LiveApart σ d) (h0 : v.ptr ≠ 0) : VecBytesAt d a v.ptr v.cap.toNat bs := by
  obtain ⟨⟨w0, w8, w16, hle⟩, hb, hby⟩ := h
  have hc : v.cap.toNat < 2 ^ 63 ∧ NoWrap v.ptr v.cap.toNat := by
    by_cases hz : v.cap = 0
    · rw [hz]; exact ⟨by decide, by unfold NoWrap; have := v.ptr.isLt; simp; omega⟩
    · have hm := (hb (v.ptr, 1 * v.cap.toNat) (by unfold VecHdr.block; rw [ite_eq_right hz]; exact List.mem_singleton_self _)).1
      rw [Nat.one_mul] at hm
      exact ⟨Nat.lt_trans (hla.2.2 _ hm).2.2.2.1 (by decide), (hla.2.2 _ hm).2.1⟩
  have lt : ∀ x : BitVec 64, x.toNat < 2 ^ 64 := fun x ↦ x.isLt
  exact ⟨ProverAsm.Bus.X64.usizeAt_of_wordAt w0 (lt _), ProverAsm.Bus.X64.usizeAt_of_wordAt w8 (lt _), ProverAsm.Bus.X64.usizeAt_of_wordAt w16 (by omega), hle, hc.1, h0,
    by have := hc.2; unfold NoWrap at this ⊢; omega, hby⟩

/-- **A callee's `ProverState` for the cut**, its proof's `Vec` at `v`, which is the old one or not empty. `h0` is the cut's state before the call: no buffer's address is null, and the openings' are where they were. -/
theorem ofHeap {d0 : DataMem} {sp0 : Sponge} {v : VecHdr} (h0 : ProverAsm.Statement.Whir.ProverStateAt d0 p sp0 proof openings b)
    (h : TranscriptTier.ProverStateAt σ d p sp proof' openings { heapOf b with proof := v }) (hla : LiveApart σ d) (hv : v = hdrOf b.proof ∨ proof' ≠ []) :
    ProverAsm.Statement.Whir.ProverStateAt d p sp proof' openings (withProof b v) ∧ (withProof b v).blocks = ({ heapOf b with proof := v } : PsHeap).blocks := by
  obtain ⟨c1, c2, c3⟩ := caps_lt h0
  obtain ⟨-, ⟨-, -, -, -, -, p0, -⟩, -, -, -, -, -, q0, q8, qn, hen, he⟩ := h0
  obtain ⟨hs, hp, ⟨o0, o8, o16, ole⟩, -, -, hsl, -⟩ := h
  have e : (BitVec.ofNat 64 b.openings.2).toNat = b.openings.2 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hv0 : v.ptr ≠ 0 := by
    rcases hv with rfl | hv
    · exact p0
    · obtain ⟨⟨-, -, -, hle⟩, hb, -⟩ := hp
      have hz : v.cap ≠ 0 := fun hz ↦ by
        rw [hz] at hle
        exact hv (List.length_eq_zero_iff.mp (Nat.le_zero.mp hle))
      exact (hla.2.2 _ (hb (v.ptr, 1 * v.cap.toNat) (by unfold VecHdr.block; rw [ite_eq_right hz]; exact List.mem_singleton_self _)).1).2.2.1
  have hpv := vecBytes_of hp hla hv0
  have hB := blocks_heapOf (b := withProof b v) hpv.2.2.2.2.1 c2 c3
  have hH : heapOf (withProof b v) = { heapOf b with proof := v } := by
    unfold heapOf withProof hdrOf
    simp
  refine ⟨⟨hs, hpv, ?_, ?_, ?_, ?_, c2, q0, q8, qn, hen, fun i hi hi' ↦ ?_⟩, by rw [← hB, hH]⟩
  · have := ProverAsm.Bus.X64.usizeAt_of_wordAt o0 (BitVec.isLt _)
    rw [show ({ heapOf b with proof := v } : PsHeap).openings.cap.toNat = b.openings.2 from e] at this
    exact this
  · have := ProverAsm.Bus.X64.usizeAt_of_wordAt o8 (BitVec.isLt _)
    rw [BitVec.add_assoc] at this
    exact this
  · have hlt : openings.length < 2 ^ 64 := Nat.lt_of_le_of_lt ole (BitVec.isLt _)
    have := ProverAsm.Bus.X64.usizeAt_of_wordAt o16 hlt
    rw [BitVec.add_assoc] at this
    exact this
  · exact e ▸ ole
  · have hj : i < b.each.length := hi'
    have hs' : i < ({ heapOf b with proof := v } : PsHeap).slots.length := by show i < (b.each.map hdrOf).length; rw [List.length_map]; exact hj
    have h1 := hsl i hi hs'
    have e' : ({ heapOf b with proof := v } : PsHeap).slots[i] = hdrOf b.each[i] := List.getElem_map _
    rw [e'] at h1
    have h2 := vecBytes_of h1 hla (he i hi hj).2.2.2.2.2.1
    have e2 : (hdrOf b.each[i]).cap.toNat = b.each[i].2 := by
      show (BitVec.ofNat 64 b.each[i].2).toNat = _
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := c3 _ (List.getElem_mem hj); omega)
    rw [e2] at h2
    exact h2

end

#guard_axioms toHeap
#guard_axioms ofHeap

end ProverAsm.Whir.Rec
