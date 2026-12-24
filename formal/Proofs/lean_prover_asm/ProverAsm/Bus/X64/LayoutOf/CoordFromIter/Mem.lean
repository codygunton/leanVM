module

public import ProverAsm.Bus.X64.LayoutOf.CoordFromIter.Contract
public import ProverAsm.Bus.X64.LayoutOf.CoordFromIter.CoordFrame
public import ProverAsm.Bus.X64.LayoutOf.CoordFromIter.Model
public import ProverAsm.Bus.X64.LayoutTables.Term.Alloc
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Live

/-!
# `coords`: the heap along the run

The function's frame is 272 bytes (`Term`'s frame with `F = 272`, no region of its callees'). Along the run
the blocks it allocated (`news`) are live, handed out of the runtime's memory or of what was not data memory
at the entry, the others live as at the entry (`Mem`). They hold the result so far (`Res`, `ResAt`): the
outer buffer `ob` with the tuples done, each a `Vec<Coord>` with its blocks; the tuple's buffer `tb` with its
coordinates done, each with its blocks. What they read (`Res.foot`) is in those blocks (`foot_in`); a change
of memory off it keeps them (`ResAt.move`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.CoordFromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutOf
open ProverAsm.Bus.X64.LayoutOf.DyingNext (inRange_nat inRange_off apart_of_mem)
open ProverAsm.Model.Layout (Coord)
open ProverAsm.Model.Layout.Verifier (FormRs)

set_option Elab.async false

@[expose] public section

/-- A block: its address and its bytes. -/
abbrev Blk := BitVec 64 × Nat

/-! ## The blocks the call allocated -/

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData)

/-- **The heap with the blocks `news` allocated**: the direction flag clear; the hole left alone; the runtime at some `σ`, owning
only what it owned at the entry or what was not data memory then (`RtOk`), its live blocks `news` and the
entry's, up to order; each of `news` handed out of the runtime's memory or of what was not data memory at the
entry, none of it the runtime's now (`NewBlk`). -/
def Mem (news : List Blk) (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ ∃ σ, RtOk rt σ0 m0 σ d ∧ σ.live.Perm (news ++ σ0.live) ∧
    ∀ b ∈ news, NewBlk σ0 m0 σ d b.1 b.2

end

section
variable [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {news news' : List Blk}
  {d d' : MachineData}

/-- **The heap at the entry**: no block allocated. -/
theorem mem_entry {S : Nat} (h : RtPre rt S σ0 m0) (hdf : m0.df = false) : Mem rt σ0 m0 [] m0 :=
  ⟨hdf, HoleKept.refl m0, σ0, ⟨⟨h.2.1, h.2.2.1, h.2.2.2.2.1⟩, fun _ h => .inl h⟩, by simp,
    fun _ h => by cases h⟩

/-- The heap with its blocks reordered. -/
theorem Mem.perm (h : Mem rt σ0 m0 news d) (hp : news.Perm news') : Mem rt σ0 m0 news' d := by
  obtain ⟨hdf, hh, σ, hrt, hl, hnb⟩ := h
  exact ⟨hdf, hh, σ, hrt, hl.trans (hp.append_right _), fun b hb => hnb b (hp.mem_iff.mpr hb)⟩

/-- **A block the call allocated**: live, of `0 < n < 2^63` bytes at a nonzero address, ending below
`2^64`, apart from the runtime's GOT slots, each byte the runtime's at the entry or not data memory then,
none of them the runtime's now, data memory. -/
theorem Mem.blk (h : Mem rt σ0 m0 news d) {b : Blk} (hb : b ∈ news) :
    ∃ σ, RtOk rt σ0 m0 σ d ∧ b ∈ σ.live ∧ NewBlk σ0 m0 σ d b.1 b.2 ∧ 0 < b.2 ∧ b.2 < 2 ^ 63 ∧
      b.1 ≠ 0 ∧ b.1.toNat + b.2 < 2 ^ 64 ∧ GotApart b.1 b.2 := by
  obtain ⟨-, -, σ, hrt, hl, hnb⟩ := h
  have hlive : b ∈ σ.live := hl.mem_iff.mpr (List.mem_append_left _ hb)
  obtain ⟨-, -, h0, h63, hpos, hend⟩ := hrt.1.2.1.2.2 b hlive
  exact ⟨σ, hrt, hlive, hnb b hb, hpos, h63, h0, hend, hrt.1.2.2.2.1 b hlive⟩

/-- **The blocks the call allocated are pairwise apart**, and apart from the entry's live blocks. -/
theorem Mem.apart (h : Mem rt σ0 m0 news d) :
    (news ++ σ0.live).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
  obtain ⟨-, -, σ, hrt, hl, -⟩ := h
  exact (hl.pairwise_iff fun h => DyingNext.apart_symm h).mp hrt.1.2.1.2.1

/-- Two of the blocks the call allocated, different, are apart. -/
theorem Mem.apart2 (h : Mem rt σ0 m0 news d) {b b' : Blk} (hb : b ∈ news) (hb' : b' ∈ news)
    (hne : b ≠ b') : Apart b.1 b.2 b'.1 b'.2 :=
  apart_of_mem h.apart (List.mem_append_left _ hb) (List.mem_append_left _ hb') hne

/-- **A byte of a block the call allocated** is the runtime's at the entry or was not data memory then. -/
theorem Mem.byte (h : Mem rt σ0 m0 news d) {b : Blk} (hb : b ∈ news) {p : BitVec 64}
    (hp : b.1.toNat ≤ p.toNat ∧ p.toNat < b.1.toNat + b.2) : σ0.own p ∨ Unm m0 p := by
  obtain ⟨σ, -, -, hnb, -, -, -, hend, -⟩ := h.blk hb
  have he : p = b.1 + BitVec.ofNat 64 (p.toNat - b.1.toNat) :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  rw [he]
  exact (hnb.2.2 _ (by omega)).1

/-- **The heap across a change of memory** that keeps data memory, the runtime's state, the direction flag
and the hole. -/
theorem Mem.keep (h : Mem rt σ0 m0 news d) (hk : Kept d.dmem d'.dmem)
    (hrt : ∀ σ, RtOk rt σ0 m0 σ d → RtOk rt σ0 m0 σ d') (hdf : d'.df = false) (hh : HoleKept d d') :
    Mem rt σ0 m0 news d' := by
  obtain ⟨-, hh0, σ, hr, hl, hnb⟩ := h
  exact ⟨hdf, hh0.trans hh, σ, hrt σ hr, hl, fun b hb => (hnb b hb).kept hk⟩

/-- **A frame's byte is in no block the call allocated**: it was data memory at the entry, not the
runtime's. -/
theorem Mem.not_frame (h : Mem rt σ0 m0 news d) {b : Blk} (hb : b ∈ news) {p : BitVec 64}
    (hm : (m0.dmem.get? p).isSome) (ho : ¬σ0.own p) :
    ¬(b.1.toNat ≤ p.toNat ∧ p.toNat < b.1.toNat + b.2) := fun hp => by
  rcases h.byte hb hp with h' | h'
  · exact ho h'
  · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm

end

/-! ## The result so far -/

/-- **The result so far**: the outer buffer and the tuples done (their buffers and shapes), the tuple's
buffer and its coordinates' shapes. -/
structure Res where
  ob : Buf
  done : List (Buf × List CShape)
  tb : Buf
  sh : List CShape

/-- The blocks of the tuples done. -/
def doneBlocks (done : List (Buf × List CShape)) : List Blk := done.flatMap fun x ↦ vecBlocks x.1 x.2

/-- **The result's blocks.** -/
def Res.blocks (r : Res) : List Blk :=
  r.ob.block 24 ++ doneBlocks r.done ++ r.tb.block 32 ++ CShape.blocksL r.sh

/-- **What the result reads, at tuple `i` and form `j`**: the outer buffer's first `i` slots, the tuple's
buffer's first `j`, the tuples' and coordinates' blocks. -/
def Res.foot (r : Res) (i j : Nat) : List Blk :=
  [(r.ob.ptr, 24 * i), (r.tb.ptr, 32 * j)] ++ doneBlocks r.done ++ CShape.blocksL r.sh

/-- **The result at tuple `i` and form `j`**: the `i` tuples done, `Vec<Coord>`s in the outer buffer holding
`css`' first `i`; the tuple's first `j` coordinates in its buffer. -/
def ResAt (css : List (List Coord)) (d : DataMem) (r : Res) (i j : Nat) : Prop :=
  r.done.length = i ∧
    (∀ i' (h : i' < r.done.length), CoordsIn d (off r.ob.ptr (24 * i')) (css.getD i' []) r.done[i'].1 r.done[i'].2) ∧
    CoordsInL d r.tb.ptr ((css.getD i []).take j) r.sh

theorem off_off' (p : BitVec 64) (a b : Nat) : off (off p a) b = off p (a + b) := by
  simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The bytes of a range of a block that does not wrap. -/
theorem inRegions_range {b : BitVec 64} {n o w : Nat} (_hnw : b.toNat + n ≤ 2 ^ 64) (hn : n < 2 ^ 64) (how : o + w ≤ n)
    {bs : List Blk} (hb : (b, n) ∈ bs) : ∀ t < w, InRegions bs (off b o + BitVec.ofNat 64 t) := by
  intro t ht
  refine ⟨(b, n), hb, ?_⟩
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_off (by omega) (by omega)

/-- **The result across a change of memory** that keeps what it reads, its ranges not wrapping. -/
theorem ResAt.move {css : List (List Coord)} {d d' : DataMem} {r : Res} {i j : Nat}
    (h : ResAt css d r i j) (hob : r.ob.ptr.toNat + 24 * i ≤ 2 ^ 64) (htb : r.tb.ptr.toNat + 32 * j ≤ 2 ^ 64)
    (hob' : 24 * i < 2 ^ 64) (htb' : 32 * j < 2 ^ 64)
    (ha : Agree d d' (r.foot i j)) : ResAt css d' r i j := by
  obtain ⟨hl, hd, hc⟩ := h
  have hfoot : ∀ x ∈ doneBlocks r.done ++ CShape.blocksL r.sh, x ∈ r.foot i j := fun x hx => by
    simp only [Res.foot, List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with hx | hx
    · exact .inl (.inr hx)
    · exact .inr hx
  refine ⟨hl, fun i' hi' => ?_, ?_⟩
  · refine CoordsIn.move (hd i' hi') (fun t ht => ?_) (ha.mono fun x hx => hfoot x (List.mem_append_left _ ?_))
    · refine ha _ ?_
      exact inRegions_range (b := r.ob.ptr) (n := 24 * i) (o := 24 * i') (w := 24) hob hob' (by omega)
        (bs := r.foot i j) (by simp [Res.foot]) t ht
    · simp only [doneBlocks, List.mem_flatMap]
      exact ⟨r.done[i'], List.getElem_mem hi', hx⟩
  · have hlen : ((css.getD i []).take j).length ≤ j := List.length_take_le _ _
    refine CoordsInL.move hc (fun k hk => fun t ht => ha _ ?_)
      (ha.mono fun x hx => hfoot x (List.mem_append_right _ hx))
    exact inRegions_range (b := r.tb.ptr) (n := 32 * j) (o := 32 * k) (w := 32) htb htb' (by omega)
      (bs := r.foot i j) (by simp [Res.foot]) t ht

/-! ## Appending to the result -/

theorem coordsInL_append {d : DataMem} {c : Coord} {s : CShape} :
    ∀ {p : BitVec 64} {cs : List Coord} {ss : List CShape}, ss.length = cs.length →
      (CoordsInL d p (cs ++ [c]) (ss ++ [s]) ↔
        CoordsInL d p cs ss ∧ CoordIn d (off p (32 * cs.length)) c s)
  | p, [], [], _ => by
    simp only [List.nil_append, CoordsInL, and_true, List.length_nil, Nat.mul_zero, true_and]
    rw [off, BitVec.add_zero]
  | p, x :: cs, y :: ss, hl => by
    simp only [List.cons_append, CoordsInL, List.length_cons]
    rw [coordsInL_append (p := off p 32) (by simpa using hl), off_off',
      show 32 + 32 * cs.length = 32 * (cs.length + 1) by omega]
    exact and_assoc.symm
  | _, [], _ :: _, hl | _, _ :: _, [], hl => by simp at hl

end

end ProverAsm.Bus.X64.LayoutOf.CoordFromIter
