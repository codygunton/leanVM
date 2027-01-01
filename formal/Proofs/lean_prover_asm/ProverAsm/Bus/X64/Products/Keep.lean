module

public import ProverAsm.Bus.X64.Products.Round.Frame
public import ProverAsm.Bus.X64.Products.Kit.Frame
import ProverAsm.Bus.X64.LayoutTables.Heap
import ProverAsm.Bus.X64.LeaveGroups.Frame
import all ProverAsm.Contract.Bus.Lanes
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Runtime.Bytes
import ProverAsm.Heavy

/-!
# The heads of `prove_products_with` across a step that leaves their bytes alone

A walk, a `free` or a call changes some ranges of the frame and some blocks. What a head says of the other bytes holds after it. Each lemma here carries one part of a head from a memory `d` to `d'`: a part
with words in the frame from `FrSame`, with the ranges `L` that the step may change clear of its words; a part with a buffer from `OwnSame`, with the buffer's block among the blocks that are the same.
-/

namespace ProverAsm.Bus.X64.Products.Frame

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

public section

/-! ## Bytes -/

/-- The `n` bytes at `a` are the same. -/
@[expose] def Ag (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop := ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

variable {d d' : DataMem} {m0 : MachineData} {L : List (Nat × Nat)} {own : List (BitVec 64 × Nat)} {a : BitVec 64}

theorem Ag.part {n : Nat} (h : Ag d d' a n) {o k : Nat} (ho : o + k ≤ n) : Ag d d' (off a o) k := fun i hi ↦ by
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

theorem Ag.head {n k : Nat} (h : Ag d d' a n) (hk : k ≤ n) : Ag d d' a k := fun i hi ↦ h i (by omega)

theorem Ag.at {n : Nat} (h : Ag d d' a n) {q : BitVec 64} (hq : InRange a n q) : d'.get? q = d.get? q := by
  have := h _ hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

theorem Ag.bytes {bs : List UInt8} (h : BytesAt d a bs) (hs : Ag d d' a bs.length) : BytesAt d' a bs := fun i hi ↦ (hs i hi).trans (h i hi)

theorem Ag.word {n v : Nat} (h : WordAt d a n v) (hs : Ag d d' a n) : WordAt d' a n v := h.of_agree hs

theorem Ag.usize {n : Nat} (h : UsizeAt d a n) (hs : Ag d d' a 8) : UsizeAt d' a n := ProverAsm.Bus.X64.LeaveGroups.usizeAt_frame h hs

theorem Ag.es {xs : List E} (h : EsAt d a xs) (hs : Ag d d' a (24 * xs.length)) : EsAt d' a xs :=
  ⟨h.1, Ag.bytes h.2 fun i hi ↦ hs i (by rwa [ProverAsm.Bus.X64.LayoutTables.esBytes_length] at hi)⟩

theorem Ag.ranges {rs : List (Nat × Nat)} (h : RangesAt d a rs) (hs : Ag d d' a (16 * rs.length)) : RangesAt d' a rs :=
  ⟨h.1, fun i hi ↦ ⟨Ag.usize (h.2 i hi).1 (hs.part (by omega)), Ag.usize (h.2 i hi).2 (hs.part (by omega))⟩⟩

/-- The bytes of a held block that stays. -/
theorem _root_.ProverAsm.Bus.X64.Products.Kit.OwnSame.ag (h : OwnSame own d d') {b : BitVec 64 × Nat} (hb : b ∈ own) {n : Nat} (hn : n ≤ b.2) : Ag d d' b.1 n := fun i hi ↦
  h b hb _ (by
    show (b.1 + BitVec.ofNat 64 i - b.1).toNat < b.2
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega))

/-- The first elements of a buffer that stays. -/
theorem Buf.ag {b : Buf} {z n : Nat} (h : OwnSame own d d') (hb : ∀ x ∈ b.block z, x ∈ own) (hn : n ≤ b.cap) : Ag d d' b.ptr (z * n) := by
  by_cases h0 : b.cap = 0
  · intro i hi
    obtain rfl : n = 0 := by omega
    exact absurd hi (by simp)
  · exact h.ag (b := (b.ptr, z * b.cap)) (hb _ (by simp [Buf.block, h0])) (Nat.mul_le_mul_left _ hn)

/-- `n` bytes of the frame at `o`, where the step changes none. -/
theorem _root_.ProverAsm.Bus.X64.Products.Kit.FrSame.ag (h : FrSame m0 L d d') {o n : Nat} (hc : clear L o n = true) (ho : o + n ≤ 3072) : Ag d d' (gf m0 o) n := fun _ hi ↦ h.byte hc ho hi

/-- A `Vec`'s three words. -/
theorem Buf.At.keep {b : Buf} {n : Nat} (h : b.At d a n) (hs : Ag d d' a 24) : b.At d' a n :=
  ⟨Ag.usize h.cap (hs.head (by omega)), Ag.usize h.ptr (hs.part (by omega)), Ag.usize h.len (hs.part (by omega)), h.le, h.small, h.ne, h.aligned⟩

/-! ## The parts of a head -/

section
variable {g : ProductsArgs} {B : Bufs} {m m' : MachineData} {tb : BitVec 64}

/-- The words of `Fixed` and of `Ends`. -/
@[expose] def fixedOffs : List Nat := [64, 72, 120, 2912, 1208, 1200, 2304, 1720, 480, 632]

@[inherit_doc fixedOffs, expose] def endsOffs : List Nat := [2904, 2896, 2888, 2928, 2600, 2920, 600, 592, 2608, 640, 1712]

theorem clears {os : List Nat} (h : (os.all fun o ↦ clear L o && Nat.ble (o + 8) 3072) = true) {o : Nat} (ho : o ∈ os) : clear L o = true ∧ o + 8 ≤ 3072 := by
  have := List.all_eq_true.mp h o ho
  simpa only [Bool.and_eq_true, Nat.ble_eq] using this

theorem run_block (t : Fin 3) : ∀ x ∈ (Buf.mk (B.runs t) (g.leaves t).ones.length).block 16, x ∈ B.runBlocks g := fun _ hx ↦ List.mem_flatMap.mpr ⟨t, List.mem_finRange t, hx⟩

/-- **`Fixed` across a step.** -/
theorem Fixed.keep [Kraken.Labels] (h : Fixed tb g m0 B m) (hf : FrSame m0 L m.dmem m'.dmem) (hc : (fixedOffs.all fun o ↦ clear L o && Nat.ble (o + 8) 3072) = true)
    (ho : OwnSame own m.dmem m'.dmem) (hb : ∀ x ∈ B.runBlocks g, x ∈ own) : Fixed tb g m0 B m' := by
  have w : ∀ {o v : Nat}, o ∈ fixedOffs → FW m0 m o v → FW m0 m' o v := fun hm hw ↦ hf.word (clears hc hm).1 (clears hc hm).2 hw
  refine ⟨w (by decide) h.ps, w (by decide) h.inTask, w (by decide) h.depth, w (by decide) h.result, fun t ↦ w ?_ (h.runLen t), fun t ↦ w ?_ (h.runPtr t), fun t ↦ ?_⟩
  · revert t; decide
  · revert t; decide
  · obtain ⟨h1, h2, h3⟩ := h.runs t
    exact ⟨h1, h2, Ag.ranges h3 (Buf.ag (b := ⟨B.runs t, (g.leaves t).ones.length⟩) ho (fun x hx ↦ hb x (run_block t x hx)) le_rfl)⟩

/-- **`Ends` across a step.** -/
theorem Ends.keep (h : Ends g m0 B m) (hf : FrSame m0 L m.dmem m'.dmem) (hc : (endsOffs.all fun o ↦ clear L o && Nat.ble (o + 8) 3072) = true) : Ends g m0 B m' := by
  have w : ∀ {o v : Nat}, o ∈ endsOffs → FW m0 m o v → FW m0 m' o v := fun hm hw ↦ hf.word (clears hc hm).1 (clears hc hm).2 hw
  refine ⟨fun t ↦ w ?_ (h.runBytes t), fun t ↦ w ?_ (h.runEnd t), w (by decide) h.sponge, w (by decide) h.proof, w (by decide) h.rounds, w (by decide) h.error1, w (by decide) h.error2⟩ <;>
    (revert t; decide)

/-- **A tree's levels across a step.** -/
theorem TreeAt.keep {o n : Nat} {t : Fin 3} (h : TreeAt g m0 B o n t m) (hf : Ag m.dmem m'.dmem (gf m0 o) 24) (ho : OwnSame own m.dmem m'.dmem) (hb : ∀ x ∈ B.treeBlocks g t, x ∈ own) :
    TreeAt g m0 B o n t m' := by
  refine ⟨h.outer.keep hf, fun i hi ↦ ?_⟩
  obtain ⟨xs, h1, h2, h3⟩ := h.levels i hi
  have hout := Buf.ag (z := 24) ho (fun x hx ↦ hb x (List.mem_append_left _ hx)) h.outer.le
  exact ⟨xs, h1.keep (hout.part (by omega)), Ag.es h2 (Buf.ag ho (fun x hx ↦ hb x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), hx⟩))) h1.le), h3⟩

/-- **The transcript across a step** that leaves the `ProverState` and its blocks alone; the blocks are live after it. -/
theorem TranscriptIn.keep {σ σ' : RtState} {ps : BitVec 64} {t : PsArgs} {sp : Sponge} {bytes : List UInt8} {pv : TranscriptTier.VecHdr} (h : TranscriptIn σ d ps t sp bytes pv)
    (hs : ∀ q, InRegions ((ps, TranscriptTier.psSize) :: ({ t.heap with proof := pv } : TranscriptTier.PsHeap).blocks) q → d'.get? q = d.get? q)
    (hl : ∀ b ∈ ({ t.heap with proof := pv } : TranscriptTier.PsHeap).blocks, b ∈ σ'.live) : TranscriptIn σ' d' ps t sp bytes pv :=
  ⟨h.1, ProverAsm.Transcript.X64Tier.ProverStateAt.keepF_rt h.2 (fun b hb _ ↦ hl b hb) (R := fun q ↦ d'.get? q ≠ d.get? q) (fun _ hq ↦ not_not.mp hq) fun q hq hne ↦ hne (hs q hq)⟩

/-- **A tree's state inside a step across a step.** -/
theorem TreeStateAt.keep {p : BitVec 64} {b : TreeBufs} {st : Layer} {t : Array E} {i : Nat} (h : TreeStateAt d p b st t i) (hp : Ag d d' p 104) (ho : OwnSame own d d')
    (hb : ∀ x ∈ b.blocks, x ∈ own) : TreeStateAt d' p b st t i := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h.bufs
  obtain ⟨n, n1, n2, n3⟩ := h.spare
  have hv : st.values.size ≤ b.vcap := by
    obtain ⟨c, hc, -, -, hle, -⟩ := h.layer.1.1
    rw [ProverAsm.Contract.Layout.usize_unique h.layer.2.1 hc]
    simpa using hle
  have blk : ∀ x ∈ [(b.vp, 24 * b.vcap), (b.gp, 1536 * b.gcap), (b.sp, 1536 * b.scap)], ∀ n ≤ x.2, ∀ q, InRange x.1 n q → d'.get? q = d.get? q := fun x hx n hn q hq ↦ by
    have h1 : InRange x.1 x.2 q := Nat.lt_of_lt_of_le hq hn
    have h2 : 0 < x.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) h1
    exact ho x (hb x (List.mem_append_left _ (List.mem_filter.mpr ⟨hx, decide_eq_true h2⟩))) q h1
  have hones := Buf.ag (b := ⟨b.op, b.ocap⟩) (z := 16) ho (fun x hx ↦ hb x (List.mem_append_right _ hx)) h.onesCap.2
  refine ⟨ProverAsm.Bus.X64.LeaveGroups.LayerAt.frame h.layer h.bufs (by have := h.groups.1; have := h.groups.2.1; omega) fun q hq ↦ ?_, ⟨Ag.usize b1 (hp.head (by omega)), Ag.usize b2 (hp.part (by omega)),
    Ag.usize b3 (hp.part (by omega)), Ag.usize b4 (hp.part (by omega)), Ag.usize b5 (hp.part (by omega)), Ag.usize b6 (hp.part (by omega)), Ag.usize b7 (hp.part (by omega))⟩,
    ⟨Ag.usize h.onesCap.1 (hp.part (by omega)), h.onesCap.2⟩, h.groups, ⟨n, Ag.usize n1 (hp.part (by omega)), n2, n3⟩, h.ok, h.nones, h.stored, h.ends⟩
  rcases hq with hq | hq | hq | hq
  · exact hp.at hq
  · exact blk (b.vp, 24 * b.vcap) (by simp) _ (Nat.mul_le_mul_left _ hv) q hq
  · exact blk (b.gp, 1536 * b.gcap) (by simp) _ (Nat.mul_le_mul_left _ h.groups.1) q hq
  · exact hones.at hq

/-- **The weights across a step.** -/
theorem WeightsAt.keep {p : BitVec 64} {b : EqBufs} {eq : ProverAsm.Model.Gkr.SplitEq} (h : WeightsAt d p b eq) (hp : Ag d d' p 80) (ho : OwnSame own d d') (hb : ∀ x ∈ b.blocks, x ∈ own) :
    WeightsAt d' p b eq := by
  have hlo := Buf.ag (b := b.lo) (z := 24) ho (fun x hx ↦ hb x (List.mem_append_left _ (List.mem_append_left _ hx))) h.lo.1.le
  have hhi := Buf.ag (b := b.hi) (z := 24) ho (fun x hx ↦ hb x (List.mem_append_left _ (List.mem_append_right _ hx))) h.hi.1.le
  have hl8 := Buf.ag (b := b.lo8) (z := 192) ho (fun x hx ↦ hb x (List.mem_append_right _ hx)) h.lo8.1.le
  refine ⟨⟨h.lo.1.keep (hp.head (by omega)), Ag.es h.lo.2 (by rwa [Array.length_toList])⟩, ⟨h.hi.1.keep (hp.part (by omega)), Ag.es h.hi.2 (by rwa [Array.length_toList])⟩,
    ⟨h.lo8.1.keep (hp.part (by omega)), h.lo8.2.1, h.lo8.2.2.1, fun i hi ↦ ?_⟩, Ag.usize h.loBits (hp.part (by omega))⟩
  have hs : Ag d d' (off b.lo8.ptr (192 * i)) 192 := hl8.part (by omega)
  obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := h.lo8.2.2.2 i hi
  have hx1 := ProverAsm.Contract.Bus.Callees.regBytes_length x.regs
  have hy1 := ProverAsm.Contract.Bus.Callees.regBytes_length y.regs
  exact ⟨⟨x, Ag.bytes hx (hs.head (by omega)), hx'⟩, y, Ag.bytes hy (hs.part (by omega)), hy'⟩

/-- **The next round's messages across a step.** -/
theorem MessagesAt.keep {x : GkrFold} (h : MessagesAt m0 x m) (hf : FrSame m0 L m.dmem m'.dmem) (hc : (messageOff.all fun o ↦ clear L o && Nat.ble (o + 8) 3072) = true) : MessagesAt m0 x m' := by
  intro t c l
  have hm : messageOff.getD (12 * t.val + 3 * c.val + l.val) 0 ∈ messageOff := by revert t c l; decide
  exact hf.word (clears hc hm).1 (clears hc hm).2 (h t c l)

end

end

end ProverAsm.Bus.X64.Products.Frame
