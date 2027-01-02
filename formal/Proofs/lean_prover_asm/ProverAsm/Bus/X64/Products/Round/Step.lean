module

public import ProverAsm.Bus.X64.Products.Keep
public import ProverAsm.Bus.X64.Products.Kit.Kept
import ProverAsm.Bus.X64.Products.Kit.Heap
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# A round's state across a step

`InRound.move`, `InRound.step`: a step inside a round that leaves the words of `InRound`, the blocks that it names and the `ProverState` alone keeps `InRound`; the other blocks that the frame owns can change. `psRest_live`: the
blocks of the openings, which the call never takes, are live at each cut.
-/

namespace ProverAsm.Bus.X64.Products.Frame

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

@[expose] public section

/-- The blocks of the `ProverState` besides the proof's: the openings. -/
def psRest (g : ProductsArgs) : List (BitVec 64 × Nat) := g.ps.heap.openings.block TranscriptTier.vecSize ++ g.ps.heap.slots.flatMap (·.block 1)

/-- The places of the frame that `InRound` names, with their lengths. -/
def roundOffs : List (Nat × Nat) :=
  [(2584, 8), (2288, 8), (2880, 8), (2864, 8), (2816, 24), (2256, 24), (2944, 72), (488, 24), (2184, 24), (1808, 104), (1912, 104), (2016, 104), (2624, 24), (2648, 24), (2672, 24)]

/-- No range of `L` meets a place of the frame that `InRound` names. -/
def roundClear (L : List (Nat × Nat)) : Bool :=
  (fixedOffs.all fun o ↦ clear L o && Nat.ble (o + 8) 3072) && (endsOffs.all fun o ↦ clear L o && Nat.ble (o + 8) 3072) && roundOffs.all fun p ↦ clear L p.1 p.2 && Nat.ble (p.1 + p.2) 3072

/-- `roundClear` without the places of the three trees. -/
def roundClearT (L : List (Nat × Nat)) : Bool :=
  (fixedOffs.all fun o ↦ clear L o && Nat.ble (o + 8) 3072) && (endsOffs.all fun o ↦ clear L o && Nat.ble (o + 8) 3072) &&
    (roundOffs.filter fun p ↦ p.2 != 104).all fun p ↦ clear L p.1 p.2 && Nat.ble (p.1 + p.2) 3072

/-- The blocks that `InRound` names besides those of the weights and of the trees. -/
def roundBlocksT (g : ProductsArgs) (B : Bufs) (P R : Buf) : List (BitVec 64 × Nat) := B.blocks g ++ (P.block 24 ++ R.block 24)

/-- The blocks that `InRound` names besides those of the weights. -/
def roundBlocks (g : ProductsArgs) (B : Bufs) (P R : Buf) (L : Fin 3 → TreeBufs) : List (BitVec 64 × Nat) :=
  B.blocks g ++ (P.block 24 ++ R.block 24 ++ (List.finRange 3).flatMap fun t ↦ (L t).blocks)

/-- `roundBlocksT` and `roundBlocks` without the proof's block. -/
def roundHeldT (g : ProductsArgs) (B : Bufs) (P R : Buf) : List (BitVec 64 × Nat) := B.runBlocks g ++ (List.finRange 3).flatMap (B.treeBlocks g) ++ (P.block 24 ++ R.block 24)

@[inherit_doc roundHeldT] def roundHeld (g : ProductsArgs) (B : Bufs) (P R : Buf) (L : Fin 3 → TreeBufs) : List (BitVec 64 × Nat) :=
  B.runBlocks g ++ (List.finRange 3).flatMap (B.treeBlocks g) ++ (P.block 24 ++ R.block 24 ++ (List.finRange 3).flatMap fun t ↦ (L t).blocks)

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 m m' : MachineData} {rw' : List (BitVec 64 × Nat)}
  {lines lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)}

/-- **The openings' blocks are live at each cut**: they are none of the blocks that the call takes, and no scratch line. -/
theorem psRest_live (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hr : ∀ b ∈ psRest g, b ∈ rw') (hl : ∀ b ∈ psRest g, b ∈ σ.live) {f : Nat}
    (h : KeptAt rt S σ T pool wp tb cell sc f (g.taken ++ g.ps.proofBlock) (g.regions m0) m0 σ' lines own m) : ∀ b ∈ psRest g, b ∈ σ'.live := by
  intro b hb
  have hpos : 0 < b.2 := (H.rt.2.2.1.2.2 b (hl b hb)).2.2.2.2.1
  have h0 : InRange b.1 b.2 b.1 := by
    show (b.1 - b.1).toNat < b.2
    rw [BitVec.sub_self]
    exact hpos
  refine h.run.2.1 b (hl b hb) (fun hx ↦ ?_) fun hx ↦ ?_
  · obtain ⟨i, hi, e⟩ := List.mem_map.mp hx
    exact H.scr b.1 (line_region (List.mem_range.mp hi) (by rw [e]; exact h0)) ⟨b, List.mem_append_left _ (hr b hb), h0⟩
  · have := H.apart b (hr b hb) b hx
    unfold Apart at this
    omega

/-- **The transcript across a step** that leaves the `ProverState` and the proof's block alone. -/
theorem transcript_step (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hr : ∀ b ∈ (reg m0 .rdx, TranscriptTier.psSize) :: psRest g, b ∈ rw') (hl : ∀ b ∈ psRest g, b ∈ σ.live)
    {pv : TranscriptTier.VecHdr} {sp : Sponge} {bytes : List UInt8} {f : Nat} (h : TranscriptIn σ' m.dmem (reg m0 .rdx) g.ps sp bytes pv) (hk : KeptAt rt S σ T pool wp tb cell sc f (g.taken ++ g.ps.proofBlock) (g.regions m0) m0 σ'' lines' own m')
    (hb : ∀ b ∈ pv.block 1, b ∈ own) (ho : OwnSame (pv.block 1) m.dmem m'.dmem) (hw : ∀ q, InRegions rw' q → m'.dmem.get? q = m.dmem.get? q) : TranscriptIn σ'' m'.dmem (reg m0 .rdx) g.ps sp bytes pv := by
  have hlive := psRest_live H (fun b hb ↦ hr b (List.mem_cons_of_mem _ hb)) hl hk
  have hsplit : ∀ b ∈ ({ g.ps.heap with proof := pv } : TranscriptTier.PsHeap).blocks, b ∈ pv.block 1 ∨ b ∈ psRest g := fun b hb ↦ by
    unfold TranscriptTier.PsHeap.blocks at hb
    rw [List.append_assoc] at hb
    exact List.mem_append.mp hb
  refine TranscriptIn.keep h (fun q hq ↦ ?_) fun b hb' ↦ ?_
  · obtain ⟨b, hb', hq⟩ := hq
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact hw q ⟨_, hr _ List.mem_cons_self, hq⟩
    · rcases hsplit b hb' with hb' | hb'
      · exact ho b hb' q hq
      · exact hw q ⟨b, hr b (List.mem_cons_of_mem _ hb'), hq⟩
  · rcases hsplit b hb' with hb' | hb'
    · exact hk.own.live b (hb b hb')
    · exact hlive b hb'

section
variable {j r n n' : Nat} {x y : RoundState} {c : E} {sp : Sponge} {bytes : List UInt8} {more more' : List (BitVec 64 × Nat)} {B : Bufs} {P R : Buf} {L L' : Fin 3 → TreeBufs} {st st' : Fin 3 → Layer} {ch : List (Nat × Nat)}

/-- **A round's state across a step that changes trees**, with the transcript after it. The other words and blocks are the same, and the trees are given as they are after it, `n'` of them folded. -/
theorem InRound.moveTrees (h : InRound rt S σ T pool wp tb cell sc g m0 j r n x y c sp bytes more σ' lines B P R L st m)
    (hk : ProductsKept rt S σ T pool wp tb cell sc g m0 σ'' lines' (B.blocks g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L' t).blocks) ++ more')) m')
    (hb : reg m' .rbp = reg m .rbp) (hf : FrSame m0 ch m.dmem m'.dmem) (hc : roundClearT ch = true) (ho : OwnSame (roundHeldT g B P R) m.dmem m'.dmem)
    (hT : TranscriptIn σ'' m'.dmem (reg m0 .rdx) g.ps sp bytes B.proof)
    (ht : ∀ t : Fin 3, TreeStateAt m'.dmem (gf m0 (1808 + 104 * t.val)) (L' t) (st' t) (ProverAsm.Model.Gkr.tbl (if t.val < n' then y.fold else x.fold) t)
      (g.D - leftAt g.D j - r - if t.val < n' then 1 else 0)) : InRound rt S σ T pool wp tb cell sc g m0 j r n' x y c sp bytes more' σ'' lines' B P R L' st' m' := by
  simp only [roundClearT, Bool.and_eq_true] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  have ag : ∀ {o k : Nat}, (o, k) ∈ roundOffs.filter (fun p ↦ p.2 != 104) → Ag m.dmem m'.dmem (gf m0 o) k := fun hm ↦ by
    have := List.all_eq_true.mp c3 _ hm
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    exact hf.ag this.1 this.2
  have hW := h.walking
  refine { h with
    walking := ⟨hk, hb.trans hW.rbp, hW.fixed.keep hf c1 ho fun _ hx ↦ List.mem_append_left _ (List.mem_append_left _ hx), hW.ends.keep hf c2, fun u ↦ (hW.trees u).keep (ag ?_) ho fun _ hx ↦
      List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, List.mem_finRange u, hx⟩)), hT⟩
    left := Ag.word h.left (ag (by decide))
    rounds := ⟨Ag.word h.rounds.1 (ag (by decide)), Ag.word h.rounds.2 (ag (by decide))⟩
    round := Ag.word h.round (ag (by decide))
    combiner := Ag.es h.combiner (ag (o := 2816) (k := 24) (by decide))
    challenge := Ag.es h.challenge (ag (o := 2256) (k := 24) (by decide))
    values := ⟨h.values.1, Ag.es h.values.2 (by rw [h.values.1]; exact ag (by decide))⟩
    point := ⟨h.point.1, h.point.2.1.keep (ag (by decide)), Ag.es h.point.2.2 (Buf.ag ho (fun _ hx ↦ List.mem_append_right _ (List.mem_append_left _ hx)) h.point.2.1.le)⟩
    rs := ⟨h.rs.1, h.rs.2.1.keep (ag (by decide)), Ag.es h.rs.2.2.1 (Buf.ag ho (fun _ hx ↦ List.mem_append_right _ (List.mem_append_right _ hx))
      (by rw [List.length_append, List.length_singleton, h.rs.1]; exact h.rs.2.1.le)), h.rs.2.2.2⟩
    trees := ht }
  revert u; decide

/-- **A round's state across a step** that leaves its words and its blocks alone, with the transcript after it. -/
theorem InRound.move (h : InRound rt S σ T pool wp tb cell sc g m0 j r n x y c sp bytes more σ' lines B P R L st m)
    (hk : ProductsKept rt S σ T pool wp tb cell sc g m0 σ'' lines' (B.blocks g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L t).blocks) ++ more')) m')
    (hb : reg m' .rbp = reg m .rbp) (hf : FrSame m0 ch m.dmem m'.dmem) (hc : roundClear ch = true) (ho : OwnSame (roundHeld g B P R L) m.dmem m'.dmem) (hT : TranscriptIn σ'' m'.dmem (reg m0 .rdx) g.ps sp bytes B.proof) :
    InRound rt S σ T pool wp tb cell sc g m0 j r n x y c sp bytes more' σ'' lines' B P R L st m' := by
  simp only [roundClear, Bool.and_eq_true] at hc
  refine h.moveTrees hk hb hf ?_ (ho.sub fun b hb ↦ ?_) hT fun t ↦ (h.trees t).keep ?_ ho fun _ hx ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_finRange t, hx⟩))
  · simp only [roundClearT, Bool.and_eq_true]
    exact ⟨hc.1, List.all_eq_true.mpr fun p hp ↦ List.all_eq_true.mp hc.2 p (List.mem_filter.mp hp).1⟩
  · exact (List.mem_append.mp hb).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)
  · have hm : (1808 + 104 * t.val, 104) ∈ roundOffs := by revert t; decide
    have := List.all_eq_true.mp hc.2 _ hm
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    exact hf.ag this.1 this.2

variable (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hr : ∀ b ∈ (reg m0 .rdx, TranscriptTier.psSize) :: psRest g, b ∈ rw') (hl : ∀ b ∈ psRest g, b ∈ σ.live)
include H hr hl

omit [Kraken.Labels] H hr hl in
theorem held_subT {b : BitVec 64 × Nat} (hb : b ∈ roundHeldT g B P R) : b ∈ roundBlocksT g B P R := (List.mem_append.mp hb).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)

omit [Kraken.Labels] H hr hl in
theorem held_sub {b : BitVec 64 × Nat} (hb : b ∈ roundHeld g B P R L) : b ∈ roundBlocks g B P R L := (List.mem_append.mp hb).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)

/-- **A round's state across a step that changes trees** and leaves the `ProverState` alone. -/
theorem InRound.stepTrees (h : InRound rt S σ T pool wp tb cell sc g m0 j r n x y c sp bytes more σ' lines B P R L st m)
    (hk : ProductsKept rt S σ T pool wp tb cell sc g m0 σ'' lines' (B.blocks g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L' t).blocks) ++ more')) m')
    (hb : reg m' .rbp = reg m .rbp) (hf : FrSame m0 ch m.dmem m'.dmem) (hc : roundClearT ch = true) (ho : OwnSame (roundBlocksT g B P R) m.dmem m'.dmem)
    (hw : ∀ q, InRegions rw' q → m'.dmem.get? q = m.dmem.get? q)
    (ht : ∀ t : Fin 3, TreeStateAt m'.dmem (gf m0 (1808 + 104 * t.val)) (L' t) (st' t) (ProverAsm.Model.Gkr.tbl (if t.val < n' then y.fold else x.fold) t)
      (g.D - leftAt g.D j - r - if t.val < n' then 1 else 0)) : InRound rt S σ T pool wp tb cell sc g m0 j r n' x y c sp bytes more' σ'' lines' B P R L' st' m' :=
  have hpv : ∀ b ∈ B.proof.block 1, b ∈ B.blocks g := fun _ hx ↦ List.mem_append_right _ hx
  h.moveTrees hk hb hf hc (ho.sub fun _ ↦ held_subT) (transcript_step H hr hl h.walking.transcript ((kept_body H).mp hk) (fun b hb ↦ List.mem_append_left _ (hpv b hb)) (ho.sub fun b hb ↦ List.mem_append_left _ (hpv b hb)) hw) ht

/-- **A round's state across a step** that leaves its words, its blocks and the `ProverState` alone. -/
theorem InRound.step (h : InRound rt S σ T pool wp tb cell sc g m0 j r n x y c sp bytes more σ' lines B P R L st m)
    (hk : ProductsKept rt S σ T pool wp tb cell sc g m0 σ'' lines' (B.blocks g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L t).blocks) ++ more')) m')
    (hb : reg m' .rbp = reg m .rbp) (hf : FrSame m0 ch m.dmem m'.dmem) (hc : roundClear ch = true) (ho : OwnSame (roundBlocks g B P R L) m.dmem m'.dmem)
    (hw : ∀ q, InRegions rw' q → m'.dmem.get? q = m.dmem.get? q) : InRound rt S σ T pool wp tb cell sc g m0 j r n x y c sp bytes more' σ'' lines' B P R L st m' :=
  have hpv : ∀ b ∈ B.proof.block 1, b ∈ B.blocks g := fun _ hx ↦ List.mem_append_right _ hx
  h.move hk hb hf hc (ho.sub fun _ ↦ held_sub) (transcript_step H hr hl h.walking.transcript ((kept_body H).mp hk) (fun b hb ↦ List.mem_append_left _ (hpv b hb)) (ho.sub fun b hb ↦ List.mem_append_left _ (hpv b hb)) hw)

end

end

end ProverAsm.Bus.X64.Products.Frame
