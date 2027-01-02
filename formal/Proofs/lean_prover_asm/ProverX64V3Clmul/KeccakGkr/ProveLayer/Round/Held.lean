module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Tab
import ProverAsm.Heavy

/-!
# What a round over the table keeps (x86-64)

- `RdRest`, `RdHeld`: the facts of the cuts that no step of a round changes but by name: the words of the frame, the field's tables, the `Round`, the claim's value, the challenges `bd` that the table does not have yet, the table;
- `RdHeld.to`: they hold after a stretch that keeps the frame's ranges `heldR` and the blocks' bytes (`ObjB`);
- `RdHeld.keep`: those bytes are among the ones that a stretch keeps.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees (toF WRow TailStateW)
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

@[expose] public section

/-- **The facts that a round keeps but the table's.** -/
structure RdRest [Kraken.Labels] (a : LayerArgs) (m0 : MachineData) (P : Ptrs3) (x : LayerState) (bd : List E) (m : MachineData) : Prop where
  words0 : Words0 a m0 P.toPtrs1 m
  words1 : Words1 a m0 m
  words3 : Words3 a m0 P.toPtrs2 x m
  words4 : Words4 m0 P m
  span : FW m0 m 1784 2
  field : FieldOk a m0 P.toPtrs2 x.s m
  roundOk : RoundOk a m0 P x.s m
  kappa : KarAt m.dmem (lf m0 1648) (lf m0 1840) (lf m0 1664) (kappaOf x.s) ∧ FW m0 m 1000 (toF (kappaOf x.s)).c2.toNat
  value : ElemAt m.dmem (lf m0 1888) (x.value a.claim)
  bound : FW m0 m 696 bd.length ∧ ElemsAt m.dmem P.bound bd.length fun i ↦ bd.getD i 0
  lenX : x.rs.length ≤ a.claim.point.length
  lenB : bd.length ≤ 2
  sizes : a.table.2 = 7200 * nRows a ∧ a.pads.2 = 9600

/-- **The facts that a round keeps.** -/
structure RdHeld [Kraken.Labels] (a : LayerArgs) (m0 : MachineData) (P : Ptrs3) (h : Bool) (x : LayerState) (bd : List E) (tw : TailStateW) (padsW : Array WRow) (m : MachineData) : Prop
    extends RdRest a m0 P x bd m where
  table : TableOk a m0 h tw padsW m

/-- The frame's ranges that the facts but the table's speak of. -/
abbrev restR : List (Nat × Nat) := words0R ++ words1R ++ words3R ++ words4R ++ fieldR ++ roundR ++
  [(1784, 1792), (1648, 1680), (1840, 1856), (1000, 1008), (1888, 1912), (696, 704)]

/-- The frame's ranges that the facts speak of. -/
abbrev heldR : List (Nat × Nat) := words0R ++ words1R ++ words3R ++ words4R ++ fieldR ++ roundR ++ tableR ++
  [(1784, 1792), (1648, 1680), (1840, 1856), (1000, 1008), (1888, 1912), (696, 704)]

/-- The bytes of the blocks that the facts speak of. -/
def ObjB (a : LayerArgs) (P : Ptrs3) (h : Bool) (tw : TailStateW) (q : BitVec 64) : Prop :=
  BlB (P.blocks a.claim.point.length) q ∨ InRange (half a h).1 (38400 * tw.layout.len) q ∨ InRange a.pads.1 76800 q

/-- The ranges `R` of the code's offsets are off the ranges `dr` of the kit's. -/
def offR (R dr : List (Nat × Nat)) : Bool := R.all fun ab ↦ decide (ab.2 + 16 ≤ 74480) && dr.all fun cd ↦ decide (ab.2 + 16 ≤ cd.1) || decide (cd.2 ≤ ab.1 + 16)

end

public section

variable {a : LayerArgs} {m0 m m' : MachineData} {P : Ptrs3} {h : Bool} {x : LayerState} {bd : List E} {tw : TailStateW} {padsW : Array WRow}

theorem FrB.mem {R R' : List (Nat × Nat)} (hs : ∀ ab ∈ R, ab ∈ R') {q : BitVec 64} (h : FrB m0 R q) : FrB m0 R' q := by
  obtain ⟨ab, hab, h⟩ := h
  exact ⟨ab, hs _ hab, h⟩

/-- **The facts hold where the bytes they speak of are the same.** -/
theorem RdRest.to [Kraken.Labels] (H : RdRest a m0 P x bd m) (hd : Same (FrB m0 restR) m.dmem m'.dmem) (ho : Same (BlB (P.blocks a.claim.point.length)) m.dmem m'.dmem) : RdRest a m0 P x bd m' := by
  have sf : ∀ {R : List (Nat × Nat)}, (∀ ab ∈ R, ab ∈ restR) → Same (FrB m0 R) m.dmem m'.dmem := fun hR q hq ↦ hd q (hq.mem hR)
  have sb : ∀ {L : List Region}, (∀ b ∈ L, b ∈ P.blocks a.claim.point.length) → Same (BlB L) m.dmem m'.dmem := fun hL q ⟨b, hb, hq⟩ ↦ ho q ⟨b, hL b hb, hq⟩
  have blk : ∀ {p : BitVec 64} {n : Nat}, (p, n) ∈ P.blocks a.claim.point.length → Same (InRange p n) m.dmem m'.dmem := fun hp q hq ↦ ho q ⟨_, hp, hq⟩
  refine ⟨H.words0.congr (sf (by decide)), H.words1.congr (sf (by decide)), H.words3.congr H.lenX (sf (by decide)) (blk (by simp [Ptrs3.blocks, Ptrs2.blocks])),
    H.words4.congr (sf (by decide)), fwSame hd (by decide) H.span, H.field.congr (sf (by decide)) (sb ?_), H.roundOk.congr (sf (by decide)) (sb ?_),
    ⟨H.kappa.1.congr hd (by decide), fwSame hd (by decide) H.kappa.2⟩, H.value.congr hd (by decide), ⟨fwSame hd (by decide) H.bound.1, elemsSame (blk (p := P.bound) (n := 48) ?_) H.bound.2 fun i hi ↦ ?_⟩,
    H.lenX, H.lenB, H.sizes⟩
  · intro b hb
    simp only [fieldBl, List.mem_cons, List.not_mem_nil, or_false] at hb
    simp only [Ptrs3.blocks, Ptrs2.blocks, Ptrs1.blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  · intro b hb
    simp only [roundBl, List.mem_cons, List.not_mem_nil, or_false] at hb
    simp only [Ptrs3.blocks, Ptrs2.blocks, Ptrs1.blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  · simp [Ptrs3.blocks]
  · have := H.lenB
    exact inRange_at (by omega)

theorem RdHeld.to [Kraken.Labels] (H : RdHeld a m0 P h x bd tw padsW m) (hd : Same (FrB m0 heldR) m.dmem m'.dmem) (ho : Same (ObjB a P h tw) m.dmem m'.dmem) : RdHeld a m0 P h x bd tw padsW m' :=
  ⟨H.toRdRest.to (fun q hq ↦ hd q (hq.mem (by decide))) fun q hq ↦ ho q (.inl hq),
    H.table.congr (fun q hq ↦ hd q (hq.mem (by decide))) (fun q hq ↦ ho q (.inr (.inl hq))) fun q hq ↦ ho q (.inr (.inr hq))⟩

/-- The same facts for another state of the loop on the same table. -/
theorem RdHeld.table_of [Kraken.Labels] {tw' : TailStateW} (H : RdHeld a m0 P h x bd tw padsW m) (hl : tw'.layout = tw.layout) (hs : tw'.src = tw.src) : RdHeld a m0 P h x bd tw' padsW m :=
  ⟨H.toRdRest, by
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := H.table
    exact ⟨t1, t2, by rw [hl]; exact t3, by rw [hl]; exact t4, by rw [hl]; exact t5, by rw [hl, hs]; exact t6, t7, t8⟩⟩

/-- The frame's ranges that the facts speak of, but the claim's value and the next point's `Vec`. -/
abbrev bindFr : List (Nat × Nat) := words0R ++ words1R ++ [(8, 16), (312, 320), (344, 352), (1552, 1568), (1576, 1592), (1416, 1432), (992, 1000)] ++ words4R ++ fieldR ++ roundR ++ tableR ++
  [(1784, 1792), (1648, 1680), (1840, 1856), (1000, 1008), (696, 704)]

/-- The blocks that the facts speak of, but the next point's. -/
@[expose] def bindBl (P : Ptrs3) : List Region := [(P.basis, 147456), (P.toField, 147456), (P.polys, 38400), (P.bound, 48), (P.eval, 442368), (P.split, 115200), (P.consts, 38400)]

/-- **After `bind`**: one challenge more on the next point, and the claim's new value. -/
theorem RdHeld.bindTo [Kraken.Labels] (H : RdHeld a m0 P h x bd tw padsW m) {ch : E} {st' : LeanVM.Prover.KeccakGkr.PackState} (hlt : x.rs.length < a.claim.point.length)
    (hd : Same (FrB m0 bindFr) m.dmem m'.dmem)
    (hb : Same (BlB (bindBl P)) m.dmem m'.dmem) (hr : Same (InRange (half a h).1 (38400 * tw.layout.len)) m.dmem m'.dmem) (hp : Same (InRange a.pads.1 76800) m.dmem m'.dmem)
    (h1 : FW m0 m' 1432 a.claim.point.length) (h2 : FW m0 m' 1440 P.point.toNat) (h3 : FW m0 m' 1448 (x.rs ++ [ch]).length)
    (h4 : ElemsAt m'.dmem P.point (x.rs ++ [ch]).length fun i ↦ (x.rs ++ [ch]).getD i 0) (h5 : ElemAt m'.dmem (lf m0 1888) ((⟨x.s, x.rs ++ [ch], st'⟩ : LayerState).value a.claim)) :
    RdHeld a m0 P h ⟨x.s, x.rs ++ [ch], st'⟩ bd tw padsW m' := by
  have sf : ∀ {R : List (Nat × Nat)}, (∀ ab ∈ R, ab ∈ bindFr) → Same (FrB m0 R) m.dmem m'.dmem := fun hR q hq ↦ hd q (hq.mem hR)
  have sb : ∀ {L : List Region}, (∀ b ∈ L, b ∈ bindBl P) → Same (BlB L) m.dmem m'.dmem := fun hL q ⟨b, hb', hq⟩ ↦ hb q ⟨b, hL b hb', hq⟩
  refine ⟨⟨H.words0.congr (sf (by decide)), H.words1.congr (sf (by decide)), ?_, H.words4.congr (sf (by decide)), fwSame hd (by decide) H.span, H.field.congr (sf (by decide)) (sb ?_),
    H.roundOk.congr (sf (by decide)) (sb ?_), ⟨H.kappa.1.congr hd (by decide), fwSame hd (by decide) H.kappa.2⟩, h5,
    ⟨fwSame hd (by decide) H.bound.1, elemsSame (X := InRange P.bound 48) (fun q hq ↦ hb q ⟨(P.bound, 48), by simp [bindBl], hq⟩) H.bound.2 fun i hi ↦ ?_⟩, ?_, H.lenB, H.sizes⟩, H.table.congr (sf (by decide)) hr hp⟩
  · have W := H.words3
    exact ⟨fwSame hd (by decide) W.packW, fwSame hd (by decide) W.sumsCap, fwSame hd (by decide) W.polys, ⟨fwSame hd (by decide) W.basis.1, fwSame hd (by decide) W.basis.2⟩,
      ⟨fwSame hd (by decide) W.toField.1, fwSame hd (by decide) W.toField.2⟩, W.s.congr hd (by decide) (by decide) (by decide), h1, h2, h3, h4⟩
  · intro b hb
    simp only [fieldBl, bindBl, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    tauto
  · intro b hb
    simp only [roundBl, bindBl, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    tauto
  · have := H.lenB
    exact inRange_at (by omega)
  · show (x.rs ++ [ch]).length ≤ _
    rw [List.length_append, List.length_singleton]
    exact hlt

/-- The rows of the table are in its half, and the half is in the scratch's first block. -/
theorem RdHeld.rows_in [Kraken.Labels] (H : RdHeld a m0 P h x bd tw padsW m) :
    38400 * tw.layout.len ≤ 8 * (half a h).2 ∧ ∀ b : Bool, (half a b).1 = a.table.1 + BitVec.ofNat 64 (if b then 38400 * nRows a else 0) ∧
      (if b then 38400 * nRows a else 0) + 8 * (half a b).2 ≤ 8 * a.table.2 := by
  refine ⟨?_, fun b ↦ ?_⟩
  · have h1 := H.table.room
    have h2 : tw.layout.len ≤ tw.layout.m * tw.layout.segments := by
      rw [show tw.layout.len = tw.layout.segments * tw.layout.live from rfl, Nat.mul_comm]
      exact Nat.mul_le_mul_right _ H.table.live
    omega
  · rw [H.sizes.1]
    cases b
    · refine ⟨(BitVec.add_zero _).symm, ?_⟩
      simp only [half, Bool.false_eq_true, ite_false]
      omega
    · refine ⟨rfl, ?_⟩
      simp only [half, ite_true]
      omega

/-- A byte of the scratch's two blocks is one that a stretch keeps. -/
theorem LRun.scratch_keep [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} (he : LEntry c)
    (R : LRun c lines bl sp pf pv σ m) {q : BitVec 64} (hq : ProverAsm.Statement.TranscriptTier.InRegions (ProverX64V3Clmul.KeccakGkr.Prove.scratchBlocks c.tb c.pdb) q) : Keep c σ m.dmem q := by
  have hb := R.fix_off he (.inr (.inr (out_rs (.inr hq))))
  refine ⟨Option.isSome_iff_ne_none.mpr fun e ↦ hb (.inr (by rw [e]; rfl)), fun h ↦ hb (.inl h), fun hs ↦ (he.rsOff q (out_rs (.inr hq))).1 (he.stk_ret hs)⟩

/-- A byte of a block that the run holds is one that a stretch keeps. -/
theorem LRun.blk_keep [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} (he : LEntry c)
    (R : LRun c lines bl sp pf pv σ m) {b : Region} (hb : b ∈ bl) {q : BitVec 64} (hq : InRange b.1 b.2 q) : Keep c σ m.dmem q := by
  have hn := R.live_off (R.blocks b hb).1 hq
  refine ⟨Option.isSome_iff_ne_none.mpr fun e ↦ hn (.inr (by rw [e]; rfl)), fun h ↦ hn (.inl h), fun hs ↦ (R.block_off he hb hq).1 (he.stk_ret hs)⟩

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ σ' : RtState}

/-- **The blocks' bytes are among those that a stretch keeps.** -/
theorem RdHeld.keep (he : LEntry (a.call rt S m0)) (R : LRun (a.call rt S m0) lines bl sp pf pv σ m) (hsub : ∀ b ∈ P.blocks a.claim.point.length, b ∈ bl) (H : RdHeld a m0 P h x bd tw padsW m)
    {q : BitVec 64} (hq : ObjB a P h tw q) : Keep (a.call rt S m0) σ m.dmem q := by
  rcases hq with ⟨b, hb, hq⟩ | hq | hq
  · exact R.blk_keep he (hsub b hb) hq
  · refine R.scratch_keep he ⟨_, List.mem_cons_self .., ?_⟩
    obtain ⟨h1, h2⟩ := H.rows_in
    obtain ⟨h3, h4⟩ := h2 h
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.KeccakGkr.Prove.eq_add_of_inRange hq
    rw [h3, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_at (show _ < 8 * a.table.2 by omega)
  · refine R.scratch_keep he ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
    show InRange a.pads.1 (8 * a.pads.2) q
    rw [H.sizes.2]
    exact hq

/-- **After a stretch** that keeps the bytes of `Keep` but `G` and `D`, which are off the blocks, and writes the frame's ranges `dr`, off the facts'. -/
theorem RdHeld.lst (he : LEntry (a.call rt S m0)) (R : LRun (a.call rt S m0) lines bl sp pf pv σ m) (hsub : ∀ b ∈ P.blocks a.claim.point.length, b ∈ bl) (H : RdHeld a m0 P h x bd tw padsW m)
    {r : Nat} {X : BitVec 64 → Prop} {dr : List (Nat × Nat)} (L : LSt (a.call rt S m0).dc r X dr m σ' m') (hR : offR heldR dr = true)
    (hX : ∀ q, Keep (a.call rt S m0) σ m.dmem q → ObjB a P h tw q → X q) : RdHeld a m0 P h x bd tw padsW m' :=
  H.to (L.sameFr rfl hR) fun q hq ↦ (L.keep q (hX q (H.keep he R hsub hq) hq)).1

end

#guard_axioms RdHeld.to
#guard_axioms RdHeld.bindTo
#guard_axioms RdHeld.lst

end ProverX64V3Clmul.KeccakGkr.ProveLayer
