module

public import ProverAsm.Whir.Rec.OpenFirst.Cx
public import ProverAsm.Contract.Commit.Merkle
import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Whir.Rec.OpenFirst.Fill
import ProverAsm.Whir.Rec.OpenFirst.FillModel
import ProverAsm.Commit.X64.Rows.L0Groups
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The openings of level 0: what the cuts after the opened rows share

- `treeOf`, `groupsOf`, `localOf`: the cut tree of the committed stack, the groups of the queries, and the local tree of their rows.
- `Stay`: the words and the lists that stay to the end of the opening. `GroupVec`: the groups' list and the cut. `Live`: the words that the code still reads at the local tree.
- `GroupsAt`, `TreeAt`: the cuts at directives 3557 and 3725.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes UsizesAt VecUsizesAt)
open ProverAsm.Statement.Bus (VecEAt EsAt)
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Merkle (CutTree Builder openLocal flatStart)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The cut tree of the committed stack. -/
def treeOf (a : RecArgs) : CutTree := ⟨2 ^ dom a, cutOf (dom a), fun j q ↦ treeNode (dom a) (committedWord a.μ a.ρ a.stack) j q⟩

/-- The groups of leaves that the queries fall in, ascending. -/
def groupsOf (a : RecArgs) (qs : List Nat) : List Nat := (treeOf a).groups qs

/-- The rows of the opened groups' leaves, as bytes. -/
def rowsB (a : RecArgs) (qs : List Nat) : List (List UInt8) := ProverAsm.Contract.Commit.Merkle.rowsOf (8 * rowWordsOf a.nLanes) (groupWords a qs)

/-- The local tree of the opened groups. -/
def localOf (a : RecArgs) (qs : List Nat) : Builder := openLocal keccakF1600 (cutOf (dom a)) (rowWordsOf a.nLanes) 64 (rowsB a qs)

/-- **The nodes of the local tree below the cut**, level by level, in the buffer `lp`. -/
def LocalAt (a : RecArgs) (qs : List Nat) (lp : BitVec 64) (d : DataMem) : Prop :=
  ∀ l < cutOf (dom a), ∀ i < (leaves a qs).length / 2 ^ l, ∃ v, (localOf a qs).nodes l i = some v ∧ BytesAt d (lp + BitVec.ofNat 64 (32 * (flatStart (leaves a qs).length l + i))) (LeanVM.Protocol.KeccakHash.digestBytes v)

/-- **What stays to the end of the opening**: the spans, a word of the out-of-domain value, the number of the tree's nodes and leaves, the positions, the rows, the scalars and the queries' number. R14 is the number of the scalars. -/
structure Stay (a : RecArgs) (m0 : MachineData) (qs : List Nat) (v2 : Nat) (gp rp vp : BitVec 64) (gc rc : Nat) (m : MachineData) : Prop where
  span : FrWord m0 400 2 m ∧ FrWord m0 432 0 m
  value2 : FrWord m0 2560 v2 m
  nodes : FrWord m0 1640 (cutNodes (dom a) (cutOf (dom a)) (committedWord a.μ a.ρ a.stack)).length m
  leafs : FrWord m0 1656 (2 ^ dom a) m
  positions : VecUsizesAt m.dmem (fr m0 336) gp (leaves a qs) ∧ UsizeAt m.dmem (fr m0 336) gc
  rows : VecKAt m.dmem (fr m0 256) rp (groupWords a qs) ∧ UsizeAt m.dmem (fr m0 256) rc
  scalars : VecEAt m.dmem (fr m0 136) vp (zeroRows a qs) ∧ UsizeAt m.dmem (fr m0 136) (64 * qs.length)
  count : FrWord m0 80 qs.length m
  r14 : (reg m .r14).toNat = 64 * qs.length

/-- The ranges of the frame that `Stay` names. -/
def stayR : List (Nat × Nat) := [(400, 8), (432, 8), (2560, 8), (1640, 8), (1656, 8), (336, 24), (256, 24), (136, 24), (80, 8)]

/-- **The groups' list**, its buffer `wp` of `wc` numbers, and the tree's cut. -/
structure GroupVec (a : RecArgs) (m0 : MachineData) (qs : List Nat) (wp : BitVec 64) (wc : Nat) (m : MachineData) : Prop where
  cap : FrWord m0 792 wc m
  ptr : FrWord m0 200 wp.toNat m
  len : FrWord m0 248 (groupsOf a qs).length m
  cut : FrWord m0 48 (cutOf (dom a)) m
  at' : UsizesAt m.dmem wp (groupsOf a qs)
  size : (groupsOf a qs).length ≤ wc

def groupR : List (Nat × Nat) := [(792, 8), (200, 8), (248, 8), (48, 8)]

/-- **The words that the code still reads at the local tree**: the queries' and the rows' address, the rows' number of words, the words of a row, and the number of the opened leaves. -/
structure Live (a : RecArgs) (m0 : MachineData) (qp : BitVec 64) (qs : List Nat) (rp : BitVec 64) (m : MachineData) : Prop where
  queries : FrWord m0 40 qp.toNat m
  rowsPtr : FrWord m0 224 rp.toNat m
  rowsLen : FrWord m0 560 (rowWordsOf a.nLanes * (leaves a qs).length) m
  row : FrWord m0 16 (rowWordsOf a.nLanes) m
  n : FrWord m0 440 (leaves a qs).length m

def liveR : List (Nat × Nat) := [(40, 8), (224, 8), (560, 8), (16, 8), (440, 8)]

/-- The blocks of the opening: the groups', the scalars', the rows' and the positions' buffers. -/
def openBs (qs : List Nat) (wp vp rp gp : BitVec 64) (wc rc gc : Nat) : List (BitVec 64 × Nat) := [(wp, 8 * wc), (vp, 24 * (64 * qs.length)), (rp, 8 * rc), (gp, 8 * gc)]

/-- **Directive 3557: the tree is cut, and its groups are read.** RDX is the number of the opened leaves, R13 the cut, RBP the number of the queries. -/
structure GroupsAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp' tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 mQ : MachineData) (own : List (BitVec 64 × Nat))
    (qp : BitVec 64) (qs : List Nat) (v2 : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (gp rp vp wp : BitVec 64) (gc rc wc : Nat) (m : MachineData) : Prop where
  since : Since rt S σ T pool wp' tb cell sc a m0 mQ own (openBs qs wp vp rp gp wc rc gc) recFrame σ' lines m
  stay : Stay a m0 qs v2 gp rp vp gc rc m
  groups : GroupVec a m0 qs wp wc m
  live : Live a m0 qp qs rp m
  cut : cutOf (dom a) = 4
  rdx : (reg m .rdx).toNat = (leaves a qs).length
  r13 : (reg m .r13).toNat = 4

/-- The local tree's block, if there is one. -/
def localBs (a : RecArgs) (qs : List Nat) (lp : BitVec 64) : List (BitVec 64 × Nat) := if cutOf (dom a) = 0 then [] else [(lp, 32 * flatStart (leaves a qs).length (cutOf (dom a)))]

/-- **Directive 3725, block `_575`: the local tree is built**, its `flatStart` nodes below the cut in the buffer `lp`; a tree that is not cut has none. Frame words 168 and 120 are the nodes' address and number. RBP is
the number of the queries, R15 the `ProverState`. -/
structure TreeAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp' tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 mQ : MachineData) (own : List (BitVec 64 × Nat))
    (qp : BitVec 64) (qs : List Nat) (v2 : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (gp rp vp wp lp : BitVec 64) (gc rc wc : Nat) (m : MachineData) : Prop where
  since : Since rt S σ T pool wp' tb cell sc a m0 mQ own (localBs a qs lp ++ openBs qs wp vp rp gp wc rc gc) recFrame σ' lines m
  stay : Stay a m0 qs v2 gp rp vp gc rc m
  groups : GroupVec a m0 qs wp wc m
  live : Live a m0 qp qs rp m
  nodesPtr : FrWord m0 168 lp.toNat m
  nodesLen : FrWord m0 120 (flatStart (leaves a qs).length (cutOf (dom a))) m
  nodes : LocalAt a qs lp m.dmem
  rbp : (reg m .rbp).toNat = qs.length
  r15 : reg m .r15 = a.ps

/-- The ranges `L` meet none of `R`. -/
def missAll (L R : List (Nat × Nat)) : Bool := R.all fun r ↦ clear L r.1 r.2

end

public section

section
variable {a : RecArgs} {qs : List Nat} {m0 m m' : MachineData} {L : List (Nat × Nat)} {R : List (BitVec 64 × Nat)}

theorem vec_cap {d : DataMem} {x p : BitVec 64} {len cap : Nat} (h : VecAt d x p len) (hc : UsizeAt d x cap) : len ≤ cap ∧ p ≠ 0 ∧ p.toNat % 8 = 0 := by
  obtain ⟨c, h0, -, -, h1, -, h2, h3⟩ := h
  have : c = cap := (usize_word h0).symm.trans (usize_word hc)
  subst this
  exact ⟨h1, h2, h3⟩

theorem miss_clear {r : Nat × Nat} {Q : List (Nat × Nat)} (h : missAll L Q = true) (hr : r ∈ Q) : clear L r.1 r.2 = true := List.all_eq_true.mp h r hr

theorem ks_eqs {p : BitVec 64} {c : Nat} (hs : OwnSame R m.dmem m'.dmem) (hb : (p, c) ∈ R) {n : Nat} (hn : n ≤ c) : Eqs m.dmem m'.dmem p n := Eqs.ofOwn hs (.inr ⟨_, hb, rfl, hn⟩)

/-- **`Stay` in a later memory.** -/
theorem Stay.keep {v2 gc rc : Nat} {gp rp vp : BitVec 64} (h : Stay a m0 qs v2 gp rp vp gc rc m) (hf : FrSame m0 recFrame (recFrame + 8 + 8) L m.dmem m'.dmem) (hL : missAll L stayR = true) (hs : OwnSame R m.dmem m'.dmem)
    (b1 : (gp, 8 * gc) ∈ R) (b2 : (rp, 8 * rc) ∈ R) (b3 : (vp, 24 * (64 * qs.length)) ∈ R) (h14 : reg m' .r14 = reg m .r14) : Stay a m0 qs v2 gp rp vp gc rc m' := by
  have w : ∀ {o v : Nat}, (o, 8) ∈ stayR → o + 8 ≤ 7832 → FrWord m0 o v m → FrWord m0 o v m' := fun hm ho hw ↦ hf.frWord hw (miss_clear hL hm) ho
  have e : ∀ {o : Nat}, (o, 24) ∈ stayR → o + 24 ≤ 7832 → Eqs m.dmem m'.dmem (fr m0 o) 24 := fun hm ho ↦ hf.fr (miss_clear hL hm) ho
  have v1 := vec_cap h.positions.1.1 h.positions.2
  have v2' := vec_cap h.rows.1.1 h.rows.2
  have v3 := vec_cap h.scalars.1.1 h.scalars.2
  exact {
    span := ⟨w (by decide) (by decide) h.span.1, w (by decide) (by decide) h.span.2⟩
    value2 := w (by decide) (by decide) h.value2
    nodes := w (by decide) (by decide) h.nodes
    leafs := w (by decide) (by decide) h.leafs
    positions := ⟨⟨(e (by decide) (by decide)).vec h.positions.1.1, (ks_eqs hs b1 (by omega)).usizes h.positions.1.2⟩, ((e (by decide) (by decide)).mono (by decide)).usize h.positions.2⟩
    rows := ⟨⟨(e (by decide) (by decide)).vec h.rows.1.1, (ks_eqs hs b2 (by omega)).ks h.rows.1.2⟩, ((e (by decide) (by decide)).mono (by decide)).usize h.rows.2⟩
    scalars := ⟨⟨(e (by decide) (by decide)).vec h.scalars.1.1, (ks_eqs hs b3 (by omega)).es h.scalars.1.2⟩, ((e (by decide) (by decide)).mono (by decide)).usize h.scalars.2⟩
    count := w (by decide) (by decide) h.count
    r14 := h14 ▸ h.r14 }

theorem GroupVec.keep {wp : BitVec 64} {wc : Nat} (h : GroupVec a m0 qs wp wc m) (hf : FrSame m0 recFrame (recFrame + 8 + 8) L m.dmem m'.dmem) (hL : missAll L groupR = true) (hs : OwnSame R m.dmem m'.dmem)
    (b : (wp, 8 * wc) ∈ R) : GroupVec a m0 qs wp wc m' := by
  have w : ∀ {o v : Nat}, (o, 8) ∈ groupR → o + 8 ≤ 7832 → FrWord m0 o v m → FrWord m0 o v m' := fun hm ho hw ↦ hf.frWord hw (miss_clear hL hm) ho
  have := h.size
  exact ⟨w (by decide) (by decide) h.cap, w (by decide) (by decide) h.ptr, w (by decide) (by decide) h.len, w (by decide) (by decide) h.cut, (ks_eqs hs b (by omega)).usizes h.at', h.size⟩

theorem Live.keep {qp rp : BitVec 64} (h : Live a m0 qp qs rp m) (hf : FrSame m0 recFrame (recFrame + 8 + 8) L m.dmem m'.dmem) (hL : missAll L liveR = true) : Live a m0 qp qs rp m' := by
  have w : ∀ {o v : Nat}, (o, 8) ∈ liveR → o + 8 ≤ 7832 → FrWord m0 o v m → FrWord m0 o v m' := fun hm ho hw ↦ hf.frWord hw (miss_clear hL hm) ho
  exact ⟨w (by decide) (by decide) h.queries, w (by decide) (by decide) h.rowsPtr, w (by decide) (by decide) h.rowsLen, w (by decide) (by decide) h.row, w (by decide) (by decide) h.n⟩

/-! ## The numbers -/

theorem cut_cases (a : RecArgs) : (cutOf (dom a) = 0 ∧ dom a < 12) ∨ (cutOf (dom a) = 4 ∧ 12 ≤ dom a) := by
  unfold cutOf
  split <;> omega

theorem leaves_length : (leaves a qs).length = (groupsOf a qs).length * 2 ^ cutOf (dom a) := CutTree.length_groupPositions (treeOf a) qs

theorem groups_pos (h : qs ≠ []) : 0 < (groupsOf a qs).length := by
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ h
  exact List.length_pos_of_mem ((CutTree.mem_groups (treeOf a) qs _).mpr ⟨q, hq, rfl⟩)

theorem groups_few : (groupsOf a qs).length ≤ qs.length := by
  have h1 : (groupsOf a qs).Nodup := (CutTree.groups_sorted (treeOf a) qs).imp fun h ↦ Nat.ne_of_lt h
  have h2 : ∀ g ∈ groupsOf a qs, g ∈ qs.map (· >>> cutOf (dom a)) := fun g hg ↦ List.mem_map.mpr ((CutTree.mem_groups (treeOf a) qs g).mp hg)
  simpa using (h1.subperm h2).length_le

/-- The words of a row: a multiple of 8, at least the lanes. -/
theorem row_bounds (h1 : 1 ≤ a.nLanes) (h2 : a.nLanes ≤ 64) : ∃ j, 1 ≤ j ∧ j ≤ 8 ∧ rowWordsOf a.nLanes = 8 * j ∧ a.nLanes ≤ 8 * j := by
  refine ⟨(a.nLanes + 7) / 8, by omega, by omega, ?_, by omega⟩
  unfold rowWordsOf
  refine Nat.min_eq_left ?_ |>.trans (by omega)
  show _ ≤ 64
  omega

end

end

#guard_axioms Stay.keep
#guard_axioms GroupVec.keep

end ProverAsm.Whir.Rec.OpenFirst
