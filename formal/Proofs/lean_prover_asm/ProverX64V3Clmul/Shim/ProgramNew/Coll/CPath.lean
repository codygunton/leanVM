module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.CHead

/-!
# `Program::new`'s collect: the front's path at the loop's state

The loop's state (`CS`) after `k` entries gives the map's live shape after them (`cs_front`); the
path's nodes are live blocks, each once (`cs_pnodup`), `h + 1` of them (`cs_plen`); the first `j`
freed, the others live (`p_live`, `freed_succ`); each node's links (`p_head`) and its `parent`
word (`p_parent`). With an entry left the path splits (`cs_split`); after the entry the live blocks
are those not climbed (`next_live`), and the descent to the next leaf edge starts at the edge after
it (`slot_start`). Ported from `DyingNext`'s `Path.lean` and `Link.lean` to `CS`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Bus.X64 (BTree.restBlocks BTree.Live BTree.Agree BTree.nodeBlocks BTree.NodeD
  BTree.SlotD BTree.frontEdge BTree.path BTree.stepAt BTree.freedTo BTree.Split BTree.Step
  BTree.Step.blk BTree.FrontAt BTree.HeadAt BTree.climbed)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {r : Run} {cj : Nat} {t : PNode} {hh : Nat} {D : DataMem}
  {k : Nat} {F live : List HeapBlock} {g : Nat → BitVec 64} {d : MachineData}

/-- **The map's live shape** after the `k` entries of the loop's state. -/
theorem cs_front (hcs : CS rt r cj t hh D k F live g d) : BTree.FrontAt progGeom D hh none t k :=
  frontAt_all (shapeAt_of_pshape t hh none hcs.2.1) k hcs.2.2.2.2.1

/-- **The path's blocks, each once.** -/
theorem cs_pnodup (hcs : CS rt r cj t hh D k F live g d) :
    ((BTree.path progGeom t k).map BTree.Step.blk).Nodup := by
  have hsub := ProverAsm.Bus.X64.BTree.pathBlocks_subperm (G := progGeom) t k
  rw [ProverAsm.Bus.X64.BTree.pathBlocks_eq] at hsub
  obtain ⟨l, hp, hs⟩ := hsub
  exact hp.nodup_iff.mp (hcs.2.2.2.2.2.2.2.2.2.2.1.sublist hs)

/-- **The path's length**: `h + 1`, at most `2^64`. -/
theorem cs_plen (hcs : CS rt r cj t hh D k F live g d) :
    (BTree.path progGeom t k).length = hh + 1 ∧ hh < 2 ^ 64 :=
  ⟨(ProverAsm.Bus.X64.BTree.path_chain t hh k none (cs_front hcs)).2.1,
    hcs.2.2.2.2.2.2.2.2.2.2.2⟩

omit [Host] in
/-- The path's `i`th node is on the path. -/
theorem step_mem {i : Nat} (hi : i < (BTree.path progGeom t k).length) :
    BTree.stepAt progGeom t k i ∈ BTree.path progGeom t k := by
  rw [ProverAsm.Bus.X64.BTree.stepAt_eq hi]; exact List.getElem_mem hi

/-- **The path's `i`th node is live** when the first `j ≤ i` of its nodes are freed. -/
theorem p_live (hcs : CS rt r cj t hh D k F live g d) {j i : Nat}
    (hF : F = BTree.freedTo progGeom t k j) (hji : j ≤ i)
    (hi : i < (BTree.path progGeom t k).length) :
    BTree.Live (BTree.restBlocks progGeom t k) F (BTree.stepAt progGeom t k i).blk := by
  subst hF
  have hnd := cs_pnodup hcs
  refine ⟨ProverAsm.Bus.X64.BTree.path_sub t k _ (by
    rw [ProverAsm.Bus.X64.BTree.pathBlocks_eq]; exact List.mem_map_of_mem (step_mem hi)),
    fun hm => ?_⟩
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
  obtain ⟨i', hi', hxe'⟩ := List.mem_iff_getElem.mp hx
  simp only [List.length_take] at hi'
  have hi'' : i' < ((BTree.path progGeom t k).map BTree.Step.blk).length := by
    simp only [List.length_map]; omega
  have hi2 : i < ((BTree.path progGeom t k).map BTree.Step.blk).length := by
    simp only [List.length_map]; exact hi
  have h1 : ((BTree.path progGeom t k).map BTree.Step.blk)[i'] =
      ((BTree.path progGeom t k).map BTree.Step.blk)[i] := by
    simp only [List.getElem_map]
    have e1 : (BTree.path progGeom t k)[i'] = x := by rw [← hxe', List.getElem_take]
    rw [e1, hxe, ProverAsm.Bus.X64.BTree.stepAt_eq hi]
  have := (List.Nodup.getElem_inj_iff hnd).mp h1
  omega

omit [Host] in
/-- The path's first `j + 1` nodes: its first `j` and its `j`th. -/
theorem freed_succ {j : Nat} (hj : j < (BTree.path progGeom t k).length) :
    BTree.freedTo progGeom t k (j + 1) =
      BTree.freedTo progGeom t k j ++ [(BTree.stepAt progGeom t k j).blk] := by
  unfold BTree.freedTo
  rw [List.take_add_one, List.map_append, List.getElem?_eq_getElem hj,
    ProverAsm.Bus.X64.BTree.stepAt_eq hj]
  rfl

/-- **The `j`th node's links**: its parent the next node (none at the root), its key count and
edge; each node above the first internal. -/
theorem p_head (hcs : CS rt r cj t hh D k F live g d) {j : Nat}
    (hj : j < (BTree.path progGeom t k).length) :
    BTree.HeadAt progGeom D (if j + 1 < (BTree.path progGeom t k).length then
        some ((BTree.stepAt progGeom t k (j + 1)).addr, (BTree.stepAt progGeom t k (j + 1)).idx)
      else none) (BTree.stepAt progGeom t k j).addr (BTree.stepAt progGeom t k j).len ∧
      (BTree.stepAt progGeom t k j).idx ≤ (BTree.stepAt progGeom t k j).len ∧
      (j + 1 < (BTree.path progGeom t k).length → (BTree.stepAt progGeom t k (j + 1)).size = 464) := by
  obtain ⟨hc, -⟩ := ProverAsm.Bus.X64.BTree.path_chain t hh k none (cs_front hcs)
  obtain ⟨h1, h2, h3⟩ := ProverAsm.Bus.X64.BTree.chain_get hc j hj
  rw [ProverAsm.Bus.X64.BTree.stepAt_eq hj]
  refine ⟨?_, h2, fun h' => by rw [ProverAsm.Bus.X64.BTree.stepAt_eq h']; exact h3 h'⟩
  by_cases h' : j + 1 < (BTree.path progGeom t k).length
  · simpa [h', ProverAsm.Bus.X64.BTree.stepAt_eq h'] using h1
  · simpa [h'] using h1

omit [Host] in
/-- A path's node is at least a leaf's bytes, at most an internal node's. -/
theorem p_size {i : Nat} (hi : i < (BTree.path progGeom t k).length) :
    368 ≤ (BTree.stepAt progGeom t k i).size :=
  ProverAsm.Bus.X64.BTree.path_size t k _ (step_mem hi)

/-- A live block is not at `0`. -/
theorem live_ne0 (hcs : CS rt r cj t hh D k F live g d) {b : HeapBlock}
    (hb : BTree.Live (BTree.restBlocks progGeom t k) F b) : b.1 ≠ 0 := by
  obtain ⟨-, -, -, -, h0, -⟩ := nb_facts (cs_rt hcs) (cs_nb hcs hb)
  exact h0

/-- **A load of a `usize` inside a live block**, from a region whose base is in it. -/
theorem cs_load_in (hcs : CS rt r cj t hh D k F live g d) {b : HeapBlock}
    (hb : BTree.Live (BTree.restBlocks progGeom t k) F b) {A : Cut2} {kk q n o v : Nat}
    {a : BitVec 64} (hq : (A.regions g)[q]? = some (a, n)) (ha : a = b.1 + BitVec.ofNat 64 o)
    (ho : o + 8 ≤ b.2) (hu : UsizeAt D a v) : (A.envAt kk g d).load q 0 8 = BitVec.ofNat 64 v := by
  refine ProverAsm.Bus.X64.LayoutOf.DyingNext.load_usize ?_
  rw [Env.base_eq (env := A.envAt kk g d) hq, BitVec.add_zero]
  refine ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi => ?_
  rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hcs.2.2.2.2.2.2.1 b ((hcs.2.2.2.2.2.1 b).mpr hb) _ (by omega)

/-- **The `parent` word** of the path's `j`th node, live, at a region: the next node's address,
nonzero, below the root; `0` at the root. -/
theorem p_parent (hcs : CS rt r cj t hh D k F live g d) {jf j : Nat}
    (hF : F = BTree.freedTo progGeom t k jf) (hjf : jf ≤ j)
    (hj : j < (BTree.path progGeom t k).length) {A : Cut2} {kk q n : Nat}
    (hq : (A.regions g)[q]? = some ((BTree.stepAt progGeom t k j).addr, n)) :
    (j + 1 < (BTree.path progGeom t k).length →
      (A.envAt kk g d).load q 0 8 = (BTree.stepAt progGeom t k (j + 1)).addr ∧
        (BTree.stepAt progGeom t k (j + 1)).addr ≠ 0) ∧
      (¬j + 1 < (BTree.path progGeom t k).length → (A.envAt kk g d).load q 0 8 = 0) := by
  obtain ⟨hhead, -, -⟩ := p_head hcs hj
  have hL := p_live hcs hF hjf hj
  have hsz := p_size hj
  have hq' : (A.regions g)[q]? = some ((BTree.stepAt progGeom t k j).blk.1, n) := hq
  refine ⟨fun hj1 => ?_, fun hj1 => ?_⟩
  · simp only [hj1, ↓reduceIte] at hhead
    refine ⟨(cs_load hcs hL (A := A) (kk := kk) hq' (o := 0) (by simp only [BTree.Step.blk]; omega)
      hhead.2.2.1).trans (by simp), ?_⟩
    exact live_ne0 hcs (p_live hcs hF (by omega) hj1)
  · simp only [hj1, ↓reduceIte] at hhead
    exact (cs_load hcs hL (A := A) (kk := kk) hq' (o := 0) (by simp only [BTree.Step.blk]; omega)
      hhead.2.2).trans (by simp)

/-- **The `parent_idx` word** of the path's `j`th node below the root. -/
theorem p_pidx (hcs : CS rt r cj t hh D k F live g d) {jf j : Nat}
    (hF : F = BTree.freedTo progGeom t k jf) (hjf : jf ≤ j)
    (hj1 : j + 1 < (BTree.path progGeom t k).length) {A : Cut2} {kk q n : Nat}
    (hq : (A.regions g)[q]? = some ((BTree.stepAt progGeom t k j).addr, n)) :
    (A.envAt kk g d).load q 360 2 = BitVec.ofNat 64 (BTree.stepAt progGeom t k (j + 1)).idx ∧
      (BTree.stepAt progGeom t k (j + 1)).idx ≤ 11 := by
  have hj : j < (BTree.path progGeom t k).length := by omega
  obtain ⟨hhead, -, -⟩ := p_head hcs hj
  obtain ⟨hhead1, hidx1, -⟩ := p_head hcs hj1
  simp only [hj1, ↓reduceIte] at hhead
  have hsz := p_size hj
  have hq' : (A.regions g)[q]? = some ((BTree.stepAt progGeom t k j).blk.1, n) := hq
  have h11 : (BTree.stepAt progGeom t k (j + 1)).idx ≤ 11 := by have := hhead1.1; omega
  exact ⟨cs_word hcs (p_live hcs hF hjf hj) hq' (by simp only [BTree.Step.blk]; omega)
    hhead.2.2.2 (by omega), h11⟩

/-- **The key count word** of the path's `j`th node. -/
theorem p_len (hcs : CS rt r cj t hh D k F live g d) {jf j : Nat}
    (hF : F = BTree.freedTo progGeom t k jf) (hjf : jf ≤ j)
    (hj : j < (BTree.path progGeom t k).length) {A : Cut2} {kk q n : Nat}
    (hq : (A.regions g)[q]? = some ((BTree.stepAt progGeom t k j).addr, n)) :
    (A.envAt kk g d).load q 362 2 = BitVec.ofNat 64 (BTree.stepAt progGeom t k j).len ∧
      (BTree.stepAt progGeom t k j).len ≤ 11 ∧
      (BTree.stepAt progGeom t k j).idx ≤ (BTree.stepAt progGeom t k j).len := by
  obtain ⟨hhead, hidx, -⟩ := p_head hcs hj
  have hsz := p_size hj
  have hq' : (A.regions g)[q]? = some ((BTree.stepAt progGeom t k j).blk.1, n) := hq
  exact ⟨cs_word hcs (p_live hcs hF hjf hj) hq' (by simp only [BTree.Step.blk]; omega) hhead.2.1
    (by have := hhead.1; omega), hhead.1, hidx⟩

/-! ## The entry -/

/-- **The path's split** with an entry left. -/
theorem cs_split (hcs : CS rt r cj t hh D k F live g d) (hk : k < t.count) :
    ∃ pre s post, BTree.Split progGeom D t hh k pre s post :=
  ProverAsm.Bus.X64.BTree.path_split t hh k none (cs_front hcs) hk

/-- **The live blocks after the entry**: those not climbed, the others each once. -/
theorem next_live (hcs : CS rt r cj t hh D k F live g d) (hk : k < t.count)
    {pre : List BTree.Step} {s : BTree.Step} {post : List BTree.Step}
    (hsp : BTree.Split progGeom D t hh k pre s post) :
    (∀ b, BTree.Live (BTree.restBlocks progGeom t k) (pre.map BTree.Step.blk) b ↔
      b ∈ BTree.restBlocks progGeom t (k + 1)) ∧ (BTree.restBlocks progGeom t (k + 1)).Nodup := by
  have hp := ProverAsm.Bus.X64.BTree.rest_perm t hh k none (cs_front hcs) hk
  rw [hsp.2.2.2.2.1] at hp
  have hnd := hp.nodup_iff.mp hcs.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun b => ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩, (List.nodup_append.mp hnd).2.1⟩
  · rcases List.mem_append.mp (hp.subset h1) with h | h
    · exact absurd h h2
    · exact h
  · exact ⟨hp.symm.subset (List.mem_append_right _ h),
      fun hc => (List.nodup_append.mp hnd).2.2 _ hc _ h rfl⟩

/-- **The entry's node** `s`: the path's node after the climbed ones, live; its index below its key
count, at most eleven. -/
theorem s_facts {pre : List BTree.Step} {s : BTree.Step} {post : List BTree.Step}
    (hcs : CS rt r cj t hh D k (pre.map BTree.Step.blk) live g d)
    (hsp : BTree.Split progGeom D t hh k pre s post) :
    BTree.Live (BTree.restBlocks progGeom t k) (pre.map BTree.Step.blk) s.blk ∧ s.idx < s.len ∧
      s.len ≤ 11 ∧ 368 ≤ s.size ∧ BTree.stepAt progGeom t k pre.length = s ∧
      pre.length < (BTree.path progGeom t k).length := by
  have hl := ProverAsm.Bus.X64.BTree.split_len hsp
  have hpl : pre.length < (BTree.path progGeom t k).length := by omega
  have hsa := ProverAsm.Bus.X64.BTree.stepAt_pre hsp.1
  have hL := p_live hcs (ProverAsm.Bus.X64.BTree.freedTo_pre hsp.1).symm le_rfl hpl
  obtain ⟨hhs, -, -⟩ := p_head hcs hpl
  rw [hsa] at hL hhs
  have hsz := p_size hpl
  rw [hsa] at hsz
  exact ⟨hL, hsp.2.2.1, hhs.1, hsz, hsa, hpl⟩

/-- **The edge after the entry**, in the entry's node (an internal node above a climb): the descent
to the next leaf edge starts at its word. -/
theorem slot_start {pre : List BTree.Step} {s : BTree.Step} {post : List BTree.Step}
    (hcs : CS rt r cj t hh D k (pre.map BTree.Step.blk) live g d) (hk : k < t.count)
    (hsp : BTree.Split progGeom D t hh k pre s post) (hne : pre ≠ []) :
    s.size = 464 ∧ BTree.SlotD (T := PNode) progGeom D (BTree.restBlocks progGeom t k)
      (pre.map BTree.Step.blk) (BTree.frontEdge t (k + 1)) pre.length
      (s.addr + BitVec.ofNat 64 (368 + 8 * (s.idx + 1))) := by
  obtain ⟨hsL, hlt, hl11, -, hsa, hpl⟩ := s_facts hcs hsp
  have hpos : 0 < pre.length := List.length_pos_of_ne_nil hne
  obtain ⟨-, -, h464⟩ := p_head hcs (show pre.length - 1 < (BTree.path progGeom t k).length by omega)
  have hsz : s.size = 464 := by
    have := h464 (by omega)
    rwa [show pre.length - 1 + 1 = pre.length by omega, hsa] at this
  obtain ⟨c, hcu, hcs', hcf, hcb⟩ := hsp.2.2.2.2.2.2 hne
  have hnl := (next_live hcs hk hsp).1
  refine ⟨hsz, hpos, ⟨s.blk, hsL, 368 + 8 * (s.idx + 1), by simp only [BTree.Step.blk, hsz]; omega,
    rfl⟩, c, _, hcu, hcs', hcf.symm, fun b hb => (hnl b).mpr (hcb b hb)⟩

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
