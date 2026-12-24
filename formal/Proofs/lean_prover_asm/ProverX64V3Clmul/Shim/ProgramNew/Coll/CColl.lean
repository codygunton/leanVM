module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.CStart

/-!
# `Program::new`'s collect: the walk from `coll`

`coll_step`: from a block's map built, the `Vec`'s allocation (`pa`, `L > 0` entries), or the end
for an empty map: no root (`zf0`), or an empty tree whose path is freed (`z` at a leaf root, the
root's descent `zx 0` or `zd`). The panic at `.LBB188_322` (`32 L` past `isize::MAX`) is not
reached: `L ≤ 2^14`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Bus.X64 (BTree.restBlocks BTree.Live BTree.Agree BTree.nodeBlocks BTree.NodeD
  BTree.frontEdge BTree.freedTo BTree.stepAt BTree.path BTree.ShapeAt)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (c_zero c_lt8 c_and7 gOf_some gOf_none and7_toNat)
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- The loop's facts after a leaf that writes the frame, for new ghosts that keep the loop's. -/
theorem ph_leaf (hr : r.Ok rt S) (hS : fsz ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S A P g st) (hA0 : A.rs[0]? = some (17, fsz + 8)) {cj : Nat} {ex : List HeapBlock}
    (hP : PhaseG rt r cj ex g st.data) {Sl : SState} {d' : MachineData}
    (hm : Match (A.envAt r.k g st.data) Sl d') (hw : writesWithin Sl [(0, 0, fsz)] = true)
    {g' : Nat → BitVec 64} (hg : ∀ j ∈ phGhosts, g' j = g j) : PhaseG rt r cj ex g' d' := by
  obtain ⟨hs, hk, hdf⟩ := Chunk.leaf_mem hr hS hA hA0 hm (.inl rfl) hw
  exact phaseG_ghosts hg (phaseG_stack hr hP hs hk hdf fun _ h => h)

omit [Host] in
/-- A node of the tree is a block the function holds. -/
theorem node_nb {cj : Nat} {t : PNode} {g : Nat → BitVec 64} {d : MachineData} {x : HeapBlock} (hx : x ∈ BTree.nodeBlocks progGeom t) :
    x ∈ (g 31, 128 * r.prog.length) :: bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++
      t.blocks :=
  List.mem_cons_of_mem _ (List.mem_append_right _ ((blocks_perm t).mem_iff.mpr
    (List.mem_append_left _ hx)))

omit [Host] in
/-- The root's block: 368 bytes at height `0`, 464 above. -/
theorem root_mem {D : DataMem} {h : Nat} {t : PNode} (hS : BTree.ShapeAt progGeom D h none t) :
    (t.addr, if h = 0 then 368 else 464) ∈ BTree.nodeBlocks progGeom t := by
  rw [ProverAsm.Bus.X64.BTree.nodeBlocks_unfold, ← size_h hS]
  exact List.mem_cons_self

omit [Host] in
/-- An empty tree's root, a descent's node to its first leaf edge. -/
theorem root_nodeD {D : DataMem} {h : Nat} {t : PNode} (hS : BTree.ShapeAt progGeom D h none t) :
    BTree.NodeD (T := PNode) progGeom D (BTree.restBlocks progGeom t 0) [] (BTree.frontEdge t 0) h
      t.addr :=
  ⟨t, none, rfl, hS, rfl, fun b hb => ⟨by rw [ProverAsm.Bus.X64.BTree.restBlocks_zero]; exact hb,
    List.not_mem_nil⟩⟩

/-- **From `coll`**: the allocation, or the end of an empty map. -/
theorem coll_step (hr : r.Ok rt S) (hS : fsz ≤ S) {cj : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S coll (PColl rt r cj) g st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', r.At S pa (PPa rt r cj) g' st') ∨
      (∃ g', r.At S zf0 (PZf0 rt r cj) g' st') ∨ (∃ g' t h D, r.At S z (PZ rt r cj t h D 0) g' st') ∨
      (∃ g', r.At S (zx 0) (PZx rt r cj 0) g' st') ∨ (∃ g', r.At S zd (PZd rt r cj) g' st')) st := by
  obtain ⟨t, hb, hcj, h67, h72, htr, h71⟩ := hA.p
  have hph : PhaseG rt r cj (treeBlocks t) g st.data := ⟨hb, hcj, h67, h72⟩
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hcases := tree_cases htr h71
  have hlen : ∃ n, n ≤ 2 ^ 14 ∧ lenS.eval (coll.envAt r.k g st.data) = BitVec.ofNat 64 n ∧
      ((t = none ∧ n = 0) ∨ ∃ t0, t = some t0 ∧ n = t0.count) := by
    rcases hcases with ⟨rfl, h69, -⟩ | ⟨t0, rfl, -, h69, h71', hc, -⟩
    · exact ⟨0, by omega, len_eval (.inl ⟨h69, rfl⟩), .inl ⟨rfl, rfl⟩⟩
    · exact ⟨t0.count, hc, len_eval (.inr ⟨h69, h71'⟩), .inr ⟨t0, rfl, rfl⟩⟩
  obtain ⟨n, hn, hlenE, hnt⟩ := hlen
  have hn64 : n < 2 ^ 64 := by omega
  have hnL : (lenS.eval (coll.envAt r.k g st.data)).toNat ≤ 2 ^ 14 := by
    rw [hlenE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]; exact hn
  have hlen0 : (lenS.eval (coll.envAt r.k g st.data)).toNat = n := by
    rw [hlenE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  -- an empty tree's ghosts at the end's cuts: the length `0`, the `Vec`'s capacity `0`
  have hgL : ∀ σ' : List (Nat × Sym), (∀ q ∈ σ', q.1 ≠ 77 ∧ q.1 ≠ 106 ∧ q.1 ≠ 73) →
      gOf (σ' ++ σL) (coll.envAt r.k g st.data) 77 = BitVec.ofNat 64 n ∧
      gOf (σ' ++ σL) (coll.envAt r.k g st.data) 106 = BitVec.ofNat 64 0 := by
    intro σ' hσ'
    have hl : ∀ j, j = 77 ∨ j = 106 ∨ j = 73 → (σ' ++ σL).lookup j = σL.lookup j := by
      intro j hj
      induction σ' with
      | nil => rfl
      | cons q t ih =>
        obtain ⟨a, b⟩ := q
        have ha : (j == a) = false := beq_eq_false_iff_ne.mpr fun he => by
          have := hσ' (a, b) List.mem_cons_self; simp only at this; omega
        simp only [List.cons_append, List.lookup_cons, ha]
        exact ih fun q hq => hσ' q (List.mem_cons_of_mem _ hq)
    refine ⟨?_, ?_⟩
    · rw [gOf_some (by rw [hl 77 (.inl rfl)]; rfl)]; exact hlenE
    · rw [gOf_some (by rw [hl 106 (.inr (.inl rfl))]; rfl)]; rfl
  -- an empty tree: the root, no entry
  have hempty : g 69 ≠ 0 → n = 0 → ∃ t0, t = some t0 ∧ g 69 = t0.addr ∧ t0.count = 0 ∧
      PShape st.data.dmem (g 70).toNat none t0 := by
    intro h69 hn0
    rcases hcases with ⟨-, h69', -⟩ | ⟨t0, rfl, h69a, -, -, -, hsh⟩
    · exact absurd h69' h69
    · rcases hnt with ⟨h, -⟩ | ⟨t1, ht1, rfl⟩
      · cases h
      · cases ht1; exact ⟨t0, rfl, h69a, hn0, hsh⟩
  have hv69 : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 69) (.var 69)) (.lit 0)).eval
      (coll.envAt r.k g st.data) = b → (b = false ↔ g 69 ≠ 0) := by
    intro b hb
    rw [c_zero] at hb
    subst hb
    constructor
    · intro h h0
      have := of_decide_eq_false h
      exact this (by show (g 69).toNat = 0; rw [h0]; rfl)
    · intro h
      exact decide_eq_false fun h0 => h (BitVec.eq_of_toNat_eq h0)
  have hcsZ : ∀ {t0 : PNode}, t = some t0 → t0.count = 0 → ∀ {B : Cut2} {Sl : SState}
      {st' : MachineState}, Match (coll.envAt r.k g st.data) Sl st'.data →
      writesWithin Sl [(0, 0, fsz)] = true → ∀ σ' : List (Nat × Sym),
      (∀ q ∈ σ', q.1 ≠ 77 ∧ q.1 ≠ 106 ∧ q.1 ≠ 73 ∧ q.1 ∉ phGhosts) →
      CS rt r cj t0 (g 70).toNat st.data.dmem t0.count (BTree.freedTo progGeom t0 t0.count 0)
        (BTree.nodeBlocks progGeom t0) (gOf (σ' ++ σL) (coll.envAt r.k g st.data)) st'.data ∧
      gOf (σ' ++ σL) (coll.envAt r.k g st.data) 106 = gOf (σ' ++ σL) (coll.envAt r.k g st.data) 77 := by
    intro t0 ht h0 B Sl st' hm hw σ' hσ'
    subst ht
    obtain ⟨h77, h106⟩ := hgL σ' fun q hq => ⟨(hσ' q hq).1, (hσ' q hq).2.1, (hσ' q hq).2.2.1⟩
    obtain ⟨t1, ht1, -, -, -, -, hsh⟩ := hcases.resolve_left fun h => by cases h.1
    cases ht1
    have hn0 : n = 0 := by
      rcases hnt with ⟨h, -⟩ | ⟨t2, ht2, rfl⟩
      · cases h
      · cases ht2; exact h0
    refine ⟨?_, h106.trans (by rw [h77, hn0])⟩
    have hf : BTree.freedTo progGeom t0 t0.count 0 = [] := by simp [ProverAsm.Bus.X64.BTree.freedTo]
    rw [hf, h0]
    refine cs_start hr hS hA rfl hph hsh h0 (g 70).isLt hm hw (fun j hj => gOf_none ?_) (by rw [h77, hn0]; rfl)
    refine ProverAsm.Bus.X64.LayoutOf.DyingNext.lookup_none fun q hq he => ?_
    rcases List.mem_append.mp hq with hq | hq
    · exact (hσ' q hq).2.2.2 (he ▸ hj)
    · subst he
      revert hj
      simp only [σL, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> decide
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wColl
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `.LBB188_322`: not reached
    simp only [CondsOk, AllOf] at hc
    exact absurd ((p322_false hnL).symm.trans hc.1) Bool.false_ne_true
  · -- no root: the end
    simp only [CondsOk, AllOf] at hc
    obtain ⟨c1, -⟩ := hc
    rw [c_zero] at c1
    have h69 : g 69 = 0 := BitVec.eq_of_toNat_eq (of_decide_eq_true c1)
    rcases hnt with ⟨rfl, rfl⟩ | ⟨t0, rfl, rfl⟩
    swap
    · obtain ⟨t1, ht1, -, h69', -⟩ := hcases.resolve_left fun h => by cases h.1
      exact absurd h69 h69'
    obtain ⟨h77, h106⟩ := hgL [] fun q hq => by cases hq
    refine .done _ (.inr (.inl ⟨_, next_c (B := zf0) (σ := σL) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_c_zf
      (keys_none (by decide)) (l1 := coll.dirty ++ [(0, 0, fsz)]) (l2 := []) (List.append_nil _).symm
      (by decide +kernel) rfl hrt (fresh_none11 rfl) (fun q hq hql => absurd hql (by
        have : zf0.rs.length = 11 := rfl; omega))
      (fun _ _ _ _ _ _ hq _ _ hb => (regions_none11 rfl hq hb).elim) (fun q hq => by cases hq)
      (fun q hq => by cases hq) ⟨⟨[], ?_⟩, h106.trans h77.symm⟩⟩))
    refine ⟨?_, fun i hi => absurd hi (by simp), h77, by decide, fun i hi => absurd hi (by simp),
      by unfold NoWrap; simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; omega⟩
    have hv : ([] : List (Nat × Nat × Nat × Nat)).flatMap valBlock ++
        vecBlock 32 ([] : List (Nat × Nat × Nat × Nat)).length
          (gOf σL (coll.envAt r.k g st.data) 73).toNat = treeBlocks none := rfl
    rw [hv]
    exact ph_leaf hr hS hA rfl hph hm (by decide +kernel) fun j hj => gOf_none (by revert j; decide)
  · -- an empty tree, a leaf root
    simp only [CondsOk, AllOf] at hc
    obtain ⟨c1, c2, c3, -⟩ := hc
    have h69 := (hv69 _ c2).mp rfl
    rw [c_zero] at c1 c3
    have h70 : (g 70).toNat = 0 := of_decide_eq_true c1
    obtain ⟨t0, rfl, h69a, h0, hsh⟩ := hempty h69 (hlen0.symm.trans (of_decide_eq_true c3))
    have hSh := shapeAt_of_pshape t0 _ none hsh
    obtain ⟨hcs, h106⟩ := hcsZ rfl h0 (B := z) hm (by decide +kernel) [(75, .var 69)] (by decide)
    have hF := frontAt_all hSh t0.count le_rfl
    have hx : (t0.addr, 368) ∈ (g 31, 128 * r.prog.length) ::
        bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ treeBlocks (some t0) := by
      have := root_mem hSh
      rw [h70] at this
      exact node_nb this
    have hj : gOf σLz (coll.envAt r.k g st.data) 75 = t0.addr := by
      rw [gOf_some rfl]; exact h69a
    have hreg := one_reg (B := z) rfl rfl (g' := gOf σLz (coll.envAt r.k g st.data)) hx (by decide)
      (Nat.le_refl _) hj
    refine .done _ (.inr (.inr (.inl ⟨_, t0, (g 70).toNat, st.data.dmem, next_c (B := z) (σ := σLz) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_c_z2 (keys_none (by decide)) (l1 := coll.dirty ++ [(0, 0, fsz)])
      (l2 := []) (List.append_nil _).symm (by decide +kernel) rfl hrt hreg.1 hreg.2.1 hreg.2.2
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      ⟨BTree.nodeBlocks progGeom t0, hcs, (step0 hF).1, ?_, h106⟩⟩)))
    rw [hj, (step0 hF).2.1, h0]
    rw [h70] at hSh
    rw [((ProverAsm.Bus.X64.BTree.descend hSh).1 rfl).1]
    rfl
  · -- height a multiple of eight below eight, not zero: no such height
    simp only [CondsOk, AllOf] at hc
    obtain ⟨c1, c2, c3, -⟩ := hc
    rw [c_lt8] at c1
    rw [c_and7] at c2
    rw [c_zero] at c3
    have := of_decide_eq_true c1
    have := of_decide_eq_true c2
    have := of_decide_eq_false c3
    simp only [Sym.eval] at *
    omega
  · -- an empty tree, the root's descent by eight
    simp only [CondsOk, AllOf] at hc
    obtain ⟨c1, c2, c3, c4, c5, -⟩ := hc
    have h69 := (hv69 _ c4).mp rfl
    rw [c_lt8] at c1
    rw [c_and7] at c2
    rw [c_zero] at c3 c5
    have h8 : ¬(g 70).toNat < 8 := of_decide_eq_false c1
    have h7 : (g 70).toNat % 8 = 0 := of_decide_eq_true c2
    obtain ⟨t0, rfl, h69a, h0, hsh⟩ := hempty h69 (hlen0.symm.trans (of_decide_eq_true c5))
    have hSh := shapeAt_of_pshape t0 _ none hsh
    obtain ⟨hcs, h106⟩ := hcsZ rfl h0 (B := zx 0) hm (by decide +kernel) [(75, .var 69), (82, .var 70)]
      (by decide)
    have hx : (t0.addr, 464) ∈ (g 31, 128 * r.prog.length) ::
        bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ treeBlocks (some t0) := by
      have := root_mem hSh
      simp only [show ¬(g 70).toNat = 0 by omega, ↓reduceIte] at this
      exact node_nb this
    have hj : gOf σLx (coll.envAt r.k g st.data) 75 = t0.addr := by
      rw [gOf_some rfl]; exact h69a
    have h82 : gOf σLx (coll.envAt r.k g st.data) 82 = g 70 := by rw [gOf_some rfl]; rfl
    have hreg := one_reg (B := zx 0) rfl rfl (g' := gOf σLx (coll.envAt r.k g st.data)) hx (by decide)
      (by show 376 ≤ 464; omega) hj
    refine .done _ (.inr (.inr (.inr (.inl ⟨_, next_c (B := zx 0) (σ := σLx) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_c_zx (keys_none (by decide)) (l1 := coll.dirty ++ [(0, 0, fsz)])
      (l2 := []) (List.append_nil _).symm (by decide +kernel) rfl hrt hreg.1 hreg.2.1 hreg.2.2
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      ⟨t0, (g 70).toNat, st.data.dmem, BTree.nodeBlocks progGeom t0, ?_, h0,
        by rw [h82]; exact Nat.dvd_of_mod_eq_zero h7, by rw [h82]; omega, ?_, h106⟩⟩))))
    · have := hcs
      rwa [h0, show BTree.freedTo progGeom t0 0 0 = [] by simp [ProverAsm.Bus.X64.BTree.freedTo]] at this
    · rw [h82, hj, Nat.sub_zero]
      exact root_nodeD hSh
  · -- an empty tree, the root's descent a step at a time
    simp only [CondsOk, AllOf] at hc
    obtain ⟨c1, c2, c3, c4, -⟩ := hc
    have h69 := (hv69 _ c3).mp rfl
    rw [c_and7] at c1
    rw [c_zero] at c2 c4
    have h7 : ¬(g 70).toNat % 8 = 0 := of_decide_eq_false c1
    obtain ⟨t0, rfl, h69a, h0, hsh⟩ := hempty h69 (hlen0.symm.trans (of_decide_eq_true c4))
    have hSh := shapeAt_of_pshape t0 _ none hsh
    obtain ⟨hcs, h106⟩ := hcsZ rfl h0 (B := zd) hm (by decide +kernel)
      [(75, .var 69), (83, .lit 0), (82, .bin .and .W64 (.var 70) (.lit 7))] (by decide)
    have hx : (t0.addr, 464) ∈ (g 31, 128 * r.prog.length) ::
        bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ treeBlocks (some t0) := by
      have := root_mem hSh
      simp only [show ¬(g 70).toNat = 0 by omega, ↓reduceIte] at this
      exact node_nb this
    have hj : gOf σLd (coll.envAt r.k g st.data) 75 = t0.addr := by
      rw [gOf_some rfl]; exact h69a
    have h82 : (gOf σLd (coll.envAt r.k g st.data) 82).toNat = (g 70).toNat % 8 := by
      rw [gOf_some rfl]; exact and7_toNat (g 70)
    have h83 : gOf σLd (coll.envAt r.k g st.data) 83 = 0 := by rw [gOf_some rfl]; rfl
    have hreg := one_reg (B := zd) rfl rfl (g' := gOf σLd (coll.envAt r.k g st.data)) hx (by decide)
      (by show 376 ≤ 464; omega) hj
    refine .done _ (.inr (.inr (.inr (.inr ⟨_, next_c (B := zd) (σ := σLd) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_c_zd (keys_none (by decide)) (l1 := coll.dirty ++ [(0, 0, fsz)])
      (l2 := []) (List.append_nil _).symm (by decide +kernel) rfl hrt hreg.1 hreg.2.1 hreg.2.2
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      ⟨t0, (g 70).toNat, st.data.dmem, BTree.nodeBlocks progGeom t0, ?_, h0,
        congrArg BitVec.toNat (gOf_none (σ := σLd) (j := 70) rfl),
        by rw [h83, h82]; exact Nat.pos_of_ne_zero h7, h82, ?_, h106⟩⟩))))
    · have := hcs
      rwa [h0, show BTree.freedTo progGeom t0 0 0 = [] by simp [ProverAsm.Bus.X64.BTree.freedTo]] at this
    · rw [h83, hj]
      exact root_nodeD hSh
  · -- a length whose `32 L` is `0`: no such length
    simp only [CondsOk, AllOf] at hc
    obtain ⟨c1, c2, -⟩ := hc
    rw [c_zero] at c1 c2
    have h1 := of_decide_eq_false c1
    have h2 := of_decide_eq_true c2
    have he : Sym.eval (coll.envAt r.k g st.data) (.bin .shl .W64 lenS (.lit 5)) =
        BinOp.apply .shl .W64 (lenS.eval (coll.envAt r.k g st.data)) (BitVec.ofNat 64 5) := rfl
    rw [he, shl5_eval hnL, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 32 hnL) (by decide))] at h2
    unfold lenS at h2
    exact (h1 (by omega)).elim
  · -- the allocation
    simp only [CondsOk, AllOf] at hc
    obtain ⟨c1, -⟩ := hc
    rw [c_zero] at c1
    have h1 := of_decide_eq_false c1
    have he : Sym.eval (coll.envAt r.k g st.data) (.bin .shl .W64 lenS (.lit 5)) =
        BinOp.apply .shl .W64 (lenS.eval (coll.envAt r.k g st.data)) (BitVec.ofNat 64 5) := rfl
    have h32 : 32 * n < 2 ^ 64 := by omega
    have hshl : Sym.eval (coll.envAt r.k g st.data) (.bin .shl .W64 lenS (.lit 5)) =
        BitVec.ofNat 64 (32 * n) := by rw [he, shl5_eval hnL, hlen0]
    have hn0 : n ≠ 0 := fun h => h1 (by
      show (Sym.eval (coll.envAt r.k g st.data) (.bin .shl .W64 lenS (.lit 5))).toNat = 0
      rw [hshl, h, Nat.mul_zero]; rfl)
    obtain ⟨t0, rfl, h69a, h69, h71', hcn, hsh⟩ := hcases.resolve_left fun h => by
      rcases hnt with ⟨-, h0⟩ | ⟨t1, ht1, rfl⟩
      · exact hn0 h0
      · rw [h.1] at ht1; cases ht1
    have hnc : n = t0.count := by
      rcases hnt with ⟨h, -⟩ | ⟨t1, ht1, rfl⟩
      · cases h
      · cases ht1; rfl
    subst hnc
    obtain ⟨hs, hk, hdf⟩ := Chunk.leaf_mem hr hS hA rfl hm (.inl rfl) (by decide +kernel)
    refine .done _ (.inl ⟨_, next_c (B := pa) (σ := σPa) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_pa (keys_none (by decide)) (l1 := coll.dirty ++ [(0, 0, fsz)])
      (l2 := []) (List.append_nil _).symm (by decide +kernel) rfl hrt (fresh_none11 rfl)
      (fun q hq hql => absurd hql (by have : pa.rs.length = 11 := rfl; omega))
      (fun _ _ _ _ _ _ hq _ _ hb => (regions_none11 rfl hq hb).elim) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      ⟨t0, (g 70).toNat, st.data.dmem, ?_, hsh, fun b hb i hi => ?_, gOf_some rfl |>.trans hlenE,
        by omega, hcn, (gOf_some rfl).trans hshl, by rw [gOf_none rfl]; exact h69a,
        by rw [gOf_none rfl]; rfl, by rw [gOf_none rfl]; exact h71', ?_⟩⟩)
    · exact blkG_perm (ph_leaf hr hS hA rfl hph hm (by decide +kernel)
        fun j hj => gOf_none (by revert j; decide)).1 (blocks_perm t0) |> fun h =>
          ⟨h, (ph_leaf hr hS hA rfl hph hm (by decide +kernel) fun j hj => gOf_none (by revert j; decide)).2⟩
    · exact RtIn.agree hr.2 hrt hs (fun _ h => h) b (node_nb hb) i hi
    · show (gOf σPa (coll.envAt r.k g st.data) 79).toNat % 2 = 1
      rw [gOf_some rfl]
      show (BinOp.apply .merge .W8 _ _).toNat % 2 = 1
      rw [merge8_odd]
      simp only [Sym.eval, SBool.eval]
      have hz : (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((coll.envAt r.k g st.data).vars 69)
          ((coll.envAt r.k g st.data).vars 69)) (BitVec.ofNat 64 0))) = true := by
        rw [ProverAsm.Bus.X64.LayoutOf.DyingNext.cmp_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.and_self]
        simpa using h69
      simp only [hz, ↓reduceIte]
      rfl

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
