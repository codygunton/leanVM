module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepFS

/-!
# A level of the climb: a full parent's split, the new node's children

`f3_fl`: from `F3 pi` (the copies done) to `FL pi`: the new node `N`'s children (the parent `P`'s
children past the middle `m`, the words at `N`'s edges) are regions `14` on.

- `blk_of_nodesN`: new regions at nodes' addresses or at one more block's, distinct, are in distinct
  blocks.
- `n_edge`: the word at `N`'s edge `j` is `P`'s edge `m + 1 + j`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

/-- **New regions at nodes' addresses or at the block `(c, n)`**, distinct regions at distinct
addresses: in distinct blocks of the nodes' and `(c, n)`. -/
theorem blk_of_nodesN {ns : List FNode} {c : BitVec 64} {n : Nat} {R : List (BitVec 64 × Nat)}
    (hnd : (ns.map (·.a)).Nodup) (hc : ∀ y ∈ ns, y.a ≠ c)
    (hn : ∀ q b m, 11 ≤ q → R[q]? = some (b, m) → (∃ y ∈ ns, y.a = b ∧ m ≤ y.size) ∨
      (b = c ∧ m ≤ n))
    (hd : ∀ q1 q2 b1 m1 b2 m2, 11 ≤ q1 → 11 ≤ q2 → q1 ≠ q2 → R[q1]? = some (b1, m1) →
      R[q2]? = some (b2, m2) → b1 ≠ b2) :
    ∃ blk : Nat → HeapBlock,
      (∀ q b m, 11 ≤ q → R[q]? = some (b, m) → blk q ∈ flatBlocks ns ++ [(c, n)] ∧ (blk q).1 = b ∧
        m ≤ (blk q).2) ∧
      (∀ q1 q2 b1 m1 b2 m2, 11 ≤ q1 → 11 ≤ q2 → q1 ≠ q2 → R[q1]? = some (b1, m1) →
        R[q2]? = some (b2, m2) → blk q1 ≠ blk q2) := by
  let f : BitVec 64 × Nat → HeapBlock := fun p => if p.1 = c then (c, n) else (p.1, nsz ns p.1)
  have hf1 : ∀ p, (f p).1 = p.1 := fun p => by
    simp only [f]; split
    · rename_i h; exact h.symm
    · rfl
  refine ⟨fun q => ((R[q]?).map f).getD (0, 0), ?_, ?_⟩
  · intro q b m hq h
    simp only [h, Option.map_some, Option.getD_some]
    refine ⟨?_, hf1 _, ?_⟩ <;> rcases hn q b m hq h with ⟨y, hy, rfl, hm⟩ | ⟨rfl, hm⟩
    · simp only [f, hc y hy, ↓reduceIte]
      rw [nsz_of hnd hy]
      exact List.mem_append_left _ (node_mem_flat hy)
    · simp only [f, ↓reduceIte]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · simp only [f, hc y hy, ↓reduceIte]
      rw [nsz_of hnd hy]
      exact hm
    · simp only [f, ↓reduceIte]
      exact hm
  · intro q1 q2 b1 m1 b2 m2 h1 h2 hne hq1 hq2 he
    simp only [hq1, hq2, Option.map_some, Option.getD_some] at he
    have := congrArg Prod.fst he
    rw [hf1, hf1] at this
    exact hd q1 q2 b1 m1 b2 m2 h1 h2 hne hq1 hq2 this

/-- The node at `c` is none of the nodes, its block the function's and apart from theirs. -/
theorem base_ne_nodes [Kraken.Labels] {rt : Runtime} {r : Run} {cj : Nat} {ns : List FNode}
    {ex : List HeapBlock} {g : Nat → BitVec 64} {d : MachineData}
    (hb : BlkG rt r cj (flatBlocks ns ++ ex) g d) {c : BitVec 64} {n : Nat} (hx : (c, n) ∈ ex)
    (hn : 0 < n) : ∀ y ∈ ns, y.a ≠ c := by
  intro y hy he
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, σ, hrtσ, -, -, -, ⟨hnd, how⟩, -, -⟩ := hrt
  have hyn : (y.a, y.size) ∈ (g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++ (flatBlocks ns ++ ex) :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ (node_mem_flat hy)))
  have hxn : (c, n) ∈ (g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++ (flatBlocks ns ++ ex) :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hx))
  have hne : (y.a, y.size) ≠ (c, n) := by
    intro h
    have h2 := (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.1
    exact (List.nodup_append.mp h2).2.2 _ (node_mem_flat hy) _ hx h
  exact base_ne_of_apart (ProverAsm.Bus.X64.BTree.apart_of_mem hrtσ.2.1.1.2.1 (how _ hyn).2.1
    (how _ hxn).2.1 hne) (by have := y.size_ge; simp only; omega) hn he

theorem fl_rs (pi : Nat) : (FL pi).rs = baseRs ++ (nR3 ++ chRs (11 - smid pi)) := rfl

theorem fl_len (pi : Nat) : (FL pi).rs.length = 14 + (11 - smid pi) := by
  simp [fl_rs, baseRs, nR3, pR, chRs]; omega

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **The new node's children as regions** (`F3` to `FL`). -/
theorem f3_fl (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w pi : Nat} (hok : okF pi = true)
    {c91 c92 c95 c96 : BitVec 64} (h96 : c96 ≠ 0) {E : List FNode → FNode → (Nat → BitVec 64) → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S (F3 pi) (QF rt r cj w c91 c92 c95 c96 (fP3 (smid pi)) (fN3 (smid pi))
      (some (smid pi)) E) g st) :
    Eventually (step1 Host.exe) (r.In S (FL pi) (QF rt r cj w c91 c92 c95 c96 (fP3 (smid pi))
      (fN3 (smid pi)) (some (smid pi)) E)) st := by
  simp only [okF, Bool.and_eq_true] at hok
  obtain ⟨l, hw, hP⟩ := m1_spec hok.1.1.1.1.2
  simp only [atSt, Bool.and_eq_true] at hP
  have hal := atLeaf_sound hP.1
  have hm6 := smid_range pi
  set m := smid pi with hmdef
  set cnt := 11 - m with hcnt
  refine walk_one hr.1 hA hw (.inl rfl) (by rw [hal.stop]; trivial) fun st' ⟨hm, _, hpc⟩ => ?_
  rw [hal.stop] at hpc
  have hww : writesWithin l.S [(0, 0, fsz)] = true := writesWithin_of_edgeOk2 hal.ok
  have hc0 : (F3 pi).rs[0]? = some (17, fsz + 8) := rfl
  obtain ⟨hs, hk, hdf⟩ := Chunk.leaf_mem hr hS hA hc0 hm (.inl rfl) hww
  have hQ := qf_stack hr hA.p hs hk hdf (fun _ h => h) (.inl h96)
  let env := (F3 pi).envAt r.k g st.data
  let g' := gOf (σch 13 0 cnt) env
  have hg' : ∀ j < 101, g' j = g j := fun j hj => Coll.gOf_none (σch_low 13 0 cnt j hj)
  obtain ⟨ns, nR, nT, v, d0, P, hcx, e91, e92, e95, e96, hP', hPa, hPL, hPh, hRh, hag, hmP, hmN, -,
    -⟩ := hA.p
  have hl := hcx.links
  have hb := hcx.base.1
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hok3 := okS_all m (by omega) (by omega)
  have hel : P.edges.length = 12 := by rw [((hcx.at0 P hP').2.2.2.2.2.2 hPh).1, hPL]
  -- the children: `P`'s edges past the middle, the words at `N`'s edges
  have hregN : env.regions[13]? = some (c96, 464) := by rw [← e96]; rfl
  have hchild : ∀ j (hj : j < cnt), g' (101 + j) = P.edges[m + 1 + j]'(by omega) := by
    intro j hj
    show (sv (σch 13 0 cnt) (101 + j)).eval env = _
    simp only [sv, σch_at 13 0 cnt j hj, Option.getD_some]
    have hu := usize_xmap hmN (o1 := 368 + 8 * (m + 1 + j)) (o2 := 368 + 8 * (0 + j)) (by omega)
      (fun t ht => by
        have := (okS_spec hok3 (t := 368 + 8 * (0 + j) + t) (by omega)).1
          (.old (368 + 8 * (m + 1 + j) + t)) (by
            rw [splitRF_edge (by omega) (by omega),
              show 368 + 8 * (0 + j) + t + 8 * (m + 1) = 368 + 8 * (m + 1 + j) + t by omega])
        exact this)
      (((hcx.at0 P hP').2.2.2.2.2.2 hPh).2 (m + 1 + j) (by omega))
    show env.load 13 (368 + 8 * (0 + j)) 8 = _
    simp only [off] at hu
    rw [load_usize hregN hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hkid : ∀ j (hj : j < cnt), ∃ c ∈ ns, c.a = g' (101 + j) ∧ c.p = P.a ∧ c.pi = m + 1 + j ∧
      c.h + 1 = P.h := fun j hj => by
    obtain ⟨c, hc, hca, hcp, hcpi, hch⟩ := hl.down P hP' (m + 1 + j) (by omega)
    exact ⟨c, hc, by rw [hca, hchild j hj], hcp, hcpi, hch⟩
  have hNn := base_ne_nodes hcx.base.1 (c := c96) (n := 464)
    (List.mem_append_right _ (by simp only [newBlk, h96, ↓reduceIte, List.mem_singleton])) (by omega)
  refine .done _ ⟨g', hA.next (B := FL pi) hm hpc hal.ok ?_ ?_ (by intro q hq; cases hq) ?_
    (QF.ghosts (fun j hj => hg' j (by omega)) hQ)⟩
  · -- fresh: `P`, the right half, `N`, the children
    have hregs : ∀ q b n', 11 ≤ q → ((FL pi).regions g')[q]? = some (b, n') →
        (q = 11 ∧ b = P.a ∧ n' = 464) ∨ (q = 12 ∧ b = nR.a ∧ n' = 368) ∨ (q = 13 ∧ b = c96 ∧ n' = 464) ∨
          ∃ j < cnt, q = 14 + j ∧ b = g' (101 + j) ∧ n' = 368 := by
      intro q b n' hq h
      obtain ⟨x, hx, rfl, rfl⟩ := regions_extra (fl_rs pi) h hq
      rcases ch_get hx with ⟨hk', hx'⟩ | ⟨j, hj, hqj, rfl⟩
      · rw [show nR3 = [(89, 464), (95, 368), (96, 464)] from rfl] at hx' hk'
        simp only [List.length_cons, List.length_nil] at hk'
        have : q - 11 = 0 ∨ q - 11 = 1 ∨ q - 11 = 2 := by omega
        rcases this with h0 | h0 | h0 <;> rw [h0] at hx' <;>
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hx' <;>
          subst hx'
        · exact .inl ⟨by omega, by rw [hg' 89 (by omega), hPa], rfl⟩
        · exact .inr (.inl ⟨by omega, by rw [hg' 95 (by omega), hcx.hRa], rfl⟩)
        · exact .inr (.inr (.inl ⟨by omega, by rw [hg' 96 (by omega), e96], rfl⟩))
      · exact .inr (.inr (.inr ⟨j, hj, by simp [nR3, pR] at hqj; omega, rfl, rfl⟩))
    have hPR : P.a ≠ nR.a := fun he => by
      rw [hl.eq_of_a hP' hcx.hR he] at hRh; omega
    obtain ⟨blk, hblk, hinj⟩ := blk_of_nodesN hl.nodup hNn (c := c96) (n := 464)
      (R := (FL pi).regions g') (fun q b n' hq h => by
        rcases hregs q b n' hq h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
          ⟨j, hj, -, rfl, rfl⟩
        · exact .inl ⟨P, hP', rfl, by rw [size_int hPh]⟩
        · exact .inl ⟨nR, hcx.hR, rfl, nR.size_ge⟩
        · exact .inr ⟨rfl, le_rfl⟩
        · obtain ⟨c, hc, hca, -⟩ := hkid j hj
          exact .inl ⟨c, hc, hca, c.size_ge⟩)
      (fun q1 q2 b1 m1 b2 m2 h1 h2 hne hq1 hq2 => by
        have hNP := hNn P hP'
        have hNR := hNn nR hcx.hR
        have kP : ∀ j (hj : j < cnt), g' (101 + j) ≠ P.a := fun j hj he => by
          obtain ⟨c, hc, hca, -, -, hch⟩ := hkid j hj
          rw [hl.eq_of_a hc hP' (hca.trans he)] at hch; omega
        have kR : ∀ j (hj : j < cnt), g' (101 + j) ≠ nR.a := fun j hj he => by
          obtain ⟨c, hc, hca, hcp, -⟩ := hkid j hj
          rw [hl.eq_of_a hc hcx.hR (hca.trans he), hcx.hRp] at hcp
          exact hl.ne0 P hP' hcp.symm
        have kN : ∀ j (hj : j < cnt), g' (101 + j) ≠ c96 := fun j hj he => by
          obtain ⟨c, hc, hca, -⟩ := hkid j hj
          exact hNn c hc (hca.trans he)
        have kk : ∀ j1 (hj1 : j1 < cnt) j2 (hj2 : j2 < cnt), g' (101 + j1) = g' (101 + j2) →
            j1 = j2 := fun j1 hj1 j2 hj2 he => by
          obtain ⟨c1, hc1, hca1, -, hpi1, -⟩ := hkid j1 hj1
          obtain ⟨c2, hc2, hca2, -, hpi2, -⟩ := hkid j2 hj2
          have := congrArg FNode.pi (hl.eq_of_a hc1 hc2 (hca1.trans (he.trans hca2.symm)))
          omega
        rcases hregs q1 b1 m1 h1 hq1 with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
            ⟨j1, hj1, rfl, rfl, -⟩ <;>
          rcases hregs q2 b2 m2 h2 hq2 with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
            ⟨j2, hj2, rfl, rfl, -⟩
        all_goals first
          | exact absurd rfl hne
          | exact hPR | exact hPR.symm | exact fun h => hNP h.symm | exact hNP
          | exact fun h => hNR h.symm | exact hNR
          | exact kP _ hj1 | exact fun h => kP _ hj2 h.symm
          | exact kR _ hj1 | exact fun h => kR _ hj2 h.symm
          | exact kN _ hj1 | exact fun h => kN _ hj2 h.symm
          | exact fun h => hne (by rw [kk _ hj1 _ hj2 h]))
    have hbaseA : Coll.BaseOk (F3 pi) = true := by
      simp only [Coll.BaseOk, Bool.and_eq_true, beq_iff_eq]; exact ⟨take_rs rfl, rfl⟩
    refine fresh_many hr.2 hS hA hbaseA (p := 14) (by omega)
      (base_regions (take_rs rfl) (take_rs rfl) fun x hx =>
        Coll.gOf_none (σch_low _ _ _ x.1 (baseRs_low x hx))) hrt blk
      (fun q b n' hq h => ?_) hinj (fun q hq hql => by
        rw [fl_len] at hql
        exact List.mem_range'_1.mpr ⟨by omega, by omega⟩) hk
    obtain ⟨h1, h2, h3⟩ := hblk q b n' hq h
    refine ⟨?_, h2, h3⟩
    rcases List.mem_append.mp h1 with h1 | h1
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ h1))
    · rw [List.mem_singleton] at h1
      rw [h1]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (by simp only [newBlk, h96, ↓reduceIte, List.mem_singleton]))))
  · -- the children's aliases: `N`'s edge words, which the leaf kept
    intro q hq
    obtain ⟨j, hj, rfl⟩ := mem_chAl hq
    have hbB : ((FL pi).envAt r.k g' st'.data).regions[13]? = some (c96, 464) := by
      show ((FL pi).regions g')[13]? = _
      rw [Cut.regions_get]
      show some (g' 96, 464) = _
      rw [hg' 96 (by omega), e96]
    have hbj : ((FL pi).envAt r.k g' st'.data).regions[14 + j]? = some (g' (101 + j), 368) := by
      show ((FL pi).regions g')[14 + j]? = _
      rw [Cut.regions_get, fl_rs, ← List.append_assoc,
        List.getElem?_append_right (by simp [baseRs, nR3, pR]),
        show 14 + j - (baseRs ++ nR3).length = j by simp [baseRs, nR3, pR], chRs_get hj]
      rfl
    have hgj : g' (101 + j) = env.load 13 (368 + 8 * (0 + j)) 8 := by
      show (sv (σch 13 0 cnt) (101 + j)).eval env = _
      simp only [sv, σch_at 13 0 cnt j hj, Option.getD_some]
      rfl
    show ((FL pi).envAt r.k g' st'.data).load 13 (368 + 8 * (0 + j)) 8 =
      ((FL pi).envAt r.k g' st'.data).base (14 + j) + BitVec.ofInt 64 0
    rw [Env.base_eq hbj, BitVec.ofInt_ofNat, BitVec.add_zero, hgj]
    unfold Env.load
    rw [Env.base_eq hbB, Env.base_eq hregN]
    congr 2
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    show (st'.data.dmem.get? _).getD 0 = (st.data.dmem.get? _).getD 0
    have hNb : ((c96, 464) : HeapBlock) ∈ (g 31, 128 * r.prog.length) ::
        bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++
          (flatBlocks ns ++ (vecBlock 2 c91.toNat c92.toNat ++ newBlk c96 464)) :=
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (by simp only [newBlk, h96, ↓reduceIte, List.mem_singleton]))))
    have hag' := Coll.RtIn.agree hr.2 hrt hs (fun _ h => h)
    rw [show c96 + BitVec.ofNat 64 (368 + 8 * (0 + j) + t) = c96 + BitVec.ofNat 64 (368 + 8 * (0 + j) + t)
      from rfl, ← hag' _ hNb _ (by simp only; omega)]
  · -- the leaf wrote the frame
    intro a h
    rcases h with h | h
    · obtain ⟨q, hqm, hrest⟩ := h
      have hcq := List.all_eq_true.mp hal.cov q hqm
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hcq
      rcases hcq with hcq | hq11
      · exact .inl (covered_spec (g' := g') (fun _ _ => rfl) hcq ⟨q, List.mem_singleton_self _, hrest⟩)
      · exfalso
        rcases List.mem_append.mp hqm with hqd | hql
        · simp only [F3, mk, dirty0, List.append_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hqd
          rcases hqd with rfl | rfl <;> simp at hq11
        · simp only [wsLim, List.map_nil, List.mem_singleton] at hql
          subst hql; simp at hq11
    · exact .inr h

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
