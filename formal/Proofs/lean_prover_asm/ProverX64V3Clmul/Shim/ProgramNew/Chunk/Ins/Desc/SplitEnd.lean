module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.SplitDone

/-!
# A full leaf's split: the key's entry, then the climb or a new root

`step_e`: from `E i` the walk writes the key's entry into its half (its word, an empty `Vec`, the
half's length), stores the middle entry for the climb, and tests the leaf's `parent`: not `0`, the
climb (`Cl`, the parent region `12`, the right half `13`); `0`, a new root (`NR`). A third leaf,
the middle entry's capacity `2^64 - 1` (`Option::None`'s niche: through `.LBB188_216` to the cut
`.LBB188_224`), is dead: the capacity is at most `2^15` (`VecsOk`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-- The middle entry's capacity is `Option::None`'s niche (`cmpq $-1`). -/
def c97 : SBool := .cmp .eq .W64 (.var 97) (.lit 18446744073709551615)

/-- The leaf's `parent` is `0`. -/
def cpar : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 11 0 8) (.load 11 0 8)) (.lit 0)

/-- **What the walk from `E i` writes** (state `S`, ranges `lim`): in the key's half its key (`78`),
its entry's `Vec` (capacity `0`, buffer `2`, length `0`), its length; nothing in the other half. -/
abbrev EndW (i : Nat) (S : SState) (lim : List (Nat × Nat × Nat)) : Prop :=
  writesWithin S lim = true ∧ LimOk lim = true ∧
    limIn lim (sxr i) [(8 + 8 * sidx i, 16 + 8 * sidx i), (96 + 24 * sidx i, 120 + 24 * sidx i),
      (362, 364)] = true ∧ limIn lim (sor i) [] = true ∧
    (∀ t < 8, findWrite (sxr i) (8 + 8 * sidx i + t) S.mem = some (.var 78, t)) ∧
    (∀ t < 8, findWrite (sxr i) (96 + 24 * sidx i + t) S.mem = some (.lit 0, t)) ∧
    (∀ t < 8, findWrite (sxr i) (104 + 24 * sidx i + t) S.mem = some (.lit 2, t)) ∧
    (∀ t < 8, findWrite (sxr i) (112 + 24 * sidx i + t) S.mem = some (.lit 0, t)) ∧
    (∀ t < 2, findWrite (sxr i) (362 + t) S.mem = some (.lit (sxlen i + 1), t))

/-- A list whose keys are all at least `k` has no ghost below `k`. -/
theorem lookup_lt {σ : List (Nat × Sym)} {k : Nat} (h : ∀ q ∈ σ, k ≤ q.1) {j : Nat} (hj : j < k) :
    σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    have hq := h q List.mem_cons_self
    have hne : (j == q.1) = false := by simp; omega
    simp only [List.lookup, hne]
    exact ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq')

theorem loopGhosts_lt : ∀ j ∈ loopGhosts, j < 79 := by decide

section
variable [Kraken.Labels] {rt : Runtime} {r : Run}

/-- `PBase` with other ghosts that agree on the loop's. -/
theorem pbase_ghosts {cj w : Nat} {ns : List FNode} {ex : List HeapBlock} {g g' : Nat → BitVec 64}
    {d : MachineData} (hg : ∀ j ∈ loopGhosts, g' j = g j) (h : PBase rt r cj w ns ex g d) :
    PBase rt r cj w ns ex g' d := by
  have e : ∀ j, j ∈ loopGhosts → g' j = g j := hg
  obtain ⟨hb, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨blkG_ghosts (fun j hj => e j (List.mem_append_left _ hj)) hb, h1, ?_, ?_, h4, h5, ?_, ?_, h8⟩
  · rw [e 67 (by decide)]; exact h2
  · rw [e 72 (by decide), e 31 (by decide)]; exact h3
  · rw [e 74 (by decide), e 31 (by decide)]; exact h6
  · rw [e 71 (by decide)]; exact h7

end

/-- The key's half with the key: its entry. -/
theorem nT'_val {i : Nat} (hi : i ≤ 11) {n : FNode} (h11 : n.vals.length = 11) (h0 : n.h = 0)
    {g : Nat → BitVec 64} (hna : n.a = g 80) : (nT' i n g).vals[sidx i]? = some (kv g) := by
  obtain ⟨-, -, hxl, -, -, -⟩ := xHalf_facts hi h11 h0 hna
  obtain ⟨-, -, hsl, -⟩ := split_nums hi
  have hlen : sidx i ≤ (xHalf i n (g 81)).vals.length := by omega
  simp only [nT', FNode.insV]
  rw [List.getElem?_eq_getElem (by rw [List.length_insertIdx_of_le_length hlen]; omega),
    List.getElem_insertIdx_self]

/-- The key's half with the key: its memory, from the walk's writes. -/
theorem nT'_at [Kraken.Labels] {i : Nat} (hi : i ≤ 11) {n : FNode} (h11 : n.vals.length = 11)
    (h0 : n.h = 0) {g : Nat → BitVec 64} (hna : n.a = g 80) {env : Env} {Sy : SState}
    {d d1 : MachineData} (hm : Match env Sy d1)
    (hb : env.regions[sxr i]? = some (nbase (sxr i) g, 368)) (hg78 : env.vars 78 = g 78)
    (hx : (xHalf i n (g 81)).AtIns d.dmem (sidx i) true true) {lim : List (Nat × Nat × Nat)}
    (hW : EndW i Sy lim)
    (hk : ∀ t < 368, ¬InWs [(8 + 8 * sidx i, 16 + 8 * sidx i), (96 + 24 * sidx i, 120 + 24 * sidx i),
      (362, 364)] t → d1.dmem.get? (nbase (sxr i) g + BitVec.ofNat 64 t) =
        d.dmem.get? (nbase (sxr i) g + BitVec.ofNat 64 t)) :
    (nT' i n g).At d1.dmem := by
  obtain ⟨-, -, -, -, wk, wc, wp, wl, wn⟩ := hW
  obtain ⟨hxa, -, hxl, -, -, -⟩ := xHalf_facts hi h11 h0 hna
  obtain ⟨-, -, hsl, hx6, -⟩ := split_nums hi
  have hkey := ProverAsm.Bus.X64.usizeAt_of_bytes (wrote_bytes hm hb (o := 8 + 8 * sidx i)
    (by omega) wk)
  rw [show (Sym.var 78).eval env = g 78 from hg78] at hkey
  refine FNode.AtIns.insV hx (by omega) (fun t ht h1 h2 h3 => by
      rw [hxa]
      exact hk t ht fun ⟨p, hp, hp1, hp2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> simp only at hp1 hp2 <;> omega)
    (by rw [hxa]; exact hkey)
    (by rw [hxa]; exact wrote_usize hm hb (by omega) (by simp [kv]) wc)
    (by rw [hxa]; exact wrote_usize hm hb (by omega) (by simp [kv]) wp)
    (by rw [hxa]; exact wrote_usize hm hb (by omega) (by simp [kv]) wl) (Nat.le_refl _) (by simp [kv])
    (by rw [hxa, hxl]; exact wrote_len hm hb (by omega) (by omega) wn)

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

omit [Host] in
/-- The right half's block: the new node's. -/
theorem nR'_a {i : Nat} {n : FNode} {g : Nat → BitVec 64} : (nR' i n g).a = g 81 := by
  unfold nR'; cases sgt i <;> rfl

omit [Host] in
/-- The leaf's `parent` field, from the halves at `E`. -/
theorem lpar {i : Nat} {n : FNode} {g : Nat → BitVec 64} {d : DataMem} (hna : n.a = g 80)
    (ho : (oHalf i n (g 81)).At d) (hx : (xHalf i n (g 81)).AtIns d (sidx i) true true) :
    UsizeAt d (g 80) n.p.toNat := by
  unfold oHalf at ho
  unfold xHalf at hx
  cases hs : sgt i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at ho hx
  · rw [← hna]; exact hx.2.2.1
  · rw [← hna]; exact ho.2.2.1

/-- **The end of the split's own steps**, at `E i`: the climb, or a new root. -/
theorem step_e (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w i : Nat} (hi : i ≤ 11) {S0 S1 S2 : SState}
    {lim1 lim2 : List (Nat × Nat × Nat)}
    (hw : run code jt ecuts (E i).i (E i).S = some
      [⟨[(c97, true)], S0, .at label_224Offset⟩, ⟨[(cpar, true), (c97, false)], S1, .at NR.i⟩,
        ⟨[(cpar, false), (c97, false)], S2, .at Cl.i⟩])
    (okN : edgeOk2 (σNR i) (E i) NR 11 S1 lim1 = true) (hW1 : EndW i S1 lim1)
    (covN : ((E i).dirty ++ lim1).all (fun q => covered (σNR i) [] (E i) NR q ||
      ((q.1 == 11 || q.1 == 12) && decide (q.2.2 ≤ 368))) = true)
    (okC : edgeOk2 (σCl i) (E i) Cl 11 S2 lim2 = true) (hW2 : EndW i S2 lim2)
    (covC : ((E i).dirty ++ lim2).all (fun q => covered (σCl i) [] (E i) Cl q ||
      ((q.1 == 11 || q.1 == 12) && decide (q.2.2 ≤ 368))) = true) :
    r.Reach S (E i) (SP rt r cj w (QM2 i)) fun st ↦
      r.In S Cl (PC rt r cj w) st ∨ r.In S NR (PNR rt r cj w) st := by
  intro g st hA
  obtain ⟨ns, n, hctx, hmid, ho, hx⟩ := hA.p
  have hctx0 := hctx
  obtain ⟨⟨-, -, -, -, -, -, -, -, hvo⟩, hl, -, -, hn, hna, hh0, h11, -⟩ := hctx0
  obtain ⟨h4, h6, hsl, hx6, hxl, hsxr, -⟩ := split_nums hi
  have hsA : SCut (E i) := ⟨rfl, rfl⟩
  have hb11 : ((E i).envAt r.k g st.data).regions[11]? = some (g 80, 368) := hsA.r11
  have hpar : ((E i).envAt r.k g st.data).load 11 0 8 = n.p := by
    have hu : UsizeAt ((E i).envAt r.k g st.data).mem0 (g 80 + BitVec.ofNat 64 0) n.p.toNat := by
      rw [show g 80 + BitVec.ofNat 64 0 = g 80 from BitVec.add_zero _]
      exact lpar hna ho hx
    have := load_usize (o := 0) hb11 hu
    rw [this]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt n.p.isLt]
  have hcap : (g 97).toNat ≤ 2 ^ 15 := by
    have := (hvo n hn _ (List.mem_of_getElem? hmid.1)).2
    simpa using this
  -- the walk's writes, then the nodes
  have common : ∀ {Sy : SState} {lim : List (Nat × Nat × Nat)} {st1 : MachineState},
      Match ((E i).envAt r.k g st.data) Sy st1.data → EndW i Sy lim →
      SCtx rt r cj w ns n g st1.data ∧ (nL' i n g).At st1.data.dmem ∧ (nR' i n g).At st1.data.dmem := by
    intro Sy lim st1 hm hW
    have hW' := hW
    obtain ⟨hww, hlim, hlx, hlo, -⟩ := hW'
    have hs1 := hm.sameOutside_within hA.wf hww
    have hk1 := hm.kept_ro hA.wf
    have hlimC : ∀ a, InLim ((E i).envAt r.k g st.data) lim a →
        scratchRet r.m0 S a ∨ InRange (g 80) 368 a ∨ InRange (g 81) 368 a := by
      intro a ha
      rcases lim_cases hr hS hsA hA hlim ha with h | ⟨q, -, h1112, hle, hin⟩
      · exact .inl h
      · right
        obtain ⟨q1, q2, q3⟩ := q
        simp only at h1112 hle
        have hN := sctx_node hr hctx (nbase_mem h1112 g)
        dsimp only at hN
        obtain ⟨t, -, ht, rfl⟩ := inLim_node (hsA.base_nb h1112) hN.2.2.2.1 hin hle
        have hin' : InRange (nbase q1 g) 368 (nbase q1 g + BitVec.ofNat 64 t) :=
          Err.inRange_self hN.2.2.1 (by omega)
        rcases h1112 with rfl | rfl
        · exact .inl hin'
        · exact .inr hin'
    refine ⟨SCtx.frame hr hctx hs1 hk1 hm.df hlimC (fun _ _ => rfl), halves'_at ?_ ?_⟩
    · exact nT'_at hi h11 hh0 hna hm (hsA.base_nb hsxr) rfl hx hW fun t ht hnw =>
        walk_keep hr hS hsA hA hctx hlim hs1 hsxr hlx ht hnw
    · obtain ⟨-, hoa⟩ := halves_a hi h11 hh0 hna
      obtain ⟨-, -, -, -, hos, -⟩ := xHalf_facts hi h11 hh0 hna
      exact at_keep ho hos fun t ht => by
        rw [hoa]
        exact walk_keep hr hS hsA hA hctx hlim hs1 sor_facts.1 hlo ht (by rintro ⟨p, hp, -⟩; cases hp)
  refine At2.walk hr.1 hA hw ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hlf => ?_, fun st1 hlf => ?_, fun st1 hlf => ?_, trivial⟩
  · -- the niche: dead
    exfalso
    obtain ⟨-, hc, -⟩ := hlf
    have hc1 : c97.eval ((E i).envAt r.k g st.data) = true := hc.1
    have h97 : g 97 = BitVec.ofNat 64 18446744073709551615 := by
      have : CmpOp.apply .eq .W64 (g 97) (BitVec.ofNat 64 18446744073709551615) = true := hc1
      rw [Chunk.eq64] at this
      exact beq_iff_eq.mp this
    rw [h97] at hcap
    exact absurd hcap (by decide)
  · -- a new root
    obtain ⟨hm, hc, hpc⟩ := hlf
    have hc1 : cpar.eval ((E i).envAt r.k g st.data) = true := hc.1
    have hp0 : n.p = 0 := by
      have : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (((E i).envAt r.k g st.data).load 11 0 8)
          (((E i).envAt r.k g st.data).load 11 0 8)) (BitVec.ofNat 64 0) = true := hc1
      rw [Chunk.eq64, Chunk.and64, hpar] at this
      exact beq_iff_eq.mp this
    have hroot : n.a = g 69 := hl.top n hn hp0
    obtain ⟨rn, hrn, hrna, hrnh, -⟩ := hl.hroot
    have hnr : n = rn := List.inj_on_of_nodup_map hl.nodup hn hrn (hroot.trans hrna.symm)
    have hH : (g 70).toNat = 0 := by rw [← hrnh, ← hnr, hh0]
    obtain ⟨hctx1, hL, hR⟩ := common hm hW1
    obtain ⟨hPB, hLX, hent, hat', hLm, hRm, hne69, hmle, hmlt, hmL, hm15⟩ :=
      split_done hi hctx1 hmid hL hR
    have hg : ∀ j ∈ loopGhosts, gOf (σNR i) ((E i).envAt r.k g st.data) j = g j := fun j hj =>
      Coll.gOf_none (lookup_lt (k := 79) (by simp [σNR]) (loopGhosts_lt j hj))
    have e95 : gOf (σNR i) ((E i).envAt r.k g st.data) 95 = g 81 := by
      show ((E i).envAt r.k g st.data).base 12 + BitVec.ofInt 64 0 = g 81
      rw [Env.base_eq hsA.r12]; exact BitVec.add_zero _
    have e80 : gOf (σNR i) ((E i).envAt r.k g st.data) 80 = nbase (sxr i) g := by
      show ((E i).envAt r.k g st.data).base (sxr i) + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (hsA.base_nb hsxr)]; exact BitVec.add_zero _
    have hrt := hctx.1.1.2.2.2.2.2.2.2.2.2.2.2
    have hne := sctx_ne hctx
    have e11 : (NR.regions (gOf (σNR i) ((E i).envAt r.k g st.data)))[11]? = some (g 80, 368) := by
      rw [Cut.regions_get]
      show some (gOf (σNR i) ((E i).envAt r.k g st.data) 69, 368) = _
      rw [hg 69 (by decide), ← hroot, hna]
    have e12 : (NR.regions (gOf (σNR i) ((E i).envAt r.k g st.data)))[12]? = some (g 81, 368) := by
      rw [Cut.regions_get]
      show some (gOf (σNR i) ((E i).envAt r.k g st.data) 95, 368) = _
      rw [e95]
    refine .done _ (.inr ⟨_, hA.next (B := NR) hm hpc okN ?_ (fun q hq => by cases hq)
      (fun q hq => by cases hq) (fun a h => ?_) ?_⟩)
    · refine fresh_nb hr.2 hS hA hsA.base (p := 11) (Nat.le_refl _) (fun j hj => by
        interval_cases j <;> rfl) hrt (fun j hj x hx => ?_) (fun j1 j2 x1 x2 h1 h2 hne' hx1 hx2 => ?_)
        (fun j hj hj' => ?_) (hm.kept_ro hA.wf)
      · have hj' : j < 13 := regions_lt (B := NR.toCut) hx
        obtain rfl | rfl : j = 11 ∨ j = 12 := by omega
        · rw [e11, Option.some.injEq] at hx
          subst hx
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (sctx_W hctx _ List.mem_cons_self))
        · rw [e12, Option.some.injEq] at hx
          subst hx
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (sctx_W hctx _ (by simp)))
      · have hj1 : j1 < 13 := regions_lt (B := NR.toCut) hx1
        have hj2 : j2 < 13 := regions_lt (B := NR.toCut) hx2
        obtain rfl | rfl : j1 = 11 ∨ j1 = 12 := by omega
        all_goals obtain rfl | rfl : j2 = 11 ∨ j2 = 12 := by omega
        all_goals try exact absurd rfl hne'
        · rw [e11] at hx1; rw [e12] at hx2; cases hx1; cases hx2
          exact fun h => hne (congrArg Prod.fst h)
        · rw [e12] at hx1; rw [e11] at hx2; cases hx1; cases hx2
          exact fun h => hne (congrArg Prod.fst h).symm
      · have : NR.rs.length = 13 := rfl
        obtain rfl | rfl : j = 11 ∨ j = 12 := by omega
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · rcases h with h | h
      · obtain ⟨q, hq, hrest⟩ := h
        have hcq := List.all_eq_true.mp covN q hq
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcq
        rcases hcq with hcq | ⟨h1112, hle⟩
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl) (l := [q]) (by simp [hcq])
            ⟨q, List.mem_singleton_self _, hrest⟩)
        · obtain ⟨q1, q2, q3⟩ := q
          simp only at h1112 hle
          have hN := sctx_node hr hctx (nbase_mem h1112 g)
          dsimp only at hN
          obtain ⟨t, -, ht, rfl⟩ := inLim_node (hsA.base_nb h1112) hN.2.2.2.1
            ⟨_, List.mem_singleton_self _, hrest⟩ hle
          exact .inr (hN.2.2.2.2.1 t (by omega))
      · exact .inr h
    · obtain ⟨hxa, -, -, -, -, hxh⟩ := xHalf_facts hi h11 hh0 hna
      refine ⟨sNs i ns n g, nL' i n g, nR' i n g, nT' i n g, kv g, pbase_ghosts hg hPB,
        by rw [e95]; exact hLX, hent, hat', nT'_mem.elim (fun h => h ▸ hLm) (fun h => h ▸ hRm),
        by rw [e80]; exact hxa, ?_, hxh, hLm, ?_, ?_, ?_, hRm, by rw [e95, nR'_a], ?_, ?_,
        by rw [e95]; exact hne69, hmle, hmlt, hmL, hm15⟩
      · show (nT' i n g).vals[(BitVec.ofNat 64 (sidx i)).toNat]? = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (show sidx i ≤ 6 by omega)
          (by decide))]
        exact nT'_val hi h11 hh0 hna
      · show (nL' i n g).a = g 69
        rw [← hroot]; unfold nL'; cases sgt i <;> rfl
      · show (nL' i n g).h = (BitVec.ofNat 64 0).toNat
        unfold nL'; cases sgt i <;> simp [FNode.lHalf, FNode.insV, hh0]
      · show BitVec.ofNat 64 0 = g 70
        apply BitVec.eq_of_toNat_eq
        rw [hH]; rfl
      · show (nR' i n g).h = (BitVec.ofNat 64 0).toNat
        unfold nR'; cases sgt i <;> rfl
      · unfold nR'; cases sgt i <;> rfl
  · -- the climb
    obtain ⟨hm, hc, hpc⟩ := hlf
    have hc1 : cpar.eval ((E i).envAt r.k g st.data) = false := hc.1
    have hp0 : n.p ≠ 0 := by
      intro h0
      have : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (((E i).envAt r.k g st.data).load 11 0 8)
          (((E i).envAt r.k g st.data).load 11 0 8)) (BitVec.ofNat 64 0) = true := by
        rw [Chunk.eq64, Chunk.and64, hpar, h0]; rfl
      rw [show cpar.eval ((E i).envAt r.k g st.data) = CmpOp.apply .eq .W64
        (BinOp.apply .and .W64 (((E i).envAt r.k g st.data).load 11 0 8)
          (((E i).envAt r.k g st.data).load 11 0 8)) (BitVec.ofNat 64 0) from rfl, this] at hc1
      cases hc1
    obtain ⟨pm, hpm, hpma, hpmh, -⟩ := hl.up n hn hp0
    have hpsz : pm.size = 464 := by simp [FNode.size, hpmh]
    have hpF : (n.p, 464) ∈ flatBlocks ns := by
      have := node_mem_flat hpm; rwa [hpsz, hpma] at this
    have hH : 0 < (g 70).toNat := by have := h_le_root hl hpm; omega
    obtain ⟨hctx1, hL, hR⟩ := common hm hW2
    obtain ⟨hPB, hLX, hent, hat', hLm, hRm, hne69, hmle, hmlt, hmL, hm15⟩ :=
      split_done hi hctx1 hmid hL hR
    have hg : ∀ j ∈ loopGhosts, gOf (σCl i) ((E i).envAt r.k g st.data) j = g j := fun j hj =>
      Coll.gOf_none (lookup_lt (k := 79) (by simp [σCl]) (loopGhosts_lt j hj))
    have e95 : gOf (σCl i) ((E i).envAt r.k g st.data) 95 = g 81 := by
      show ((E i).envAt r.k g st.data).base 12 + BitVec.ofInt 64 0 = g 81
      rw [Env.base_eq hsA.r12]; exact BitVec.add_zero _
    have e80 : gOf (σCl i) ((E i).envAt r.k g st.data) 80 = nbase (sxr i) g := by
      show ((E i).envAt r.k g st.data).base (sxr i) + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (hsA.base_nb hsxr)]; exact BitVec.add_zero _
    have e89 : gOf (σCl i) ((E i).envAt r.k g st.data) 89 = n.p := hpar
    have e88 : gOf (σCl i) ((E i).envAt r.k g st.data) 88 = g 80 := by
      show ((E i).envAt r.k g st.data).base 11 + BitVec.ofInt 64 0 = g 80
      rw [Env.base_eq hsA.r11]; exact BitVec.add_zero _
    have hrt := hctx.1.1.2.2.2.2.2.2.2.2.2.2.2
    have hne := sctx_ne hctx
    have e11 : (Cl.regions (gOf (σCl i) ((E i).envAt r.k g st.data)))[11]? = some (g 80, 368) := by
      rw [Cut.regions_get]
      show some (gOf (σCl i) ((E i).envAt r.k g st.data) 88, 368) = _
      rw [e88]
    have e12 : (Cl.regions (gOf (σCl i) ((E i).envAt r.k g st.data)))[12]? = some (n.p, 464) := by
      rw [Cut.regions_get]
      show some (gOf (σCl i) ((E i).envAt r.k g st.data) 89, 464) = _
      rw [e89]
    have e13 : (Cl.regions (gOf (σCl i) ((E i).envAt r.k g st.data)))[13]? = some (g 81, 368) := by
      rw [Cut.regions_get]
      show some (gOf (σCl i) ((E i).envAt r.k g st.data) 95, 368) = _
      rw [e95]
    refine .done _ (.inl ⟨_, hA.next (B := Cl) hm hpc okC ?_ (fun q hq => by cases hq)
      (fun q hq => by cases hq) (fun a h => ?_) ?_⟩)
    · refine fresh_nb hr.2 hS hA hsA.base (p := 11) (Nat.le_refl _) (fun j hj => by
        interval_cases j <;> rfl) hrt (fun j hj x hx => ?_) (fun j1 j2 x1 x2 h1 h2 hne' hx1 hx2 => ?_)
        (fun j hj hj' => ?_) (hm.kept_ro hA.wf)
      · have hj' : j < 14 := regions_lt (B := Cl.toCut) hx
        obtain rfl | rfl | rfl : j = 11 ∨ j = 12 ∨ j = 13 := by omega
        · rw [e11, Option.some.injEq] at hx
          subst hx
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (sctx_W hctx _ List.mem_cons_self))
        · rw [e12, Option.some.injEq] at hx
          subst hx
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hpF))
        · rw [e13, Option.some.injEq] at hx
          subst hx
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (sctx_W hctx _ (by simp)))
      · have hj1 : j1 < 14 := regions_lt (B := Cl.toCut) hx1
        have hj2 : j2 < 14 := regions_lt (B := Cl.toCut) hx2
        obtain rfl | rfl | rfl : j1 = 11 ∨ j1 = 12 ∨ j1 = 13 := by omega
        all_goals obtain rfl | rfl | rfl : j2 = 11 ∨ j2 = 12 ∨ j2 = 13 := by omega
        all_goals try exact absurd rfl hne'
        all_goals first
          | (rw [e11] at hx1) | (rw [e12] at hx1) | (rw [e13] at hx1)
        all_goals first
          | (rw [e11] at hx2) | (rw [e12] at hx2) | (rw [e13] at hx2)
        all_goals cases hx1; cases hx2
        all_goals first
          | exact fun h => hne (congrArg Prod.fst h)
          | exact fun h => hne (congrArg Prod.fst h).symm
          | exact fun h => absurd (congrArg Prod.snd h) (by simp)
      · have : Cl.rs.length = 14 := rfl
        obtain rfl | rfl | rfl : j = 11 ∨ j = 12 ∨ j = 13 := by omega
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    · rcases h with h | h
      · obtain ⟨q, hq, hrest⟩ := h
        have hcq := List.all_eq_true.mp covC q hq
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcq
        rcases hcq with hcq | ⟨h1112, hle⟩
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl) (l := [q]) (by simp [hcq])
            ⟨q, List.mem_singleton_self _, hrest⟩)
        · obtain ⟨q1, q2, q3⟩ := q
          simp only at h1112 hle
          have hN := sctx_node hr hctx (nbase_mem h1112 g)
          dsimp only at hN
          obtain ⟨t, -, ht, rfl⟩ := inLim_node (hsA.base_nb h1112) hN.2.2.2.1
            ⟨_, List.mem_singleton_self _, hrest⟩ hle
          exact .inr (hN.2.2.2.2.1 t (by omega))
      · exact .inr h
    · obtain ⟨hxa, -, -, -, -, hxh⟩ := xHalf_facts hi h11 hh0 hna
      refine ⟨sNs i ns n g, nL' i n g, nR' i n g, nT' i n g, kv g, pbase_ghosts hg hPB,
        by rw [e95]; exact hLX, hent, hat', nT'_mem.elim (fun h => h ▸ hLm) (fun h => h ▸ hRm),
        by rw [e80]; exact hxa, ?_, hxh, hLm, ?_, ?_, ?_, by rw [e89]; exact hp0, ?_, hRm,
        by rw [e95, nR'_a], ?_, ?_, by rw [e95]; exact hne69, hmle, hmlt, hmL, hm15⟩
      · show (nT' i n g).vals[(BitVec.ofNat 64 (sidx i)).toNat]? = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (show sidx i ≤ 6 by omega)
          (by decide))]
        exact nT'_val hi h11 hh0 hna
      · rw [e88, ← hna]; unfold nL'; cases sgt i <;> rfl
      · show (nL' i n g).h = (BitVec.ofNat 64 0).toNat
        unfold nL'; cases sgt i <;> simp [FNode.lHalf, FNode.insV, hh0]
      · rw [e89]; unfold nL'; cases sgt i <;> rfl
      · show (BitVec.ofNat 64 0).toNat < (g 70).toNat
        exact hH
      · show (nR' i n g).h = (BitVec.ofNat 64 0).toNat
        unfold nR'; cases sgt i <;> rfl
      · unfold nR'; cases sgt i <;> rfl

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
