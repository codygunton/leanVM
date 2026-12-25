module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.CDesc

/-!
# `Program::new`'s collect: a descent's step, the lazy root's descent

- `desc_edge`: a leaf that loads a descent's node's first child (`368(node)`) and writes nothing,
  to a cut whose one region past the base is the child.
- `root_run`: from the lazy root's descent a step at a time (`rd`) or by eight (`rx 0`), the first
  leaf (`rt`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Bus.X64 (BTree.restBlocks BTree.Live BTree.Agree BTree.nodeBlocks BTree.NodeD
  BTree.frontEdge BTree.nodeD_succ BTree.nodeD_zero)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (c_zero c_lt8 c_and7 gOf_some gOf_none sb_not envAt_vars)
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run} {cj : Nat}

/-- **A descent's step**: from a cut whose region `11` is a descent's node at height `rr + 1`
(ghost `75`), a leaf that loads its first child into ghost `75` and writes nothing, to a cut whose
one region past the base is the child (`nB` bytes, within its block). -/
theorem desc_edge (hr : r.Ok rt S) (hS : fsz ≤ S) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At S A P g st) (hbA : BaseOk A = true) (hbB : BaseOk B = true)
    {t : PNode} {hh : Nat} {D : DataMem} {k : Nat} {F live : List HeapBlock}
    (hcs : CS rt r cj t hh D k F live g st.data) {nA : Nat}
    (hA11 : (A.regions g)[11]? = some (g 75, nA)) {tgt : BitVec 64 × Nat} {rr : Nat}
    (hND : BTree.NodeD (T := PNode) progGeom D (BTree.restBlocks progGeom t k) F tgt (rr + 1) (g 75))
    {Sl : SState} (hm : Match (A.envAt r.k g st.data) Sl st'.data)
    (hpc : st'.pc = Host.addrOf (r.k + B.i)) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ A B 11 Sl [] = true) (hσk : (σ.map (·.1)).all (26 ≤ ·) = true)
    (h75 : σ.lookup 75 = some (.load 11 368 8))
    (hcov : (A.dirty ++ []).all (covered σ [] A B) = true) (hww : writesWithin Sl [] = true)
    {nB : Nat} (hB : B.rs = baseRs ++ [(75, nB)]) (hborn : B.born = [11]) (hal : B.aliases = [])
    (hbd : B.bounds = []) (hnB : 0 < nB ∧ nB ≤ if rr = 0 then 368 else 464)
    (hP : CS rt r cj t hh D k F live (gOf σ (A.envAt r.k g st.data)) st'.data →
      BTree.NodeD (T := PNode) progGeom D (BTree.restBlocks progGeom t k) F tgt rr
        (gOf σ (A.envAt r.k g st.data) 75) →
      P' (gOf σ (A.envAt r.k g st.data)) st'.data)
    (hvg : ∀ j ∈ vecGhosts, σ.lookup j = none) :
    r.At S B P' (gOf σ (A.envAt r.k g st.data)) st' := by
  obtain ⟨hL, a', h368, hND', hL'⟩ := ProverAsm.Bus.X64.BTree.nodeD_succ hND
  have hld : (A.envAt r.k g st.data).load 11 368 8 = a' := by
    rw [cs_load hcs hL (A := A) (o := 368) (v := a'.toNat) hA11 (by simp only [progGeom]; omega) h368]
    simp
  have hg75 : gOf σ (A.envAt r.k g st.data) 75 = a' := by
    rw [gOf_some h75]; exact hld
  have hreg := one_reg (B := B) hB hborn (g' := gOf σ (A.envAt r.k g st.data)) (cs_nb hcs hL')
    hnB.1 (by simp only; exact hnB.2) hg75
  refine next_c hr hS hA hbA hbB hm hpc hok (keys_none hσk) (l1 := A.dirty ++ []) (l2 := [])
    (List.append_nil _).symm hcov rfl (cs_rt hcs) hreg.1 hreg.2.1 hreg.2.2
    (fun q hq => by rw [hal] at hq; cases hq) (fun q hq => by rw [hbd] at hq; cases hq)
    (hP (cs_none hr hS hA (rs_of_baseOk hbA 0 (by decide)) hcs hm hww
      fun j hj => gOf_none (hvg j hj)) (by rw [hg75]; exact hND'))

omit [Host] in
/-- The lazy root's descent by eight, a step's walk and checks. -/
theorem rx_walk : ∀ j < 7, ∃ Sy, run code jt cuts (rx j).i (rx j).S = some [⟨[], Sy, .at (rx (j + 1)).i⟩] ∧
    edgeOk2 [(75, e368 11)] (rx j) (rx (j + 1)) 11 Sy [] = true ∧ writesWithin Sy [] = true ∧
    ((rx j).dirty ++ []).all (covered [(75, e368 11)] [] (rx j) (rx (j + 1))) = true ∧
    BaseOk (rx j) = true ∧ (rx j).rs = baseRs ++ [(75, 376)] := by
  intro j hj
  interval_cases j
  · exact ⟨_, wrx_0, e_rx0, e_rx0w, by decide +kernel, by decide +kernel, rfl⟩
  · exact ⟨_, wrx_1, e_rx1, e_rx1w, by decide +kernel, by decide +kernel, rfl⟩
  · exact ⟨_, wrx_2, e_rx2, e_rx2w, by decide +kernel, by decide +kernel, rfl⟩
  · exact ⟨_, wrx_3, e_rx3, e_rx3w, by decide +kernel, by decide +kernel, rfl⟩
  · exact ⟨_, wrx_4, e_rx4, e_rx4w, by decide +kernel, by decide +kernel, rfl⟩
  · exact ⟨_, wrx_5, e_rx5, e_rx5w, by decide +kernel, by decide +kernel, rfl⟩
  · exact ⟨_, wrx_6, e_rx6, e_rx6w, by decide +kernel, by decide +kernel, rfl⟩

/-- **The descent by eight, a load in the middle**: `rx j` to `rx (j + 1)`, `j < 7`. -/
theorem rx_mid (hr : r.Ok rt S) (hS : fsz ≤ S) {j : Nat} (hj : j < 7) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S (rx j) (PRx rt r cj j) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', r.At S (rx (j + 1)) (PRx rt r cj (j + 1)) g' st' ∧
      g' 82 = g 82) st := by
  obtain ⟨Sy, hw, hok, hww, hcov, hbA, hrs⟩ := rx_walk j hj
  obtain ⟨t, hh, D, live, hcs, hd1, hdv, h8, hND⟩ := hA.p
  have hrr : (g 82).toNat - j = ((g 82).toNat - (j + 1)) + 1 := by omega
  rw [hrr] at hND
  have hg : ∀ q, q ≠ 75 → gOf [(75, e368 11)] ((rx j).envAt r.k g st.data) q = g q := fun q hq =>
    gOf_none (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hq])
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, ?_, hg 82 (by decide)⟩, trivial⟩
  have hbB : BaseOk (rx (j + 1)) = true := by
    have := rx_walk (j + 1)
    rcases Nat.lt_or_ge (j + 1) 7 with h | h
    · obtain ⟨_, _, _, _, _, hb, _⟩ := this h
      exact hb
    · obtain rfl : j = 6 := by omega
      decide +kernel
  refine desc_edge hr hS hA hbA hbB hcs (nA := 376) ?_ hND hm hpc hok (by decide) rfl hcov hww
    (nB := 376) (by simp only [rx, mk, baseRs]) rfl rfl rfl
    ⟨by decide, by simp only [show ¬(g 82).toNat - (j + 1) = 0 by omega, ↓reduceIte]; decide⟩ (fun hcs' hND' => ?_) (fun q hq => ?_)
  · rw [Cut.regions_get, hrs]; rfl
  · refine ⟨t, hh, D, live, hcs', ?_, by rw [hg 82 (by decide)]; exact hdv,
      by rw [hg 82 (by decide)]; exact h8, by rw [hg 82 (by decide)]; exact hND'⟩
    obtain ⟨h1, h2, h3⟩ := hd1
    exact ⟨h1, by rw [hg 74 (by decide)]; exact h2, by rw [hg 78 (by decide)]; exact h3⟩
  · simp only [List.lookup_cons, List.lookup_nil]
    have : (q == 75) = false := beq_eq_false_iff_ne.mpr (by revert q; decide)
    simp [this]

/-- `PRt` from a descent's node at height `0`. -/
theorem pRt_of {t : PNode} {hh : Nat} {D : DataMem} {live : List HeapBlock} {g : Nat → BitVec 64}
    {d : MachineData} (hcs : CS rt r cj t hh D 0 [] live g d) (hd1 : Hd1 t 0 g)
    (hND : BTree.NodeD (T := PNode) progGeom D (BTree.restBlocks progGeom t 0) [] (BTree.frontEdge t 0) 0
      (g 75)) : PRt rt r cj g d := by
  obtain ⟨h1, -⟩ := ProverAsm.Bus.X64.BTree.nodeD_zero hND
  exact ⟨t, hh, D, live, hcs, hd1, by rw [h1], by rw [h1]⟩

omit [Host] in
/-- `Hd1` for ghosts that keep `74` and `78`. -/
theorem hd1_keep {t : PNode} {k : Nat} {g g' : Nat → BitVec 64} (h : Hd1 t k g) (h74 : g' 74 = g 74)
    (h78 : g' 78 = g 78) : Hd1 t k g' :=
  ⟨h.1, by rw [h74]; exact h.2.1, by rw [h78]; exact h.2.2⟩

omit [Host] in
theorem vg_none {σ : List (Nat × Sym)} (h : (σ.map (·.1)).all (fun j => !vecGhosts.contains j) = true) :
    ∀ j ∈ vecGhosts, σ.lookup j = none := by
  intro j hj
  refine ProverAsm.Bus.X64.LayoutOf.DyingNext.lookup_none fun q hq he => ?_
  have := List.all_eq_true.mp h q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
  rw [he, show vecGhosts.contains j = true from List.contains_iff_mem.mpr hj] at this
  exact absurd this (by decide)

/-- **The lazy root's descent, a step at a time**: the next step, the first leaf, or the descent by
eight. -/
theorem rd_step (hr : r.Ok rt S) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S rd (PRd rt r cj) g st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', r.At S rd (PRd rt r cj) g' st' ∧
      (g' 82).toNat - (g' 83).toNat < (g 82).toNat - (g 83).toNat) ∨
      (∃ g', r.At S Coll.rt (PRt rt r cj) g' st') ∨ (∃ g', r.At S (rx 0) (PRx rt r cj 0) g' st')) st := by
  obtain ⟨t, hh, D, live, hcs, hd1, h70, hlt, h82, hND⟩ := hA.p
  have hle : (g 82).toNat ≤ hh := by rw [h82]; exact Nat.mod_le _ _
  have hrr : hh - (g 83).toNat = (hh - (g 83).toNat - 1) + 1 := by omega
  rw [hrr] at hND
  have h83 : (g 83).toNat + 1 < 2 ^ 64 := by have := (g 82).isLt; omega
  have hsucc := c_succ (env := rd.envAt r.k g st.data) 82 83 h83
  simp only [envAt_vars] at hsucc
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wRd ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · -- the next step
    simp only [CondsOk, AllOf, sb_not, hsucc] at hc
    have hne : (g 82).toNat ≠ (g 83).toNat + 1 := fun he => by simp [he] at hc
    have e83 : (gOf [(83, inc (.var 83)), (75, e368 11)] (rd.envAt r.k g st.data) 83).toNat =
        (g 83).toNat + 1 := by
      rw [gOf_some rfl]; exact inc_toNat h83
    have hk : ∀ q, q ≠ 83 → q ≠ 75 →
        gOf [(83, inc (.var 83)), (75, e368 11)] (rd.envAt r.k g st.data) q = g q := fun q h1 h2 =>
      gOf_none (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2])
    refine .done _ (.inl ⟨_, desc_edge (B := rd) (σ := [(83, inc (.var 83)), (75, e368 11)]) hr hS hA (by decide +kernel) (by decide +kernel) hcs (nA := 376)
      (by rw [Cut.regions_get]; rfl) hND hm hpc e_rd_rd (by decide) rfl cov_rd_rd ww_rd0 (nB := 376) (by decide +kernel) rfl rfl rfl
      ⟨by decide, by simp only [show ¬hh - (g 83).toNat - 1 = 0 by omega, ↓reduceIte]; decide⟩
      (fun hcs' hND' => ⟨t, hh, D, live, hcs', hd1_keep hd1 (hk 74 (by decide) (by decide))
        (hk 78 (by decide) (by decide)), by rw [hk 70 (by decide) (by decide)]; exact h70,
        by rw [e83, hk 82 (by decide) (by decide)]; omega, by rw [hk 82 (by decide) (by decide)]; exact h82,
        by rw [e83]; exact (show hh - ((g 83).toNat + 1) = hh - (g 83).toNat - 1 by omega) ▸ hND'⟩)
      (vg_none (by decide)), by rw [e83, hk 82 (by decide) (by decide)]; omega⟩)
  · -- the first leaf
    simp only [CondsOk, AllOf, sb_not, hsucc, c_lt8, envAt_vars, Sym.eval] at hc
    have h8 : (g 70).toNat < 8 := of_decide_eq_true hc.1
    have heq : (g 82).toNat = (g 83).toNat + 1 := of_decide_eq_true (bnf hc.2.1)
    have hr0 : hh - (g 83).toNat - 1 = 0 := by rw [h82, ← h70, Nat.mod_eq_of_lt h8] at heq; omega
    have hk : ∀ q, q ≠ 75 → gOf [(75, e368 11)] (rd.envAt r.k g st.data) q = g q := fun q h1 =>
      gOf_none (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h1])
    refine .done _ (.inr (.inl ⟨_, desc_edge (B := Coll.rt) (σ := [(75, e368 11)]) hr hS hA (by decide +kernel) (by decide +kernel) hcs
      (nA := 376) (by rw [Cut.regions_get]; rfl) hND hm hpc e_rd_rt (by decide) rfl cov_rd_rt ww_rd1 (nB := 368) (by decide +kernel) rfl rfl rfl
      ⟨by decide, by simp only [hr0, ↓reduceIte]; decide⟩
      (fun hcs' hND' => pRt_of hcs' (hd1_keep hd1 (hk 74 (by decide)) (hk 78 (by decide)))
        (hr0 ▸ hND')) (vg_none (by decide))⟩))
  · -- the descent by eight
    simp only [CondsOk, AllOf, sb_not, hsucc, c_lt8, envAt_vars, Sym.eval] at hc
    have h8 : ¬(g 70).toNat < 8 := of_decide_eq_false hc.1
    have heq : (g 82).toNat = (g 83).toNat + 1 := of_decide_eq_true (bnf hc.2.1)
    have e82 : (gOf [(82, .bin .sub .W64 (.var 70) (inc (.var 83))), (75, e368 11)]
        (rd.envAt r.k g st.data) 82).toNat = hh - ((g 83).toNat + 1) := by
      rw [gOf_some rfl]
      show (BinOp.apply .sub .W64 (g 70) (BinOp.apply .add .W64 (g 83) (BitVec.ofNat 64 1))).toNat = _
      rw [sub_toNat' (by rw [inc_toNat h83]; omega), inc_toNat h83, h70]
    have hk : ∀ q, q ≠ 82 → q ≠ 75 →
        gOf [(82, .bin .sub .W64 (.var 70) (inc (.var 83))), (75, e368 11)] (rd.envAt r.k g st.data) q =
          g q := fun q h1 h2 =>
      gOf_none (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2])
    have hm8 : hh % 8 = (g 83).toNat + 1 := by rw [← h82]; exact heq
    refine .done _ (.inr (.inr ⟨_, desc_edge (B := (rx 0)) (σ := [(82, .bin .sub .W64 (.var 70) (inc (.var 83))), (75, e368 11)]) hr hS hA (by decide +kernel) (by decide +kernel) hcs
      (nA := 376) (by rw [Cut.regions_get]; rfl) hND hm hpc e_rd_rx (by decide) rfl cov_rd_rx ww_rd1 (nB := 376) (by decide +kernel) rfl rfl rfl
      ⟨by decide, by simp only [show ¬hh - (g 83).toNat - 1 = 0 by omega, ↓reduceIte]; decide⟩
      (fun hcs' hND' => ⟨t, hh, D, live, hcs', hd1_keep hd1 (hk 74 (by decide) (by decide))
        (hk 78 (by decide) (by decide)), by rw [e82]; omega, by rw [e82]; omega,
        by rw [e82, Nat.sub_zero]; exact (show hh - (g 83).toNat - 1 = hh - ((g 83).toNat + 1) by omega) ▸ hND'⟩)
      (vg_none (by decide))⟩))

/-- **The descent by eight, its last load**: eight more, or the first leaf. -/
theorem rx7_step (hr : r.Ok rt S) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S (rx 7) (PRx rt r cj 7) g st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', r.At S (rx 0) (PRx rt r cj 0) g' st' ∧
      (g' 82).toNat < (g 82).toNat) ∨ (∃ g', r.At S Coll.rt (PRt rt r cj) g' st')) st := by
  obtain ⟨t, hh, D, live, hcs, hd1, hdv, h8, hND⟩ := hA.p
  have hrr : (g 82).toNat - 7 = ((g 82).toNat - 8) + 1 := by omega
  rw [hrr] at hND
  have hsub := c_sub8 (env := (rx 7).envAt r.k g st.data) 82 (by simpa using h8)
  simp only [envAt_vars] at hsub
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wRx7 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · simp only [CondsOk, AllOf, sb_not, hsub] at hc
    have hne : (g 82).toNat - 8 ≠ 0 := fun he => by simp [he] at hc
    have e82 : (gOf [(82, dec8 (.var 82)), (75, e368 11)] ((rx 7).envAt r.k g st.data) 82).toNat =
        (g 82).toNat - 8 := by
      rw [gOf_some rfl]; exact dec8_toNat h8
    have hk : ∀ q, q ≠ 82 → q ≠ 75 →
        gOf [(82, dec8 (.var 82)), (75, e368 11)] ((rx 7).envAt r.k g st.data) q = g q := fun q h1 h2 =>
      gOf_none (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2])
    refine .done _ (.inl ⟨_, desc_edge (B := (rx 0)) (σ := [(82, dec8 (.var 82)), (75, e368 11)]) hr hS hA (by decide +kernel) (by decide +kernel) hcs (nA := 376)
      (by rw [Cut.regions_get]; rfl) hND hm hpc e_rx7_rx (by decide) rfl cov_rx7_rx ww_rx7 (nB := 376) (by decide +kernel) rfl rfl rfl
      ⟨by decide, by simp only [hne, ↓reduceIte]; decide⟩
      (fun hcs' hND' => ⟨t, hh, D, live, hcs', hd1_keep hd1 (hk 74 (by decide) (by decide))
        (hk 78 (by decide) (by decide)), by rw [e82]; omega,
        by rw [e82]; omega, by rw [e82, Nat.sub_zero]; exact hND'⟩)
      (vg_none (by decide)), by rw [e82]; omega⟩)
  · simp only [CondsOk, AllOf, sb_not, hsub] at hc
    have h0 : (g 82).toNat - 8 = 0 := of_decide_eq_true (bnf hc.1)
    have hk : ∀ q, q ≠ 75 → gOf [(75, e368 11)] ((rx 7).envAt r.k g st.data) q = g q := fun q h1 =>
      gOf_none (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h1])
    refine .done _ (.inr ⟨_, desc_edge (B := Coll.rt) (σ := [(75, e368 11)]) hr hS hA (by decide +kernel) (by decide +kernel) hcs
      (nA := 376) (by rw [Cut.regions_get]; rfl) hND hm hpc e_rx7_rt (by decide) rfl cov_rx7_rt ww_rx7 (nB := 368) (by decide +kernel) rfl rfl rfl
      ⟨by decide, by simp only [h0, ↓reduceIte]; decide⟩
      (fun hcs' hND' => pRt_of hcs' (hd1_keep hd1 (hk 74 (by decide)) (hk 78 (by decide)))
        (h0 ▸ hND')) (vg_none (by decide))⟩)

/-- **The descent by eight, to the first leaf.** -/
theorem rx_run (hr : r.Ok rt S) (hS : fsz ≤ S) : ∀ n, ∀ g st, (g 82).toNat = n →
    r.At S (rx 0) (PRx rt r cj 0) g st →
    Eventually (step1 Host.exe) (fun st' => ∃ g', r.At S Coll.rt (PRt rt r cj) g' st') st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g st hn hA
    have key : ∀ m j, j + m = 7 → ∀ g1 st1, r.At S (rx j) (PRx rt r cj j) g1 st1 → g1 82 = g 82 →
        Eventually (step1 Host.exe) (fun st' => ∃ g', r.At S Coll.rt (PRt rt r cj) g' st') st1 := by
      intro m
      induction m with
      | zero =>
        intro j hj g1 st1 hA1 he
        obtain rfl : j = 7 := by omega
        refine Eventually.bind (rx7_step hr hS hA1) fun st2 h2 => ?_
        rcases h2 with ⟨g2, hA2, hlt⟩ | h
        · exact ih _ (by rw [he, hn] at hlt; exact hlt) g2 st2 rfl hA2
        · exact .done _ h
      | succ m ihm =>
        intro j hj g1 st1 hA1 he
        refine Eventually.bind (rx_mid hr hS (j := j) (by omega) hA1) fun st2 ⟨g2, hA2, he2⟩ => ?_
        exact ihm (j + 1) (by omega) g2 st2 hA2 (he2.trans he)
    exact key 7 0 rfl g st hA rfl

end
end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
