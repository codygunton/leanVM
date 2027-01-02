module

public import ProverX64V3Clmul.Whir.Project.Body.FinSum
import all ProverX64V3Clmul.Whir.Project.Body.FinWalks
import all ProverX64V3Clmul.Whir.Project.Body.FinChecks

/-!
# The closure of `Terms::project`: the last products of a claim, and all claims

- `tail`: the products after the eights, each reduced and added. `row_add`: the sum goes to the claim's entry of the row.
- `claim`, `claims`: one claim, and those of a pattern. `pats`: all patterns, from the first one to the ring.
-/

namespace ProverX64V3Clmul.Whir.Project.Body.Fin

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Model.Whir.StackOpen (Projection)

@[expose] public section

/-- The sum is known, and the claim's entry of the row is a region. -/
structure AtSuR [Kraken.Labels] (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (Q : Projection) (p i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  su : AtSu y t o b Q p i g d
  v177 : g 177 = b.r + BitVec.ofNat 64 (24 * clm y p i)

end

public section

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {Q : Projection} {p i j : Nat} {g : Nat → BitVec 64} {st : MachineState}

theorem off24 {E : Env} {n : Nat} (h : (E.vars 170).toNat = n) : o24.eval E = BitVec.ofNat 64 (24 * n) := by
  have e : nv E o24 = 24 * n := by unfold o24; num_simp; rw [h]; omega
  rw [nv_eval _ (by unfold o24; num_simp), e]

omit [Host] in
theorem w4468 : openOk c4468p c4468 [172, 173] [] = true ∧ openOk c4181p c4181 [177] [] = true := by decide +kernel

omit [Host] in
theorem part_succ {c n : Nat} : part y Q p c (n + 1) = part y Q p c n + cF y Q c n * cG y Q p c n := Finset.sum_range_succ _ _

/-- **A product after the eights.** -/
theorem tl_step (T : Tk x k kf ka kd y t o) (H : HAt x k c4468p (six y t b) (AtTl y t o b Q p i j) g st) :
    Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ (∃ g', HAt x k c4468p (six y t b) (AtTl y t o b Q p i (j + 1)) g' st') ∨ ∃ g', HAt x k c4181p (six y t b) (AtSu y t o b Q p i) g' st') st := by
  have A := H.p
  have S := Sh.of T A.cl.f.pj
  have hj := A.hj
  have hc := clm_lt T A.cl
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := nums_c T.nums S A.cl.hp hc A.lt
  obtain ⟨i1, w1⟩ := Tk.gamW T (i := gA y Q (clm y p i) + 8 * (nM y Q (clm y p i) / 8) + j) (n := 1) (by omega) (by decide)
  obtain ⟨i2, w2⟩ := dots A.cl.f (i := qA y t Q p (clm y p i) + 8 * (nM y Q (clm y p i) / 8) + j) (n := 1) (by omega) (by decide)
  have w1 : ∀ l < 3, W8 st.data.dmem (y.gp + BitVec.ofNat 64 (24 * (gA y Q (clm y p i) + 8 * (nM y Q (clm y p i) / 8) + j)) + BitVec.ofNat 64 (8 * l)) (limb (cF y Q (clm y p i) (8 * (nM y Q (clm y p i) / 8) + j)) l) := fun l hl ↦ by
    have := w1 0 (by decide) l hl; rw [Nat.add_zero, cF_get, Nat.mul_zero, Nat.zero_add] at this; exact Hp.readW H.hp T.ok i1 (by omega) this
  have w2 : ∀ l < 3, W8 st.data.dmem (b.q + BitVec.ofNat 64 (24 * (qA y t Q p (clm y p i) + 8 * (nM y Q (clm y p i) / 8) + j)) + BitVec.ofNat 64 (8 * l)) (limb (cG y Q p (clm y p i) (8 * (nM y Q (clm y p i) / 8) + j)) l) := fun l hl ↦ by
    have := w2 0 (by decide) l hl; rwa [Nat.add_zero, cG_get S, Nat.mul_zero, Nat.zero_add] at this
  obtain ⟨g1, H1⟩ := H.opens (B := c4468) (P' := AtTlR y t o b Q p i j) T.ok [172, 173] []
    (fun v ↦ if v = 172 then y.gp + BitVec.ofNat 64 (24 * (gA y Q (clm y p i) + 8 * (nM y Q (clm y p i) / 8) + j)) else b.q + BitVec.ofNat 64 (24 * (qA y t Q p (clm y p i) + 8 * (nM y Q (clm y p i) / 8) + j))) w4468.1
    (T.good (W := []) (rd := [(172, 24)]) (ow := [(173, 24)]) (al := [(.bin .add .W64 (.var 168) o24, 33, 0), (.bin .add .W64 (.var 169) o24, 34, 0)]) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
      fun g d _ A ↦ ⟨A.tl.cl.f.gh, fun q hq ↦ by obtain rfl := List.mem_singleton.mp hq; show In _ (g 172) 24; rw [A.v172]; exact i1,
        fun q hq ↦ by obtain rfl := List.mem_singleton.mp hq; show Bl _ (g 173) 24; rw [A.v173]; exact i2, List.pairwise_singleton _ _, fun q hq ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · refine ⟨(172, 24), rfl, by decide, ?_⟩
            show BinOp.apply .add .W64 (g 168) (o24.eval _) = g 172 + 0#64
            rw [add64, off24 A.tl.v170, A.v172, A.tl.v168, shift_add, BitVec.add_zero, ← Nat.mul_add]
          · refine ⟨(173, 24), rfl, by decide, ?_⟩
            show BinOp.apply .add .W64 (g 169) (o24.eval _) = g 173 + 0#64
            rw [add64, off24 A.tl.v170, A.v173, A.tl.v169, shift_add, BitVec.add_zero, ← Nat.mul_add]⟩)
    (fun g' hg ↦ by
      have k0 : ∀ v, v ≠ 172 → v ≠ 173 → g' v = g v := fun v h1 h2 ↦ by rw [hg, ite_eq_right (by simp [h1, h2])]
      exact ⟨⟨A.cl.to (fun v hv ↦ k0 v (by rintro rfl; revert hv; decide) (by rintro rfl; revert hv; decide)) ⟨fun v h1 h2 ↦ (k0 v (by omega) (by omega)).trans (A.cl.f.gh v h1 h2), A.cl.f.pj, A.cl.f.sz, A.cl.f.row⟩,
        by rw [k0 _ (by decide) (by decide)]; exact A.v96, A.lt, by rw [k0 _ (by decide) (by decide)]; exact A.v168, by rw [k0 _ (by decide) (by decide)]; exact A.v169, hj,
        by rw [k0 _ (by decide) (by decide)]; exact A.v170, by rw [k0 _ (by decide) (by decide)]; exact A.v171, fun l hl ↦ by rw [k0 _ (by omega) (by omega)]; exact A.sum l hl⟩,
        by rw [hg]; simp, by rw [hg]; simp⟩)
    (fun _ _ _ _ h ↦ absurd h List.not_mem_nil)
  have B := H1.p
  have A1 := B.tl
  have v170 := A1.v170
  have v171 := A1.v171
  have la : ∀ l < 3, (ga l).eval (c4468.envAt k g1 st.data) = limb (cF y Q (clm y p i) (8 * (nM y Q (clm y p i) / 8) + j)) l := fun l hl ↦ load8 ((rs_base (p := (172, 24)) rfl).trans B.v172) (w1 l hl)
  have lq : ∀ l < 3, (qa l).eval (c4468.envAt k g1 st.data) = limb (cG y Q p (clm y p i) (8 * (nM y Q (clm y p i) / 8) + j)) l := fun l hl ↦ load8 ((rs_base (p := (173, 24)) rfl).trans B.v173) (w2 l hl)
  have hsum : ∀ l < 3, (sv (sumS E4468.S0) (174 + l)).eval (c4468.envAt k g1 st.data) = limb (part y Q p (clm y p i) (8 * (nM y Q (clm y p i) / 8) + (j + 1))) l := fun l hl ↦ by
    rw [← Nat.add_assoc, part_succ, limb_add, ← A1.sum l hl]
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
    · show (lane E4468.S0 .mm2 0).eval _ = _
      rw [← nrm_eval 9, acS_eval _ _ _ (s4468 0 (by decide)), redS_eval la lq (by decide)]; rfl
    · show (lane E4468.S0 .mm2 1).eval _ = _
      rw [← nrm_eval 9, acS_eval _ _ _ (s4468 1 (by decide)), redS_eval la lq (by decide)]; rfl
    · show (rv E4468.S0 .rbp).eval _ = _
      rw [acEq_eval _ _ _ s4468b.1]
      show BinOp.apply .xor .W64 _ (Sym.eval _ (redG _ _ _)) = _
      rw [xor64, redG_eval (shN_eval _), acEq_eval _ _ _ s4468b.2, net_red la lq (by decide)]; rfl
  have cnd : ∀ v, (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.var 171) (.lit 1)) (.lit 0))).eval (c4468.envAt k g1 st.data) = v → (v = false ↔ j + 1 = nM y Q (clm y p i) % 8) := fun v h ↦ by
    have hok : okB (c4468.envAt k g1 st.data) (.not (.cmp .eq .W64 (.bin .sub .W64 (.var 171) (.lit 1)) (.lit 0))) := by num_simp; omega
    cases v with
    | true => have c := condT h hok; num_at c; exact ⟨fun h ↦ (by cases h), fun _ ↦ absurd ‹_› (by omega)⟩
    | false => have c := condF h hok; num_at c; exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
  have k4 := v4429.2.2.2.2.2.2.2.1
  have k5 := v4429.2.2.2.2.2.2.2.2
  have sub : ∀ v ∈ [93, 94, 195, 196, 201, 95, 200], v ∈ [93, 94, 195, 196, 201, 95, 200, 96, 168, 169] := by decide
  refine H1.walk T.ok T.pc E4468 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have c := mt (cnd _ hl.2.1.1).2 (by decide)
    refine .done _ (.inl ⟨_, H1.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.cl.f.gh) T.F hl g4468 fun _ hs ↦
      ⟨A1.cl.to (fun v hv ↦ keepsG_out k4 (.inr (sub v hv))) (A1.cl.f.calm (keep_lo k4) hs), by rw [keepsG_out k4 (.inr (by simp))]; exact A1.v96, A.lt, by rw [keepsG_out k4 (.inr (by simp))]; exact A1.v168,
        by rw [keepsG_out k4 (.inr (by simp))]; exact A1.v169, by omega, ?_, ?_, fun l hl' ↦ ?_⟩⟩)
    · show (BinOp.apply .add .W64 (g1 170) (BitVec.ofNat 64 1)).toNat = _
      rw [add64, BitVec.toNat_add, v170, BitVec.toNat_ofNat]; omega
    · show (Sym.eval _ (.bin .sub .W64 (.var 171) (.lit 1))).toNat = _
      rw [nv_eval _ (by num_simp; omega)]; num_simp; rw [v171, BitVec.toNat_ofNat]; omega
    · rw [← hsum l hl']
      have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      rcases this with rfl | rfl | rfl <;> rfl
  · have c := (cnd _ hl.2.1.1).1 rfl
    refine .done _ (.inr ⟨_, H1.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.cl.f.gh) T.F hl g4468e fun _ hs ↦
      ⟨A1.cl.to (fun v hv ↦ keepsG_out k5 (.inr (sub v hv))) (A1.cl.f.calm (keep_lo k5) hs), by rw [keepsG_out k5 (.inr (by simp))]; exact A1.v96, A.lt, fun l hl' ↦ ?_⟩⟩)
    have h := hsum l hl'
    rw [c, show 8 * (nM y Q (clm y p i) / 8) + nM y Q (clm y p i) % 8 = nM y Q (clm y p i) by omega, part_all] at h
    exact h

/-- **All products after the eights.** -/
theorem tail (T : Tk x k kf ka kd y t o) : ∀ r j g st, r + j = nM y Q (clm y p i) % 8 → HAt x k c4468p (six y t b) (AtTl y t o b Q p i j) g st →
    Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c4181p (six y t b) (AtSu y t o b Q p i) g' st') st
  | 0, _, _, _, hr, H => absurd H.p.hj (by omega)
  | r + 1, j, _, _, hr, H => (tl_step T H).bindR fun st2 h2 ↦ by
    rcases h2 with ⟨g2, H2⟩ | h2
    · exact tail T r (j + 1) g2 st2 (by omega) H2
    · exact .done _ h2

/-! ## The sum goes to the row -/

omit [Host] in
theorem s4181 : wal E4181.S0 33 = true ∧ (∀ l < 3, wok E4181.S0 33 (8 * l) = true) ∧ (∀ l < 3, acEq 1 (wat E4181.S0 33 (8 * l)) (xo (.load 33 (8 * l) 8) (.var (174 + l))) = true) := by decide +kernel

/-- **The sum goes to the claim's entry of the row.** -/
theorem row_add (T : Tk x k kf ka kd y t o) (H : HAt x k c4181p (six y t b) (AtSu y t o b Q p i) g st) :
    Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c4189 (six y t b) (AtCl y t o b Q p i (rowC y Q p (i + 1))) g' st') st := by
  have A := H.p
  have n := T.nums
  have S := Sh.of T A.cl.f.pj
  have hc := clm_lt T A.cl
  have n5 := n.nT; have n4 := n.rg
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := nums_c n S A.cl.hp hc A.lt
  have hbl : Bl (six y t b) (b.r + BitVec.ofNat 64 (24 * clm y p i)) 24 := Bl.part mem_r (by show _ ≤ 24 * y.nT; omega) (by decide)
  have nw := (Bl.byte H.hp hbl).1
  obtain ⟨g1, H1⟩ := H.opens (B := c4181) (P' := AtSuR y t o b Q p i) T.ok [177] [] (fun _ ↦ b.r + BitVec.ofNat 64 (24 * clm y p i)) w4468.2
    (T.good (W := []) (rd := []) (ow := [(177, 24)]) (al := [(rowA, 33, 0)]) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
      fun g d _ A ↦ ⟨A.su.cl.f.gh, by simp, fun q hq ↦ by obtain rfl := List.mem_singleton.mp hq; show Bl _ (g 177) 24; rw [A.v177]; exact hbl, List.pairwise_singleton _ _, fun q hq ↦ by
          obtain rfl := List.mem_singleton.mp hq
          refine ⟨(177, 24), rfl, by decide, ?_⟩
          show BinOp.apply .add .W64 (g 75) (Sym.eval _ (.bin .mul .W64 _ _)) = g 177 + 0#64
          have v96 : (g 96).toNat = clm y p i := by rw [A.su.v96]; exact ChunkWalk.toNat_ofNat_of (by omega)
          rw [add64, nv_eval _ (by num_simp), A.v177, A.su.cl.f.gh 75 (by decide) (by decide), BitVec.add_zero]; num_simp
          rw [v96]
          show b.r + _ = _
          congr 2; omega⟩)
    (fun g' hg ↦ by
      have k0 : ∀ v, v ≠ 177 → g' v = g v := fun v h1 ↦ by rw [hg, ite_eq_right (by simp [h1])]
      exact ⟨⟨A.cl.to (fun v hv ↦ k0 v (by rintro rfl; revert hv; decide)) ⟨fun v h1 h2 ↦ (k0 v (by omega)).trans (A.cl.f.gh v h1 h2), A.cl.f.pj, A.cl.f.sz, A.cl.f.row⟩,
        by rw [k0 _ (by decide)]; exact A.v96, A.lt, fun l hl ↦ by rw [k0 _ (by omega)]; exact A.sum l hl⟩, by rw [hg]; simp⟩)
    (fun _ _ _ _ h ↦ absurd h List.not_mem_nil)
  have B := H1.p
  have A1 := B.su
  have hb := env_reg (k := k) (d := st.data) (A := c4181) (r := 33) (p := (177, 24)) rfl B.v177
  have hs1 := claimStep_eq (y := y) (Q := Q) (p := p) (c := clm y p i) (rowC y Q p i) (by rw [S.gam]; exact Nat.mul_le_mul_right _ hc)
    (by rw [S.start, S.len]; show _ ≤ nB y; have := n.lohi; have := n.hiB; unfold Body.len; omega) (by rw [S.qs, S.len]; exact Nat.mul_le_mul_right _ A.cl.hp)
  rw [ite_eq_left A.lt, ← show rowC y Q p (i + 1) = claimStep y Q p (rowC y Q p i) (clm y p i) from rowC_succ A.cl.hi] at hs1
  have hz := rowC_size (y := y) (Q := Q) p i
  refine H1.walk T.ok T.pc E4181 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ⟨_, H1.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.f.gh) T.F hl g4181 fun _ hs ↦
    A1.cl.to (fun _ _ ↦ rfl) (A1.cl.f.wr H1.hp (fun _ _ _ ↦ rfl) hs (s := clm y p i) (c := 1) (by omega) (by decide) (fun q hq ↦ lim_one (p := (177, 24)) rfl B.v177 nw hq) ?_ (fun j hj ↦ ?_) fun j hj l hl' ↦ ?_)⟩, trivial⟩
  · rw [hs1]; simp
  · rw [hs1, ProverAsm.Model.Whir.StackOpen.getD_modify', ite_eq_right (by omega)]
  · obtain rfl : j = 0 := by omega
    have hw := wrote8 hl.1 hb (o := 8 * l) (by show 8 * l + 8 ≤ 24; omega) (by omega) s4181.1 (s4181.2.1 l hl')
    rw [Nat.mul_zero, Nat.zero_add]
    show W8 _ _ (limb ((rowC y Q p (i + 1)).getD (clm y p i + 0) 0) l)
    rw [hs1, ProverAsm.Model.Whir.StackOpen.getD_modify', ite_eq_left ⟨by omega, by rw [hz]; omega⟩, limb_add]
    rw [acEq_eval _ _ _ (s4181.2.2 l hl')] at hw
    have ld : (Sym.load 33 (8 * l) 8).eval (c4181.envAt k g1 st.data) = limb ((rowC y Q p i).getD (clm y p i) 0) l := load8 ((rs_base (p := (177, 24)) rfl).trans B.v177) (by
      have := A1.cl.f.row (clm y p i) (by omega) l hl'; rwa [← shift_add] at this)
    have e : (xo (.load 33 (8 * l) 8) (.var (174 + l))).eval (c4181.envAt k g1 st.data) = limb ((rowC y Q p i).getD (clm y p i) 0) l ^^^ limb (cSum y Q p (clm y p i)) l := by
      show BinOp.apply .xor .W64 _ (g1 (174 + l)) = _
      rw [xor64, ld, A1.sum l hl']
    rw [e] at hw; exact hw

/-! ## The claims -/

/-- **One claim.** -/
theorem claim (T : Tk x k kf ka kd y t o) (H : HAt x k c4193p (six y t b) (AtCl y t o b Q p i (rowC y Q p i)) g st) :
    Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c4189 (six y t b) (AtCl y t o b Q p i (rowC y Q p (i + 1))) g' st') st := by
  have red : ∀ g st, HAt x k c4429 (six y t b) (AtDn y t o b Q p i (8 * (nM y Q (clm y p i) / 8))) g st →
      Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c4189 (six y t b) (AtCl y t o b Q p i (rowC y Q p (i + 1))) g' st') st := fun g st H ↦ (reduce T H).bindR fun st2 h2 ↦ by
    rcases h2 with ⟨g2, H2⟩ | ⟨g2, H2⟩
    · exact row_add T H2
    · exact (tail T _ 0 g2 st2 (Nat.add_zero _) H2).bindR fun st3 ⟨g3, H3⟩ ↦ row_add T H3
  obtain ⟨g1, H1⟩ := cl_open T H
  refine (cl_walk T H1).bindR fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨hz, g2, H2⟩ | ⟨g2, H2⟩
  · exact .done _ h2
  · refine red g2 st2 ?_
    rw [hz]; exact H2
  · exact (eights T _ 0 g2 st2 (Nat.add_zero _) H2).bindR fun st3 ⟨g3, H3⟩ ↦ red g3 st3 H3

/-- **The claims of a pattern.** -/
theorem claims (T : Tk x k kf ka kd y t o) : ∀ r i g st, r + i = (y.pat p).claims.length → HAt x k c4193p (six y t b) (AtCl y t o b Q p i (rowC y Q p i)) g st →
    Eventually (x.c.tr (six y t b ++ x.old)) (Next x k y t o b Q p) st
  | 0, _, _, _, hr, H => absurd H.p.hi (by omega)
  | r + 1, i, _, _, hr, H => (claim T H).bindR fun st2 ⟨g2, H2⟩ ↦ (cl_next T H2).bindR fun st3 h3 ↦ by
    rcases h3 with h3 | ⟨g3, H3⟩
    · exact .done _ h3
    · exact claims T r (i + 1) g3 st3 (by omega) H3

/-- **All patterns.** -/
theorem pats (T : Tk x k kf ka kd y t o) : ∀ r p g st, r + p = y.P → HAt x k c4163p (six y t b) (AtPat y t o b Q p) g st →
    Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c4528 (six y t b) (AtF y t o b Q (rowP y Q y.P)) g' st') st
  | 0, _, _, _, hr, H => absurd H.p.hp (by omega)
  | r + 1, p, _, st, hr, H => by
    obtain ⟨g1, H1⟩ := pat_open T H
    have next : ∀ st', Next x k y t o b Q p st' → Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c4528 (six y t b) (AtF y t o b Q (rowP y Q y.P)) g' st') st' := fun st' h ↦ by
      rcases h with ⟨g2, H2⟩ | ⟨-, h⟩
      · exact pats T r (p + 1) g2 st' (by omega) H2
      · exact .done _ h
    refine (pat_step T H1).bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | ⟨g2, H2⟩
    · exact next st2 h2
    · exact (claims T _ 0 g2 st2 (Nat.add_zero _) H2).bindR next

end

end ProverX64V3Clmul.Whir.Project.Body.Fin

#guard_axioms ProverX64V3Clmul.Whir.Project.Body.Fin.pats
