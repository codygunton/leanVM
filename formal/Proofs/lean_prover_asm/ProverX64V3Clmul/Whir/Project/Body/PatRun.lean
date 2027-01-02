module

public import ProverX64V3Clmul.Whir.Project.Body.PatDot
import all ProverX64V3Clmul.Whir.Project.Body.PatBlock
import all ProverX64V3Clmul.Whir.Project.Body.PatChecks
import all ProverX64V3Clmul.Whir.Project.Body.PatWalks

/-!
# The closure of `Terms::project`: a sweep's pass over the patterns

`act_run`: a block past its repeat tag. `block_run`: a pattern at one block, the model's `patStep`. `patterns`: the whole pass, `Patterns`.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Model.Whir.StackOpen (Projection lowDot)
open ProverAsm.Field.Lanes (red pl ph)

public section

theorem setD_same {P : Projection} {p : Nat} {e : E} (h : P.dots.getD p none = some e) : setD p e P = P := by
  have hp : p < P.dots.size := by
    by_contra hn
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at h; cases h
  have e1 : P.dots.setIfInBounds p (some e) = P.dots := by
    refine Array.ext (by simp) fun i h1 h2 ↦ ?_
    rw [Array.getElem_setIfInBounds]
    split
    · rename_i hi; subst hi; rw [← h, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hp]; rfl
    · rfl
  show { P with dots := P.dots.setIfInBounds p (some e) } = P
  rw [e1]

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {s p h : Nat} {P : Projection} {g : Nat → BitVec 64} {st : MachineState}

/-- **A block past its repeat tag**: an active one takes the pending dot, or its own. -/
theorem act_run (T : Tk x k kf ka kd y t o) (n : Nums y t) (H : HAt x k c3416 (five y t b) (AtV y t o b s p h P) g st) :
    Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c3404 (five y t b) (AtB y t o b s p h
      (if (y.pat p).active.getD (P.start + h) false then setQ' (p * P.len + h) (dotOf y t p h P) (setD p (dotOf y t p h P) P) else P)) g' st') st := by
  have A := H.p.at_
  have V := A.rg.gh.nv n
  have hp := A.hp
  have hw := sw_num A.rg.lt
  have hh := A.hi
  have hhl : h < Body.len y t := by omega
  have hl2 := n.hiB
  have hhn : h + Body.lo y t < nB y := by unfold Body.len at hhl; omega
  have hst := n.st
  have hln := n.lnB
  have v118 := A.v118
  have v62 := V.v62
  have v27 := V.v27
  have v69 := V.v69
  have hB : nB y < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ n.P0) n.PB
  have t1 := tag_eq (env := c3416.envAt k g st.data) (r := 35) (B := (y.pat p).active.getD (P.start + h) false) ((rs_base (p := (107, 1)) rfl).trans H.p.v107) (by
    have hr := T.acsIn hp hhn
    rw [show (c3416.envAt k g st.data).mem0 = st.data.dmem from rfl, H.hp.read T.ok (by have := hr.1.2.2 0 (by decide); rwa [show y.acs p + BitVec.ofNat 64 (h + Body.lo y t) + BitVec.ofNat 64 0 = y.acs p + BitVec.ofNat 64 (h + Body.lo y t) from BitVec.add_zero _] at this),
      A.rg.pj.start, Nat.add_comm (Body.lo y t)]
    exact hr.2)
  have t2 := tag_eq (env := c3416.envAt k g st.data) (r := 36) (B := (P.dots.getD p none).isSome) ((rs_base (p := (120, 32)) rfl).trans A.v120) (tag_w (A.rg.pj.dt p hp))
  refine H.walkJ T.ok T.pc P3416 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have c := condT hl.2.1.1 (by num_simp; omega)
    num_at c
    omega
  · have c : _ = true := hl.2.1.1
    rw [SBool.eval, t1.2] at c
    rw [ite_eq_right (by simpa using c)]
    exact .done _ ⟨_, H.to T.ok (good3404 T) T.F hl q3416n fun hp' hs ↦ A.to (fun _ _ ↦ rfl) (A.rg.pj.same hs fun q hq ↦ absurd hq lim_none)⟩
  · have c : _ = true := hl.2.1.1
    have c' : _ = false := hl.2.1.2.1
    rw [SBool.eval, t2.1] at c
    rw [SBool.eval, t1.2] at c'
    rw [ite_eq_left (by simpa using c')]
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (by simpa using c : (P.dots.getD p none).isSome = true)
    have e1 : dotOf y t p h P = e := by unfold dotOf; rw [he]; rfl
    rw [e1, setD_same he]
    exact store_run T n (H.to T.ok (good3536 T n) T.F hl q3416s fun hp' hs ↦ ⟨A.to (fun _ hj ↦ keeps_out k3456.2.2.2.1 hj) (A.rg.pj.same hs fun q hq ↦ absurd hq lim_none), he,
      el_q n (A.rg.gh 70 (by decide) (by decide)) A.v118 A.v121 hp hhl rfl⟩)
  · have c := condT hl.2.1.1 (by num_simp; omega)
    num_at c
    omega
  · have c' := condF hl.2.1.2.1 (by num_simp; omega)
    num_at c'
    have c := condT hl.2.1.1 (by num_simp; omega)
    num_at c
    omega
  · have c : _ = false := hl.2.1.2.2.1
    have c' : _ = false := hl.2.1.2.2.2.1
    rw [SBool.eval, t2.1] at c
    rw [SBool.eval, t1.2] at c'
    rw [ite_eq_left (by simpa using c')]
    have he : P.dots.getD p none = none := by simpa using c
    have e1 : dotOf y t p h P = lowDot (y.pat p).low (bk y t h) := by unfold dotOf; rw [he]; rfl
    rw [e1]
    have w10e : w10.eval (c3416.envAt k g st.data) = bA y t h := by
      show BinOp.apply .add .W64 (g 76) (Sym.eval (c3416.envAt k g st.data) (.bin .mul .W64 (.bin .shl .W64 (.var 118) (.lit 10)) (.lit 8))) = _
      rw [nv_eval _ (by num_simp), add64, A.rg.gh 76 (by decide) (by decide)]
      num_simp
      rw [v118]
      unfold bA
      show y.sp + BitVec.ofNat 64 (8 * w1 y t) + _ = _
      rw [shift_add]; congr 2; omega
    have H2 := H.to (P' := AtD y t o b s p h P 0) T.ok (good3456 T n) T.F hl q3416d fun hp' hs ↦ ⟨A.to (fun _ hj ↦ keeps_out k3456.2.2.1 hj) (A.rg.pj.same hs fun q hq ↦ absurd hq lim_none), by decide, by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 160) (g 124) = _
        rw [add64, H.p.v124, BitVec.add_comm], w10e, rfl, rfl, by
        show g 124 = _; rw [H.p.v124]; exact (BitVec.add_zero _).symm, by
        show w10.eval _ = _; rw [w10e]; exact (BitVec.add_zero _).symm, fun l hl' ↦ by
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> exact ⟨BitVec.xor_self (x := 0#64), BitVec.xor_self (x := 0#64)⟩⟩
    refine (dot_loop T n 127 0 _ _ rfl H2).bindR fun st2 ⟨g2, H3⟩ ↦ (dot_done T n H3).bindR fun st3 ⟨g3, H4⟩ ↦ ?_
    exact store_run T n H4

/-- **A pattern at one block** is the model's step. -/
theorem block_run (T : Tk x k kf ka kd y t o) (n : Nums y t) (H : HAt x k c3408 (five y t b) (AtB y t o b s p h P) g st) :
    Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c3404 (five y t b) (AtB y t o b s p h (Projection.patStep y.T (words y t) (rep y t) (y.pat p) p P h)) g' st') st := by
  refine (drop_run T n H).bindR fun st2 ⟨g2, H2⟩ ↦ ?_
  obtain ⟨g3, H3⟩ := to_V T n H2
  have e : (drop y t p h P).start = P.start ∧ (drop y t p h P).len = P.len := by unfold drop; split <;> exact ⟨rfl, rfl⟩
  rw [patStep_drop, ← e.1, ← e.2]
  exact act_run T n H3

/-- The end of the pass. -/
abbrev PatEnd (x : Fx) (k : Nat) (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (s : Nat) (st' : MachineState) : Prop :=
  ∃ g', HAt x k c3546 (five y t b) (AtRg y t o b s (prM y t s)) g' st'

theorem good3389 (T : Tk x k kf ka kd y t o) : Good x k c3389 (five y t b) (AtPt y t o b s p) := good0 T ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun _ _ h ↦ h.rg.gh
theorem good3546 (T : Tk x k kf ka kd y t o) : Good x k c3546 (five y t b) (AtRg y t o b s P) := good0 T ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun _ _ h ↦ h.gh
theorem good3408 (T : Tk x k kf ka kd y t o) : Good x k c3408 (five y t b) (AtB y t o b s p h P) := goodB T ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl

/-- **A pattern's first block.** -/
theorem pat_first (T : Tk x k kf ka kd y t o) (n : Nums y t) (H : HAt x k c3389 (five y t b) (AtPt y t o b s p) g st) :
    Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c3408 (five y t b) (AtB y t o b s p (sLo s) (PB y t s p (sLo s))) g' st') st := by
  have D := H.p
  have V := D.rg.gh.nv n
  have hp := D.hp
  have hw := sw_num D.rg.lt
  have v116 := D.v116
  have v64 := V.v64
  have hb := n.PB
  have hl := n.hiB
  have hP : y.P ≤ nB y * y.P := Nat.le_mul_of_pos_left _ (by have := n.nRl; have := n.nR0; omega)
  have hPl : y.P * Body.len y t ≤ nB y * y.P := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by unfold Body.len; omega)
  have hq := q_lt (y := y) (t := t) (h := 0) hp (by omega)
  have sh : shl5.eval (c3389.envAt k g st.data) = BitVec.ofNat 64 (32 * p) := by
    unfold shl5; rw [nv_eval _ (by num_simp)]; num_simp; rw [v116, Nat.mul_comm]
  refine H.walkJ T.ok T.pc P3389 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ⟨_, H.to T.ok (good3408 T) T.F hl q3389 fun hp' hs ↦
    ⟨D.rg.to (fun j hj ↦ gOf_out fun q hq ↦ ?_) ?_, hp, Nat.le_refl _, hw.1, ?_, ?_, D.rg.v115, ?_, ?_, ?_⟩⟩, trivial⟩
  · simp only [p3389, List.mem_cons, List.not_mem_nil, or_false] at hq hj
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  · rw [PB_zero]; exact D.rg.pj.same hs fun q hq ↦ absurd hq lim_none
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 (shl5.eval (c3389.envAt k g st.data)) (g 72)) = _
    rw [sh, add64, add64, D.rg.gh 72 (by decide) (by decide), BitVec.add_comm _ (G y t o b 72), BitVec.add_comm, shift_add]; rfl
  · show (BinOp.apply .add .W64 (g 116) (BitVec.ofNat 64 1)).toNat = _
    rw [add64, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · show BinOp.apply .add .W64 (g 34) (Sym.eval (c3389.envAt k g st.data) (.bin .mul .W64 (.var 116) (.lit 120))) = _
    rw [nv_eval _ (by num_simp), add64, D.rg.gh 34 (by decide) (by decide)]; num_simp; rw [v116, Nat.mul_comm]; rfl
  · show BinOp.apply .add .W64 (g 72) (shl5.eval (c3389.envAt k g st.data)) = _
    rw [sh, add64, D.rg.gh 72 (by decide) (by decide)]; rfl
  · show (Sym.eval (c3389.envAt k g st.data) (.bin .mul .W64 (.var 116) (.var 64))).toNat = _
    rw [nv_eval _ (by num_simp)]; num_simp; rw [v116, v64, BitVec.toNat_ofNat]; omega

/-- **The next block** of the same pattern. -/
theorem next_block (T : Tk x k kf ka kd y t o) (n : Nums y t) {u : Nat} (hu : h + (u + 1) + 1 = sHi y t s)
    (H2 : HAt x k c3404 (five y t b) (AtB y t o b s p h (Projection.patStep y.T (words y t) (rep y t) (y.pat p) p (PB y t s p h) h)) g st) {Q : MachineState → Prop}
    (ih : ∀ h (g : Nat → BitVec 64) (st : MachineState), h + u + 1 = sHi y t s → HAt x k c3408 (five y t b) (AtB y t o b s p h (PB y t s p h)) g st → Eventually (x.c.tr (five y t b ++ x.old)) Q st) :
    Eventually (x.c.tr (five y t b ++ x.old)) Q st := by
  have A := H2.p
  have V := A.rg.gh.nv n
  have v31 := V.v31; have v110 := A.v110; have v117 := A.rg.v117; have v118 := A.v118
  have hhi : sHi y t s < 2 ^ 64 := by rw [← v117]; exact (g 117).isLt
  refine H2.walkJ T.ok T.pc P3404 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have c := inc_eq hl.2.1.2.1 (by show (g 118).toNat + 1 < _; omega)
    simp only [env_vars, eq_iff_iff, iff_true] at c
    omega
  · have c := inc_eq hl.2.1.2.1 (by show (g 118).toNat + 1 < _; omega)
    simp only [env_vars, eq_iff_iff, iff_true] at c
    omega
  · have out : ∀ j, (j < 93 ∨ j ∈ keepL) → j ≠ 118 → gOf p3404b (c3404.envAt k g st.data) j = g j := fun j _ hj ↦ gOf_out fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq; exact Ne.symm hj
    refine ih (h + 1) _ st' (by omega) (H2.to T.ok (good3408 T) T.F hl q3404b fun hp' hs ↦ ⟨A.rg.to (fun j hj ↦ gOf_out fun q hq ↦ ?_) ?_, A.hp, by have := A.lo; omega, by omega,
      (out 106 (by decide) (by decide)).trans A.v106, by rw [out 110 (by decide) (by decide)]; exact A.v110, ?_, (out 119 (by decide) (by decide)).trans A.v119,
      (out 120 (by decide) (by decide)).trans A.v120, by rw [out 121 (by decide) (by decide)]; exact A.v121⟩)
    · obtain rfl := List.mem_singleton.mp hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; simp only; omega
    · rw [PB_succ A.lo]; exact A.rg.pj.same hs fun q hq ↦ absurd hq lim_none
    · show (BinOp.apply .add .W64 (g 118) (BitVec.ofNat 64 1)).toNat = _
      rw [add64, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **The patterns from `p` on**, at block `h`. -/
theorem pat_loop (T : Tk x k kf ka kd y t o) (n : Nums y t) : ∀ r p, p + r + 1 = y.P → ∀ u h (g : Nat → BitVec 64) (st : MachineState), h + u + 1 = sHi y t s →
    HAt x k c3408 (five y t b) (AtB y t o b s p h (PB y t s p h)) g st → Eventually (x.c.tr (five y t b ++ x.old)) (PatEnd x k y t o b s) st := by
  intro r
  induction r with
  | zero =>
    intro p hr u
    induction u with
    | zero =>
      intro h g st hu H
      refine (block_run T n H).bindR fun st2 ⟨g2, H2⟩ ↦ ?_
      have A := H2.p
      have V := A.rg.gh.nv n
      have v31 := V.v31; have v110 := A.v110; have v117 := A.rg.v117; have v118 := A.v118
      have hn := n.PB; have hP : y.P ≤ nB y * y.P := Nat.le_mul_of_pos_left _ (by have := n.nRl; have := n.nR0; omega)
      have hhi : sHi y t s < 2 ^ 64 := by rw [← v117]; exact (g2 117).isLt
      refine H2.walkJ T.ok T.pc P3404 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
      · refine .done _ ⟨_, H2.to T.ok (good3546 T) T.F hl q3404e fun hp' hs ↦ A.rg.to (fun _ _ ↦ rfl) ?_⟩
        rw [← PP_last, show y.P = p + 1 by omega, ← PB_last A.hp, ← hu, Nat.add_zero, PB_succ A.lo]
        exact A.rg.pj.same hs fun q hq ↦ absurd hq lim_none
      · have c := condF hl.2.1.1 (by num_simp; omega)
        num_at c
        omega
      · have c := inc_eq hl.2.1.1 (by show (g2 118).toNat + 1 < _; omega)
        simp only [env_vars, Bool.false_eq_true, eq_iff_iff, iff_false] at c
        omega
    | succ u ih =>
      intro h g st hu H
      refine (block_run T n H).bindR fun st2 ⟨g2, H2⟩ ↦ ?_
      exact next_block T n hu H2 ih
  | succ r ihr =>
    intro p hr u
    induction u with
    | zero =>
      intro h g st hu H
      refine (block_run T n H).bindR fun st2 ⟨g2, H2⟩ ↦ ?_
      have A := H2.p
      have V := A.rg.gh.nv n
      have v31 := V.v31; have v110 := A.v110; have v117 := A.rg.v117; have v118 := A.v118
      have hhi : sHi y t s < 2 ^ 64 := by rw [← v117]; exact (g2 117).isLt
      refine H2.walkJ T.ok T.pc P3404 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
      · have c := condT hl.2.1.1 (by num_simp; omega)
        num_at c
        omega
      · have H3 : HAt x k c3389 (five y t b) (AtPt y t o b s (p + 1)) _ st' := H2.to T.ok (good3389 T) T.F hl q3404p fun hp' hs ↦ ⟨A.rg.to (fun j hj ↦ gOf_out fun q hq ↦ ?_) ?_, by omega, A.v110⟩
        · refine (pat_first T n H3).bindR fun st4 ⟨g4, H4⟩ ↦ ?_
          have hw := sw_num A.rg.lt
          exact ihr (p + 1) (by omega) (sHi y t s - sLo s - 1) (sLo s) g4 st4 (by omega) H4
        · obtain rfl := List.mem_singleton.mp hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; simp only; omega
        · rw [← PB_last A.hp, ← hu, Nat.add_zero, PB_succ A.lo]
          exact A.rg.pj.same hs fun q hq ↦ absurd hq lim_none
      · have c := inc_eq hl.2.1.1 (by show (g2 118).toNat + 1 < _; omega)
        simp only [env_vars, Bool.false_eq_true, eq_iff_iff, iff_false] at c
        omega
    | succ u ih =>
      intro h g st hu H
      refine (block_run T n H).bindR fun st2 ⟨g2, H2⟩ ↦ ?_
      exact next_block T n hu H2 ih

/-- **The patterns' pass of a sweep.** -/
theorem patterns (T : Tk x k kf ka kd y t o) (n : Nums y t) : Patterns x k y t o := by
  intro b s g st H
  have D := H.p
  have V := D.gh.nv n
  have hw := sw_num D.lt
  have v31 := V.v31; have v64 := V.v64; have v114 := D.v114; have v115 := D.v115
  have hP := n.P0
  refine H.walkJ T.ok T.pc P3370 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have c := condT hl.2.1.1 (by num_simp; omega)
    num_at c
    omega
  · have c := condT hl.2.1.1 (by num_simp; omega)
    num_at c
    omega
  · have H3 : HAt x k c3389 (five y t b) (AtPt y t o b s 0) _ st' := H.to T.ok (good3389 T) T.F hl q3370 fun hp' hs ↦
      ⟨⟨fun j h1 h2 ↦ (gOf_out fun q hq ↦ ?_).trans (D.gh j h1 h2), D.lt, D.v113, D.v114, D.v115, ?_, ?_⟩, hP, rfl⟩
    · refine (pat_first T n H3).bindR fun st4 ⟨g4, H4⟩ ↦ ?_
      exact pat_loop T n (y.P - 1) 0 (by omega) (sHi y t s - sLo s - 1) (sLo s) g4 st4 (by omega) H4
    · simp only [p3370, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only <;> omega
    · show (if SBool.eval (c3370.envAt k g st.data) (.cmp .ult .W64 (.var 64) (.var 114)) then g 64 else g 114).toNat = _
      rw [ev_ult]
      show (if decide ((g 64).toNat < (g 114).toNat) then g 64 else g 114).toNat = min (32 * s + 32) (Body.len y t)
      rw [v64, v114]
      by_cases hc : Body.len y t < 32 * s + 32
      · rw [ite_eq_left (by simpa using hc), v64]; omega
      · rw [ite_eq_right (by simpa using hc), v114]; omega
    · exact D.pj.same hs fun q hq ↦ absurd hq lim_none

end

end ProverX64V3Clmul.Whir.Project.Body

#guard_axioms ProverX64V3Clmul.Whir.Project.Body.patterns
