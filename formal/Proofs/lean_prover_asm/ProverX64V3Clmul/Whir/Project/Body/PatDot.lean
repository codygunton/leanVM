module

public import ProverX64V3Clmul.Whir.Project.Body.PatBlock
import all ProverX64V3Clmul.Whir.Project.Body.PatBlock
import all ProverX64V3Clmul.Whir.Project.Body.PatChecks
import all ProverX64V3Clmul.Whir.Project.Body.PatWalks

/-!
# The closure of `Terms::project`: a pattern's dot with a block, and the patterns' pass

- `dot_loop`: the turns of `c3456`, one pack a turn. `dot_done`: the reduction, and the pending dot.
- `pat_block`: a pattern at one block. `patterns`: the whole pass, `Patterns`.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverX64V3Clmul.Whir.InduceBasis (xs xs_congr wd wd_inv)
open ProverAsm.Model.Whir.StackOpen (Projection lowDot)
open ProverAsm.Field.Lanes (red pl ph)

public section

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {s p h m : Nat} {P P' : Projection} {g : Nat → BitVec 64} {st : MachineState}

/-- **The dot, as the code sums it**, all packs done. -/
@[expose] def AtF (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (s p h : Nat) (P : Projection) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  AtB y t o b s p h P g d ∧ ∀ l < 3, g (133 + 4 * l) ^^^ g (131 + 4 * l) = ps y t p h l pl 1024 ∧ g (134 + 4 * l) ^^^ g (132 + 4 * l) = ps y t p h l ph 1024

theorem good3501 (T : Tk x k kf ka kd y t o) : Good x k c3501 (five y t b) (AtF y t o b s p h P) := T.good (W := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun g d _ H ↦ ⟨H.1.rg.gh, by simp, by
  intro q hq; obtain rfl := List.mem_singleton.mp hq; show Bl _ (g 120) 32; rw [H.1.v120]; exact dot_bl H.1.hp, List.pairwise_singleton _ _, by
  intro q hq; obtain rfl := List.mem_singleton.mp hq; exact ⟨_, rfl, by decide, (BitVec.add_zero _).symm⟩⟩

theorem good3456 (T : Tk x k kf ka kd y t o) (n : Nums y t) : Good x k c3456 (five y t b) (AtD y t o b s p h P m) := T.good (W := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun g d _ H ↦ by
  have A := H.at_
  have hm := H.hm
  have hw := sw_num A.rg.lt
  have hh := A.hi
  have hhl : h < Body.len y t := by omega
  refine ⟨A.rg.gh, ?_, by simp, List.Pairwise.nil, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show In _ (g 129) 192; rw [H.v129]; exact (T.wpsIn A.hp hm).1
    · show In _ (g 130) 64; rw [H.v130]; exact (T.blkIn n hhl).1.part (by omega) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨(129, 192), rfl, by decide, ?_⟩
      show g 125 = g 129 + BitVec.ofNat 64 160
      rw [H.v125, H.v129, shift_add]
    · refine ⟨(130, 64), rfl, by decide, ?_⟩
      have v127 := H.v127
      show BinOp.apply .add .W64 (g 126) (Sym.eval (c3456.envAt k g d) (.bin .shl .W64 (.var 127) (.lit 6))) = g 130 + 0#64
      rw [nv_eval _ (by num_simp), add64, H.v126, H.v130, BitVec.add_zero]
      congr 2
      num_simp
      omega

/-- **The values of a turn.** -/
theorem dot_step (T : Tk x k kf ka kd y t o) (n : Nums y t) (H : HAt x k c3456 (five y t b) (AtD y t o b s p h P m) g st) :
    ∀ l < 3, (sv p3456 (133 + 4 * l)).eval (c3456.envAt k g st.data) ^^^ (sv p3456 (131 + 4 * l)).eval (c3456.envAt k g st.data) = ps y t p h l pl (8 * (m + 1)) ∧
      (sv p3456 (134 + 4 * l)).eval (c3456.envAt k g st.data) ^^^ (sv p3456 (132 + 4 * l)).eval (c3456.envAt k g st.data) = ps y t p h l ph (8 * (m + 1)) := by
  intro l hl
  have D := H.p
  have A := D.at_
  have hm := D.hm
  have hw := sw_num A.rg.lt
  have hh := A.hi
  have hhl : h < Body.len y t := by omega
  obtain ⟨w1, hz⟩ := T.wpsIn A.hp hm
  obtain ⟨w2, w3⟩ := T.blkIn n hhl
  have e33 : (c3456.envAt k g st.data).base 33 = y.wps p + BitVec.ofNat 64 (192 * m) := (rs_base (p := (129, 192)) rfl).trans D.v129
  have e34 : (c3456.envAt k g st.data).base 34 = bA y t h + BitVec.ofNat 64 (64 * m) := (rs_base (p := (130, 64)) rfl).trans D.v130
  have L1 : ∀ q < 8, (Sym.load 33 (8 * wd q l) 8).eval (c3456.envAt k g st.data) = limb ((y.pat p).low.getD (8 * m + q) 0) l := fun q hq ↦ by
    have hwd := (wd_inv q hq l hl).1
    refine load8 e33 (Hp.readW H.hp T.ok w1 (by omega) ?_)
    have := pairs_word (T.inm.regs _ (regs_pat A.hp (List.mem_cons_self ..))).2 (m := m) (by rw [hz]; exact hm) hq hl
    rwa [← shift_add] at this
  have L2 : ∀ q < 8, (Sym.load 34 (8 * q) 8).eval (c3456.envAt k g st.data) = ((bk y t h).getD (8 * m + q) 0).lane.toBitVec := fun q hq ↦ by
    refine load8 e34 ?_
    have := Hp.readW H.hp T.ok w2 (by omega) (w3 (8 * m + q) (by omega))
    rw [shift_add]
    rwa [show 8 * (8 * m + q) = 64 * m + 8 * q by omega] at this
  obtain ⟨c1, c2⟩ := v3456 l hl
  obtain ⟨d1, d2⟩ := D.sum l hl
  constructor
  · rw [← xor64]
    refine (acEq_eval (env := c3456.envAt k g st.data) _ _ _ c1).trans ?_
    refine packS_eval (env := c3456.envAt k g st.data) (f := cl) (φ := pl) (fun u v ↦ clmul64 _ _) (m := m) ?_ (fun q hq ↦ by rw [L1 q hq, L2 q hq]) 8 (Nat.le_refl _)
    exact (xor64 _ _).trans d1
  · rw [← xor64]
    refine (acEq_eval (env := c3456.envAt k g st.data) _ _ _ c2).trans ?_
    refine packS_eval (env := c3456.envAt k g st.data) (f := ch) (φ := ph) (fun u v ↦ clmulhi64 _ _) (m := m) ?_ (fun q hq ↦ by rw [L1 q hq, L2 q hq]) 8 (Nat.le_refl _)
    exact (xor64 _ _).trans d2

/-- **The dot's turns.** -/
theorem dot_loop (T : Tk x k kf ka kd y t o) (n : Nums y t) : ∀ r m (g : Nat → BitVec 64) (st : MachineState), m + r = 127 → HAt x k c3456 (five y t b) (AtD y t o b s p h P m) g st →
    Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c3501 (five y t b) (AtF y t o b s p h P) g' st') st := by
  intro r
  induction r with
  | zero =>
    intro m g st hr H
    have D := H.p
    have v128 := D.v128
    refine H.walkJ T.ok T.pc P3456 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    · have c := condT hl.2.1.1 (by num_simp; omega)
      num_at c
      omega
    · refine .done _ ⟨_, H.to T.ok (good3501 T) T.F hl q3456e fun hp' hs ↦ ⟨D.at_.to (fun _ hj ↦ keeps_out k3456.2.1 hj) (D.at_.rg.pj.same hs fun q hq ↦ absurd hq lim_none), fun l hl' ↦ ?_⟩⟩
      have := dot_step T n H l hl'
      rw [show 8 * (m + 1) = 1024 by omega, show 133 + 4 * l = 131 + (2 + 4 * l) by omega, show 134 + 4 * l = 131 + (3 + 4 * l) by omega, show 132 + 4 * l = 131 + (1 + 4 * l) by omega,
        a3456 _ (by omega), a3456 _ (by omega), a3456 _ (by omega), a3456 _ (by omega)] at this
      rw [show 133 + 4 * l = 131 + (2 + 4 * l) by omega, show 134 + 4 * l = 131 + (3 + 4 * l) by omega, show 132 + 4 * l = 131 + (1 + 4 * l) by omega]
      exact this
  | succ r ih =>
    intro m g st hr H
    have D := H.p
    have hm := D.hm
    have v127 := D.v127
    have v128 := D.v128
    refine H.walkJ T.ok T.pc P3456 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    · refine ih (m + 1) _ st' (by omega) (H.to T.ok (good3456 T n) T.F hl q3456 fun hp' hs ↦ ⟨D.at_.to (fun _ hj ↦ keeps_out k3456.1 hj) (D.at_.rg.pj.same hs fun q hq ↦ absurd hq lim_none),
        by omega, ?_, (gOf_out (by decide +kernel)).trans D.v126, ?_, ?_, ?_, ?_, dot_step T n H⟩)
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 192) (g 125) = _
        rw [add64, D.v125, BitVec.add_comm, shift_add]; congr 2
      · show (BinOp.apply .add .W64 (g 127) (BitVec.ofNat 64 1)).toNat = _
        rw [add64, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · show (BinOp.apply .sub .W64 (g 128) (BitVec.ofNat 64 1)).toNat = _
        rw [sub64, toNat_sub (by omega)]; omega
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 192) (g 129) = _
        rw [add64, D.v129, BitVec.add_comm, shift_add]; congr 2
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g 130) = _
        rw [add64, D.v130, BitVec.add_comm, shift_add]; congr 2
    · have c := condF hl.2.1.1 (by num_simp; omega)
      num_at c
      omega

/-- **The dot, reduced, is the pending one.** -/
theorem dot_done (T : Tk x k kf ka kd y t o) (n : Nums y t) (H : HAt x k c3501 (five y t b) (AtF y t o b s p h P) g st) :
    Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c3536 (five y t b) (AtS y t o b s p h (lowDot (y.pat p).low (bk y t h)) (setD p (lowDot (y.pat p).low (bk y t h)) P)) g' st') st := by
  obtain ⟨A, hS⟩ := H.p
  have hp := A.hp
  have hw := sw_num A.rg.lt
  have hh := A.hi
  have hhl : h < Body.len y t := by omega
  obtain ⟨nL, hSh⟩ := T.sh
  have bs := (block_get n hSh.low hhl).1
  have nw := (Bl.byte H.hp (dot_bl (y := y) (t := t) (b := b) hp)).1
  have hb := env_reg (k := k) (d := st.data) (A := c3501) (r := 33) (p := (120, 32)) rfl A.v120
  have hlo : ∀ l < 3, (lo2 l).eval (c3501.envAt k g st.data) = ps y t p h l pl 1024 := fun l hl ↦ (xor64 _ _).trans (hS l hl).1
  have hhi : ∀ l < 3, (hi2 l).eval (c3501.envAt k g st.data) = ps y t p h l ph 1024 := fun l hl ↦ (xor64 _ _).trans (hS l hl).2
  obtain ⟨z1, z2, z3, z4, z5⟩ := s3501
  refine H.walkJ T.ok T.pc P3501 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ⟨_, H.to T.ok (good3536 T n) T.F hl q3501 fun hp' hs ↦ ?_⟩, trivial⟩
  have hd : P.dots.size = y.P := A.rg.pj.ds
  refine ⟨A.to (fun _ hj ↦ keeps_out k3456.2.2.2.1 hj) ?_, ?_, el_q n (A.rg.gh 70 (by decide) (by decide)) A.v118 A.v121 hp hhl rfl⟩
  swap
  · show (P.dots.setIfInBounds p _).getD p none = _
    rw [ProverAsm.Model.Whir.StackOpen.getD_setIfInBounds', ite_eq_left ⟨rfl, by omega⟩]
  · refine A.rg.pj.setDot H.hp hs hp _ (fun q hq ↦ lim_one (p := (120, 32)) rfl A.v120 nw hq) ?_ fun e he i hi l hl' ↦ ?_
    · have hz := (wrote8 hl.1 hb (o := 0) (by decide) (by decide) z1 (z2 0 (by decide))).zero
      rw [z3] at hz; exact hz
    · obtain rfl : i = 0 := by omega
      cases he
      have hz := wrote8 hl.1 hb (o := 8 * (1 + l)) (by show 8 * (1 + l) + 8 ≤ 32; omega) (by omega) z1 (z2 (1 + l) (by omega))
      rw [Nat.mul_zero, Nat.zero_add, shift_add, Nat.add_assoc, ← shift_add, show 8 + 8 * l = 8 * (1 + l) by omega, lowDot_limb _ bs hl']
      have key : (wat P3501.S0 33 (8 * (1 + l))).eval (c3501.envAt k g st.data) = red (ps y t p h l pl 1024) (ps y t p h l ph 1024) := by
        rcases (by omega : l < 2 ∨ l = 2) with h2 | rfl
        · rw [show 8 * (1 + l) = 8 + 8 * l by omega, acEq_eval _ _ _ (z4 l h2), redV_eval, hlo l hl', hhi l hl']
          rw [sh2_eval h2]
          rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> rfl
        · rw [acEq_eval _ _ _ z5, redG_eval (shN_eval _), hlo 2 hl', hhi 2 hl']
      rw [key] at hz
      exact hz

end

end ProverX64V3Clmul.Whir.Project.Body
