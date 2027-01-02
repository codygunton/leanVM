module

public import ProverX64V3Clmul.Whir.Project.Body.PatAt
public import ProverX64V3Clmul.Whir.Project.Body.PatChecks
import all ProverX64V3Clmul.Whir.Project.Body.PatChecks
import all ProverX64V3Clmul.Whir.Project.Body.PatWalks

/-!
# The closure of `Terms::project`: a pattern at one block

`pat_block`: from `c3408` to `c3404`, the model's `patStep`. A block that is no repeat drops the pending dot (`drop`); an active block takes the pending dot, or computes it (`dot_loop`, `dot_done`), and the
code stores it in `q` (`store`).
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverX64V3Clmul.Whir.InduceBasis (xs xs_congr wd)
open ProverAsm.Model.Whir.StackOpen (Projection lowDot)
open ProverAsm.Field.Lanes (red pl ph)

@[expose] public section

/-- A block that is no repeat drops the pending dot. -/
def drop (y : Project.Lay) (t p h : Nat) (P : Projection) : Projection := if rep y t h then P else { P with dots := P.dots.set! p none }
/-- The dot that an active block takes. -/
def dotOf (y : Project.Lay) (t p h : Nat) (P : Projection) : E := (P.dots.getD p none).getD (lowDot (y.pat p).low (bk y t h))
/-- The dot is pending, and in `q`. -/
def setD (p : Nat) (v : E) (P : Projection) : Projection := { P with dots := P.dots.set! p (some v) }
def setQ' (i : Nat) (v : E) (P : Projection) : Projection := { P with q := P.q.set! i v }

/-- The products of one pack, added to `lo2 l` and `hi2 l`. -/
def packS (l : Nat) (f : Sym → Sym → Sym) (a : Sym) : Nat → Sym
  | 0 => a
  | q + 1 => xo (packS l f a q) (f (.load 33 (8 * wd q l) 8) (.load 34 (8 * q) 8))

end

public section

theorem v3456 : ∀ l < 3, acEq 2 (xo (sv p3456 (133 + 4 * l)) (sv p3456 (131 + 4 * l))) (packS l cl (lo2 l) 8) = true ∧
    acEq 2 (xo (sv p3456 (134 + 4 * l)) (sv p3456 (132 + 4 * l))) (packS l ch (hi2 l) 8) = true := by decide +kernel
theorem k3456 : keeps p3456 = true ∧ keeps (accs P3456.S0) = true ∧ keeps p3416d = true ∧ keeps p109 = true ∧ keeps p3408 = true := by decide +kernel
theorem a3456 : ∀ j < 12, sv p3456 (131 + j) = sv (accs P3456.S0) (131 + j) := by decide +kernel

theorem patStep_drop (y : Project.Lay) (t p h : Nat) (P : Projection) : Projection.patStep y.T (words y t) (rep y t) (y.pat p) p P h =
    if (y.pat p).active.getD (P.start + h) false then setQ' (p * P.len + h) (dotOf y t p h (drop y t p h P)) (setD p (dotOf y t p h (drop y t p h P)) (drop y t p h P)) else drop y t p h P := by
  unfold Projection.patStep drop dotOf
  by_cases hr : rep y t h
  · simp only [hr, ite_true]; rfl
  · simp only [hr]; rfl

section
variable [Kraken.Labels] {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {s p h m : Nat} {P P' : Projection}

theorem packS_eval {env : Env} {l : Nat} {f : Sym → Sym → Sym} {φ : BitVec 64 → BitVec 64 → BitVec 64} (hf : ∀ u v : Sym, (f u v).eval env = φ (u.eval env) (v.eval env)) {F : Nat → BitVec 64} {m : Nat}
    {a : Sym} (ha : a.eval env = xs F (8 * m)) (hF : ∀ q < 8, φ ((Sym.load 33 (8 * wd q l) 8).eval env) ((Sym.load 34 (8 * q) 8).eval env) = F (8 * m + q)) :
    ∀ n ≤ 8, (packS l f a n).eval env = xs F (8 * m + n)
  | 0, _ => ha
  | n + 1, hn => by
    show BinOp.apply .xor .W64 _ _ = _
    rw [xor64, packS_eval hf ha hF n (by omega), hf, hF n (by omega)]; rfl

end

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {s p h m : Nat} {P P' : Projection} {g : Nat → BitVec 64} {st : MachineState}

theorem good3404 (T : Tk x k kf ka kd y t o) : Good x k c3404 (five y t b) (AtB y t o b s p h P) := goodB T ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl

/-- **A block that is no repeat drops the pending dot.** -/
theorem drop_run (T : Tk x k kf ka kd y t o) (n : Nums y t) (H : HAt x k c3408 (five y t b) (AtB y t o b s p h P) g st) :
    Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c3416p (five y t b) (AtB y t o b s p h (drop y t p h P)) g' st') st := by
  have A := H.p
  have V := A.rg.gh.nv n
  have hw := sw_num A.rg.lt
  have hh := A.hi
  have hhl : h < Body.len y t := by omega
  have v118 := A.v118
  have v67 := V.v67
  have nwd := H.hp.noWrap mem_d
  have hp := A.hp
  have nw1 : NoWrap (b.d + BitVec.ofNat 64 (32 * p)) 32 := (Bl.byte H.hp (dot_bl (y := y) (t := t) hp)).1
  have nw8 : NoWrap (b.d + BitVec.ofNat 64 (32 * p)) 8 := by unfold NoWrap at nw1 ⊢; omega
  have big : ∀ q, InRange (b.d + BitVec.ofNat 64 (32 * p)) 8 q → InRange (b.d + BitVec.ofNat 64 (32 * p)) 32 q := fun q hq ↦ by
    rw [inRange_iff nw8] at hq; rw [inRange_iff nw1]; omega
  have cl : Good x k c3416p (five y t b) (AtB y t o b s p h (drop y t p h P)) := goodB T ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
  refine H.walkJ T.ok T.pc P3408 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · -- past the tags
    have c := condT hl.2.1.1 (by num_simp; omega)
    num_at c
    rw [v118, v67] at c
    have hr := (rep_tag n hhl).2 (by omega)
    refine .done _ ⟨_, H.to T.ok cl T.F hl q3408a fun hp' hs ↦ A.to (fun _ _ ↦ rfl) ?_⟩
    unfold drop; rw [hr]
    have hb := env_reg (k := k) (d := st.data) (A := c3408) (r := 33) (p := (120, 32)) rfl A.v120
    have hz := (wrote8 hl.1 hb (o := 0) (by decide) (by decide) s3408.1 s3408.2.1).zero
    rw [s3408.2.2] at hz
    exact A.rg.pj.setDot H.hp hs hp none (fun q hq ↦ big q (lim_one (p := (120, 32)) rfl A.v120 nw8 hq)) hz (by simp)
  · have c := condF hl.2.1.1 (by num_simp; omega)
    num_at c
    rw [v118, v67] at c
    have hlt : h < nRep y t := by omega
    obtain ⟨r1, r2⟩ := T.repIn n hlt
    have e127 : ∀ g' : Nat → BitVec 64, g' 127 = g 68 + g 118 → (∀ j, j < 93 ∨ j ∈ keepL → g' j = g j) → g' 127 = repP y t + BitVec.ofNat 64 h := fun g' h1 h2 ↦ by
      rw [h1, A.rg.gh 68 (by decide) (by decide), show g 118 = BitVec.ofNat 64 h by rw [← v118, ofNat_toNat]]; rfl
    have cl2 : Good x k c3411 (five y t b) (fun g d ↦ AtB y t o b s p h P g d ∧ g 127 = repP y t + BitVec.ofNat 64 h) := T.good (W := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun g d _ H ↦
      ⟨H.1.rg.gh, by intro q hq; obtain rfl := List.mem_singleton.mp hq; show In _ (g 127) 1; rw [H.2]; exact r1,
        by intro q hq; obtain rfl := List.mem_singleton.mp hq; show Bl _ (g 120) 32; rw [H.1.v120]; exact dot_bl hp, List.pairwise_singleton _ _, by
          intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · refine ⟨(127, 1), rfl, by decide, ?_⟩
            show BinOp.apply .add .W64 (g 68) (g 118) = g 127 + 0#64
            rw [H.2, add64, H.1.rg.gh 68 (by decide) (by decide), show g 118 = BitVec.ofNat 64 h by rw [← H.1.v118, ofNat_toNat], BitVec.add_zero]; rfl
          · exact ⟨(120, 32), rfl, by decide, (BitVec.add_zero _).symm⟩⟩
    have H2 := H.to T.ok cl2 T.F hl q3408b fun hp' hs ↦ ⟨A.to (fun _ hj ↦ keeps_out k3456.2.2.2.2 hj) (A.rg.pj.same hs fun q hq ↦ absurd hq lim_none),
      e127 _ (add64 _ _) fun _ hj ↦ keeps_out k3456.2.2.2.2 hj⟩
    obtain ⟨A2, e2⟩ := H2.p
    generalize gOf p3408 (c3408.envAt k g st.data) = g2 at H2 A2 e2
    have tg := tag_eq (env := c3411.envAt k g2 st'.data) (r := 33) (B := rep y t h) ((rs_base (p := (127, 1)) rfl).trans e2) (by
      rw [show (c3411.envAt k g2 st'.data).mem0 = st'.data.dmem from rfl, H2.hp.read T.ok (by have := r1.2.2 0 (by decide); rwa [show repP y t + BitVec.ofNat 64 h + BitVec.ofNat 64 0 = repP y t + BitVec.ofNat 64 h from BitVec.add_zero _] at this)]
      exact r2)
    refine H2.walkJ T.ok T.pc P3411 ⟨trivial, trivial, trivial⟩ ⟨fun st3 hl3 ↦ ?_, fun st3 hl3 ↦ ?_, trivial⟩
    · have c : _ = true := hl3.2.1.1
      rw [SBool.eval, tg.1] at c
      refine .done _ ⟨_, H2.to T.ok cl T.F hl3 q3411a fun hp' hs ↦ A2.to (fun _ _ ↦ rfl) ?_⟩
      unfold drop; rw [ite_eq_left (by simpa using c)]
      exact A2.rg.pj.same hs fun q hq ↦ absurd hq lim_none
    · have c : _ = false := hl3.2.1.1
      rw [SBool.eval, tg.1] at c
      refine .done _ ⟨_, H2.to T.ok cl T.F hl3 q3411b fun hp' hs ↦ A2.to (fun _ _ ↦ rfl) ?_⟩
      unfold drop; rw [ite_eq_right (by simpa using c)]
      have hb := env_reg (k := k) (d := st'.data) (A := c3411) (r := 34) (p := (120, 32)) rfl A2.v120
      have hz := (wrote8 hl3.1 hb (o := 0) (by decide) (by decide) s3411.1 s3411.2.1).zero
      rw [s3411.2.2] at hz
      exact A2.rg.pj.setDot H2.hp hs hp none (fun q hq ↦ big q (lim_one (p := (120, 32)) rfl A2.v120 nw8 hq)) hz (by simp)

/-! ## The pattern's data -/

/-- **The pattern's vectors are known.** -/
structure AtV (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (s p h : Nat) (P : Projection) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  at_ : AtB y t o b s p h P g d
  v107 : g 107 = y.acs p + BitVec.ofNat 64 (h + Body.lo y t)
  v108 : g 108 = y.acs p
  v122 : g 122 = y.pp + BitVec.ofNat 64 (120 * p + 104)
  v123 : g 123 = y.pp + BitVec.ofNat 64 (120 * p + 80)
  v124 : g 124 = y.wps p

theorem good3416 (T : Tk x k kf ka kd y t o) (n : Nums y t) : Good x k c3416 (five y t b) (AtV y t o b s p h P) := T.good (W := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun g d _ H ↦ by
  have A := H.at_
  have hp := A.hp
  have hw := sw_num A.rg.lt
  have hh := A.hi
  have hhl : h < Body.len y t := by omega
  have hl2 := n.hiB
  have hhn : h + Body.lo y t < nB y := by unfold Body.len at hhl; omega
  have i1 := objIn T.inm T.rd (objs_pat hp (q := (y.pp + BitVec.ofNat 64 (120 * p + 104), [(y.acs p).toNat, y.T.nBlocks])) (by simp)) (by simp)
  have i2 := objIn T.inm T.rd (objs_pat hp (q := (y.pp + BitVec.ofNat 64 (120 * p + 80), [(y.wps p).toNat, 128])) (by simp)) (by simp)
  have a0 : ∀ v : BitVec 64, v = v + BitVec.ofInt 64 0 := fun v ↦ (BitVec.add_zero v).symm
  refine ⟨A.rg.gh, ?_, ?_, List.pairwise_singleton _ _, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · show In _ (g 122) 16; rw [H.v122]; exact i1
    · show In _ (g 123) 16; rw [H.v123]; exact i2
    · show In _ (g 107) 1; rw [H.v107]; exact (T.acsIn hp hhn).1
  · intro q hq; obtain rfl := List.mem_singleton.mp hq; show Bl _ (g 120) 32; rw [A.v120]; exact dot_bl hp
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(122, 16), rfl, by decide, ?_⟩
      show BinOp.apply .add .W64 (g 119) (BitVec.ofNat 64 104) = g 122 + BitVec.ofInt 64 0
      rw [← a0, H.v122, A.v119, add64, shift_add]
    · refine ⟨(122, 16), rfl, by decide, ?_⟩
      show BinOp.apply .add .W64 (g 119) (BitVec.ofNat 64 112) = g 122 + BitVec.ofNat 64 8
      rw [H.v122, A.v119, add64, shift_add, shift_add]
    · refine ⟨(123, 16), rfl, by decide, ?_⟩
      show BinOp.apply .add .W64 (g 119) (BitVec.ofNat 64 80) = g 123 + BitVec.ofInt 64 0
      rw [← a0, H.v123, A.v119, add64, shift_add]
    · refine ⟨(123, 16), rfl, by decide, ?_⟩
      show BinOp.apply .add .W64 (g 119) (BitVec.ofNat 64 88) = g 123 + BitVec.ofNat 64 8
      rw [H.v123, A.v119, add64, shift_add, shift_add]
    · refine ⟨(107, 1), rfl, by decide, ?_⟩
      show BinOp.apply .add .W64 (g 108) (BinOp.apply .add .W64 (g 118) (g 62)) = g 107 + BitVec.ofInt 64 0
      rw [← a0, H.v107, H.v108, add64, add64, show g 118 = BitVec.ofNat 64 h by rw [← A.v118, ofNat_toNat], A.rg.gh 62 (by decide) (by decide), BitVec.ofNat_add]; rfl
    · exact ⟨(120, 32), rfl, by decide, a0 _⟩

/-- **The pattern's vectors**, as the code finds them. -/
theorem to_V (T : Tk x k kf ka kd y t o) (n : Nums y t) (H : HAt x k c3416p (five y t b) (AtB y t o b s p h P) g st) : ∃ g', HAt x k c3416 (five y t b) (AtV y t o b s p h P) g' st := by
  have A := H.p
  have hp := A.hp
  let g' := setG (setG (setG (setG (setG g 107 (y.acs p + BitVec.ofNat 64 (h + Body.lo y t))) 108 (y.acs p)) 122 (y.pp + BitVec.ofNat 64 (120 * p + 104))) 123 (y.pp + BitVec.ofNat 64 (120 * p + 80))) 124 (y.wps p)
  have keep : ∀ j, j < 93 ∨ j ∈ keepL → g' j = g j := fun j hj ↦ by
    have : j ≠ 107 ∧ j ≠ 108 ∧ j ≠ 122 ∧ j ≠ 123 ∧ j ≠ 124 := by
      rcases hj with hj | hj
      · omega
      · revert hj; simp only [keepL, List.mem_cons, List.not_mem_nil, or_false]; omega
    show setG (setG (setG (setG (setG g _ _) _ _) _ _) _ _) _ _ j = _
    rw [setG_ne this.2.2.2.2, setG_ne this.2.2.2.1, setG_ne this.2.2.1, setG_ne this.2.1, setG_ne this.1]
  have F : AtV y t o b s p h P g' st.data := ⟨A.to keep A.rg.pj, rfl, rfl, rfl, rfl, rfl⟩
  have f : ∀ j ∈ [107, 108, 122, 123, 124], stFree (some j) c3416p.S = true ∧ c3416p.rs.all (fun p ↦ p.1 != j) = true := by decide +kernel
  have H' : HAt x k c3416p (five y t b) (fun _ _ ↦ True) g' st :=
    ((((H.set (P' := fun _ _ ↦ True) 107 _ (by decide) (f _ (by simp)) trivial).set (P' := fun _ _ ↦ True) 108 _ (by decide) (f _ (by simp)) trivial).set (P' := fun _ _ ↦ True) 122 _ (by decide)
      (f _ (by simp)) trivial).set (P' := fun _ _ ↦ True) 123 _ (by decide) (f _ (by simp)) trivial).set 124 _ (by decide) (f _ (by simp)) trivial
  obtain ⟨hR, ha⟩ := good3416 (b := b) T n g' st.data F H.hp
  have m1 := objs_pat hp (q := (y.pp + BitVec.ofNat 64 (120 * p + 104), [(y.acs p).toNat, y.T.nBlocks])) (by simp)
  have m2 := objs_pat hp (q := (y.pp + BitVec.ofNat 64 (120 * p + 80), [(y.wps p).toNat, 128])) (by simp)
  have rd : ∀ {q : BitVec 64 × List Nat}, q ∈ y.objs → ∀ {i v : Nat}, q.2[i]? = some v → W8 st.data.dmem (q.1 + BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 v) := fun {q} hq {i v} hi ↦ by
    have hl := (List.getElem?_eq_some_iff.mp hi).1
    exact Hp.readW H.hp T.ok (objIn T.inm T.rd hq (by omega)) (by omega) (objW T.inm hq hi)
  refine ⟨g', H'.recut T.ok [] [(33, 0), (33, 8), (34, 0), (34, 8)] (by decide +kernel) hR ha (by simp) (fun w hw hm ↦ ?_) F⟩
  have hw : w ∈ (svW ++ [⟨33, 0, 8, .var 108⟩, ⟨33, 8, 8, .var 27⟩, ⟨34, 0, 8, .var 124⟩, ⟨34, 8, 8, .lit 128⟩]) ++ L.words := hw
  rw [List.mem_append, List.mem_append] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hw
  have hm' : w.r = 33 ∨ w.r = 34 := by simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm; omega
  have no : ∀ w ∈ svW ++ L.words, w.r < 33 := by decide +kernel
  rcases hw with hw | rfl | rfl | rfl | rfl | hw
  · have := no w (List.mem_append_left _ hw); omega
  · have := rd m1 (i := 0) (v := (y.acs p).toNat) rfl
    rw [ofNat_toNat] at this
    exact fun i hi ↦ this.get hi
  · have := rd m1 (i := 1) (v := y.T.nBlocks) rfl
    rw [← show g' 27 = BitVec.ofNat 64 y.T.nBlocks from F.at_.rg.gh 27 (by decide) (by decide)] at this
    exact fun i hi ↦ this.get hi
  · have := rd m2 (i := 0) (v := (y.wps p).toNat) rfl
    rw [ofNat_toNat] at this
    exact fun i hi ↦ this.get hi
  · exact fun i hi ↦ (rd m2 (i := 1) (v := 128) rfl).get hi
  · have := no w (List.mem_append_right _ hw); omega

/-! ## The dot goes into `q` -/

/-- **The pending dot is `e`**, and its entry of `q` is known. -/
structure AtS (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (s p h : Nat) (e : E) (P : Projection) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  at_ : AtB y t o b s p h P g d
  dot : P.dots.getD p none = some e
  v109 : g 109 = b.q + BitVec.ofNat 64 (24 * (p * Body.len y t + h))

theorem el_q (n : Nums y t) {u : Nat → BitVec 64} (hg : u 70 = b.q) (h1 : (u 118).toNat = h) (h2 : (u 121).toNat = p * Body.len y t) (hp : p < y.P) (hh : h < Body.len y t) {env : Env} (he : env.vars = u) :
    (el 70 (.bin .add .W64 (.var 118) (.var 121))).eval env = b.q + BitVec.ofNat 64 (24 * (p * Body.len y t + h)) := by
  have hb := n.PB
  have hl := n.hiB
  have hq := q_lt (y := y) (t := t) hp hh
  have hPl : y.P * Body.len y t ≤ nB y * y.P := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by unfold Body.len; omega)
  show BinOp.apply .add .W64 (env.vars 70) ((Sym.bin .mul .W64 (.bin .add .W64 (.bin .add .W64 (.var 118) (.var 121)) (.bin .mul .W64 (.bin .add .W64 (.var 118) (.var 121)) (.lit 2))) (.lit 8)).eval env) = _
  rw [nv_eval _ (by num_simp), add64, he, hg]
  congr 2
  num_simp
  rw [he, h1, h2]; omega

theorem good3536 (T : Tk x k kf ka kd y t o) (n : Nums y t) {e : E} : Good x k c3536 (five y t b) (AtS y t o b s p h e P) := T.good (W := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun g d hP H ↦ by
  have A := H.at_
  have hp := A.hp
  have hw := sw_num A.rg.lt
  have hh := A.hi
  have hhl : h < Body.len y t := by omega
  have hq := q_lt (y := y) (t := t) hp hhl
  have p1 : Part (b.d, 32 * y.P) (b.d + BitVec.ofNat 64 (32 * p)) 32 := ⟨_, rfl, by show _ ≤ 32 * y.P; omega, by decide⟩
  have p2 : Part (b.q, 24 * (y.P * Body.len y t)) (b.q + BitVec.ofNat 64 (24 * (p * Body.len y t + h))) 24 := ⟨_, rfl, by show _ ≤ 24 * (y.P * Body.len y t); omega, by decide⟩
  refine ⟨A.rg.gh, by simp, ?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show Bl _ (g 120) 32; rw [A.v120]; exact ⟨_, mem_d, p1⟩
    · show Bl _ (g 109) 24; rw [H.v109]; exact ⟨_, mem_q, p2⟩
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    show Apart (g 120) 32 (g 109) 24
    rw [A.v120, H.v109]
    obtain ⟨-, -, ⟨-, h3⟩, -⟩ := five_sep hP
    exact apart_of (by decide) (by decide) fun i hi j hj e ↦ h3 _ (p1.in_ hi) (e ▸ p2.in_ hj)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨(120, 32), rfl, by decide, (BitVec.add_zero _).symm⟩
    · refine ⟨(120, 32), rfl, by decide, ?_⟩
      show g 106 = g 120 + BitVec.ofNat 64 8
      rw [A.v106, A.v120, shift_add]
    · refine ⟨(109, 24), rfl, by decide, ?_⟩
      rw [el_q n (u := g) (A.rg.gh 70 (by decide) (by decide)) A.v118 A.v121 hp hhl rfl]
      show _ = g 109 + 0#64
      rw [H.v109, BitVec.add_zero]

/-- **The pending dot goes into `q`.** -/
theorem store_run (T : Tk x k kf ka kd y t o) (n : Nums y t) {e : E} (H : HAt x k c3536 (five y t b) (AtS y t o b s p h e P) g st) :
    Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c3404 (five y t b) (AtB y t o b s p h (setQ' (p * P.len + h) e P)) g' st') st := by
  have A := H.p.at_
  have V := A.rg.gh.nv n
  have hp := A.hp
  have hw := sw_num A.rg.lt
  have hh := A.hi
  have hhl : h < Body.len y t := by omega
  have hq := q_lt (y := y) (t := t) hp hhl
  have v118 := A.v118
  have v121 := A.v121
  have v65 := V.v65
  have hb := n.PB
  have hl := n.hiB
  have hPl : y.P * Body.len y t ≤ nB y * y.P := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by unfold Body.len; omega)
  have nwq := (Bl.byte H.hp (Bl.part (c := (b.q, 24 * (y.P * Body.len y t))) mem_q (o := 24 * (p * Body.len y t + h)) (n := 24) (by show _ ≤ 24 * (y.P * Body.len y t); omega) (by decide))).1
  have hb33 : (c3536.envAt k g st.data).base 33 = b.d + BitVec.ofNat 64 (32 * p) := (rs_base (p := (120, 32)) rfl).trans A.v120
  refine H.walkJ T.ok T.pc P3536 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have c := condT hl.2.1.1 (by num_simp; omega)
    num_at c
    omega
  · refine .done _ ⟨_, H.to T.ok (good3404 T) T.F hl q3536 fun hp' hs ↦ A.to (fun _ _ ↦ rfl) ?_⟩
    rw [show P.len = Body.len y t from A.rg.pj.len]
    refine A.rg.pj.setQ H.hp hs hq e (fun q hq ↦ lim_one (p := (109, 24)) rfl H.p.v109 nwq hq) fun i hi l hl' ↦ ?_
    obtain rfl : i = 0 := by omega
    have hz := wrote8 hl.1 (env_reg (k := k) (d := st.data) (A := c3536) (r := 34) (p := (109, 24)) rfl H.p.v109) (o := 8 * l) (by show 8 * l + 8 ≤ 24; omega) (by omega) s3536.1 (s3536.2 l hl').1
    rw [(s3536.2 l hl').2] at hz
    rw [Nat.mul_zero, Nat.zero_add]
    have hv := A.rg.pj.dv p hp e H.p.dot 0 (by decide) l hl'
    rw [Nat.mul_zero, Nat.zero_add, shift_add, Nat.add_assoc, ← shift_add] at hv
    rwa [load8 (env := c3536.envAt k g st.data) hb33 hv] at hz

end

end ProverX64V3Clmul.Whir.Project.Body
