module

public import ProverX64V3Clmul.Whir.Project.Body.FinRow
public import ProverX64V3Clmul.Whir.Project.Body.FinTail
public import ProverX64V3Clmul.Whir.Project.Body.Drop
public import ProverX64V3Clmul.Whir.Project.Body.Tramp
public import ProverX64V3Clmul.Whir.Project.Body.PatRun
public import ProverX64V3Clmul.Whir.Project.Body.RingRun
import all ProverX64V3Clmul.Whir.Project.Body.FinWalks
import all ProverX64V3Clmul.Whir.Project.Body.FinChecks

/-!
# The closure of `Terms::project`: the finish, and the job's claims

- `drop`: the projection's five blocks are freed. `ret`: the row's `Vec` goes to the caller's place, and the closure returns.
- `finish`: the whole finish. `projectClaims`: **each claim of the job has its confined walk** (`ProjectClaims`).
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Project.Body.Fin
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Model.Whir.StackOpen (Projection)

@[expose] public section

namespace Fin

/-- The capacities, the places and the blocks of the projection's `Vec`s, in the order of the drop. -/
def dCp (y : Project.Lay) (t i : Nat) : BitVec 64 := [BitVec.ofNat 64 (y.P * len y t), 64, BitVec.ofNat 64 y.P, 1, 1].getD i 0
def dCs (y : Project.Lay) (t : Nat) (b : Pt) (i : Nat) : BitVec 64 × Nat := [(b.q, 24 * (y.P * len y t)), (b.s, 1536), (b.d, 32 * y.P), (b.f, 1544), (b.m, 24)].getD i (0, 0)

end Fin

end

public section

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {Q : Projection} {R : Array E} {g : Nat → BitVec 64} {st : MachineState}

namespace Fin

omit [Host] in
theorem w4675 : writesWithin E4675.S0 [(0, 0, 8)] = true ∧ c4675.words = wN ++ L0.words ∧ openOk c4680p c4680 [] [] = true := by decide +kernel

/-- **The drop**: what is left is the row's block. -/
theorem drop (T : Tk x k kf ka kd y t o) (H : HAt x k c4675 (six y t b) (AtF y t o b Q R) g st) {N : Nat}
    (hnext : ∀ g' st', HAt x k c4680p [(b.r, 24 * y.nT)] (fun g d ↦ Gh y t o b g ∧ Els d.dmem b.r y.nT fun i ↦ R.getD i 0) g' st' → x.c.Go N ((b.r, 24 * y.nT) :: x.old) st') :
    x.c.Go (N + 5) (six y t b ++ x.old) st := by
  have A := H.p
  have n := T.nums
  have n1 := n.P0
  have n2 := n.lohi
  have n3 := n.hiB
  have n5 := n.PB
  have hl : 0 < len y t ∧ len y t ≤ nB y := by unfold len; omega
  have hPl : y.P * len y t < 2 ^ 58 := Nat.lt_of_le_of_lt (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hl.2) n5
  have hPl0 : 0 < y.P * len y t := Nat.mul_pos n1 hl.1
  have hPs : y.P < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hl.1) hPl
  have hroom := T.room
  have gv : ∀ v, 18 ≤ v → v < 93 → g v = G y t o b v := A.gh
  refine Walk.go_call (H.walk T.ok T.pc E4675 ⟨rfl, trivial⟩ ⟨fun st1 hl' ↦ .done _ (.inr ?_), trivial⟩)
  obtain ⟨r1, r2, r3⟩ := g4675
  obtain ⟨w1, w2, w3⟩ := fr_range T (a := 528) (n := 120) (by decide) (by decide)
  have hs := H.leaf T.ok hl'.1 (lim := []) (by rw [T.F]; exact writes_mono w4675.1) (by simp)
  have f0 : (c4675.envAt k g st.data).base 0 = x.fb := (rs_base H.regs.fr).trans H.fbase
  have wd : ∀ (a : Nat) (v : Sym) (u : BitVec 64), (⟨0, a, 8, v⟩ : Write) ∈ c4675.words → v.eval (c4675.envAt k g st.data) = u → 8 ≤ a → a + 8 ≤ 11984 → W8 st1.data.dmem (x.fb + BitVec.ofNat 64 a) u := fun a v u hw hv h8 ha i hi ↦ by
    rw [shift_add, H.frameB T.ok hl'.1 w4675.1 (by rw [T.F]; omega) fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq
      rw [ite_eq_left rfl]; right; show 8 ≤ _; omega]
    have := H.word hw i hi
    rw [hv, f0] at this; exact this
  have mw : ∀ w ∈ wN, w ∈ c4675.words := fun w h ↦ by rw [w4675.2.1]; exact List.mem_append_left _ h
  have sep := H.hp.sep
  simp only [six, five, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at sep
  refine Drop.HAt.drop (B := c4680p) (cp := dCp y t) (pt := fun i ↦ (dCs y t b i).1) (cs := dCs y t b) (s := x.fb + BitVec.ofNat 64 528) (σ := []) (lim := [])
    (P' := fun g d ↦ Gh y t o b g ∧ Els d.dmem b.r y.nT fun i ↦ R.getD i 0) H T.ok hl'.1 hl'.2.2 r1 hs.1 (by rw [T.F]; omega) T.pd (T.got "free" (by simp))
    ?_ w1 w2 ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ (fun _ _ ↦ rfl) ?_ ?_ rfl (by rw [T.F]; exact r3) ?_ ?_ ?_
  all_goals sorry

/-- **The return** with the row. -/
theorem ret (T : Tk x k kf ka kd y t o) (hW : In x.Wr o 24) (hR : R.size = y.nT) (H : HAt x k c4680p [(b.r, 24 * y.nT)] (fun g d ↦ Gh y t o b g ∧ Els d.dmem b.r y.nT fun i ↦ R.getD i 0) g st) (he : R = y.row t) :
    Eventually (x.c.tr ([(b.r, 24 * y.nT)] ++ x.old)) (Done x y t o b.r) st := by
  have n := T.nums
  have n4 := n.rg
  have n5 := n.nT
  have hG : Good x k c4680 [(b.r, 24 * y.nT)] (fun g d ↦ Gh y t o b g ∧ Els d.dmem b.r y.nT fun i ↦ R.getD i 0) := fun g d A hp ↦ by
    have e22 : g 22 = o := A.1 22 (by decide) (by decide)
    refine ⟨T.regsW (W := []) (rd := []) (ow := [(22, 24)]) A.1 ⟨rfl, rfl, rfl, rfl, rfl⟩ hp (by simp) (fun p hp ↦ .inl ?_) (List.pairwise_singleton _ _),
      ali_ok (al := [(.var 22, 33, 0)]) A.1 rfl rfl fun q hq ↦ ?_⟩
    · obtain rfl := List.mem_singleton.mp hp
      show In x.Wr (g 22) 24; rw [e22]; exact hW
    · obtain rfl := List.mem_singleton.mp hq
      exact ((rs_base (p := (22, 24)) rfl).trans (BitVec.add_zero _).symm).symm
  obtain ⟨g1, H1⟩ := H.opens T.ok [] [] (fun _ ↦ 0) w4675.2.2 hG (fun g' hg ↦ by rw [show g' = g from funext fun j ↦ by rw [hg, ite_eq_right List.not_mem_nil]]; exact H.p)
    (fun _ _ _ _ h ↦ absurd h List.not_mem_nil)
  have A := H1.p
  have V := A.1.nv n
  have v53 := V.v53
  refine H1.walk T.ok T.pc E4680 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, trivial⟩
  obtain ⟨d1, d2, d3, d4, d5⟩ := H1.leave (lim := [(33, 0, 24)]) T.ok hl.1 hl.2.2 (by rw [T.F]; exact g4680) (by decide +kernel)
  have hb := env_reg (k := k) (d := st.data) (A := c4680) (r := 33) (p := (22, 24)) (g := g1) rfl (A.1 22 (by decide) (by decide))
  have wr : ∀ a, a + 8 ≤ 24 → a % 8 = 0 → wok E4680.S0 33 a = true → W8 st'.data.dmem (o + BitVec.ofNat 64 a) ((wat E4680.S0 33 a).eval (c4680.envAt k g1 st.data)) := fun a h1 h2 h3 ↦
    wrote8 hl.1 hb h1 h2 (by decide +kernel) h3
  have row : Els st'.data.dmem b.r y.nT fun i ↦ R.getD i 0 := fun i hi l hl' ↦ (A.2 i hi l hl').same fun u hu ↦ by
    have hm : (b.r, 24 * y.nT) ∈ [(b.r, 24 * y.nT)] := List.mem_singleton_self _
    have hin : InRange b.r (24 * y.nT) (b.r + BitVec.ofNat 64 (24 * i + 8 * l + u)) := (Part.whole (c := (b.r, 24 * y.nT)) (by show 0 < 24 * y.nT; omega)).in_ (by omega)
    rw [shift_add]
    refine d5 _ (.inr (.inr ⟨_, hm, hin⟩)) fun h ↦ ?_
    have := lim_one (k := k) (d := st.data) (A := c4680) (r := 33) (p := (22, 24)) (g := g1) rfl (A.1 22 (by decide) (by decide)) hW.1 h
    obtain ⟨j, hj, e⟩ := addr_of_range ((inRange_iff hW.1).1 this).1 ((inRange_iff hW.1).1 this).2
    exact (T.ok.blk_off (H1.hp.byte hm hin).2).2.1 (e ▸ hW.2.2 j hj)
  have hz : (y.row t).size = y.nT := by rw [← he]; exact hR
  refine ⟨d1, d2, d3, d4, ?_, ?_, ?_, fun i hi ↦ ?_⟩
  all_goals sorry

end Fin

/-- **The finish.** -/
theorem finish (T : Tk x k kf ka kd y t o) : Finish x k y t o := fun hW N b g st H hnext ↦ by
  obtain ⟨nL, hS⟩ := T.sh
  refine Walk.go_run (((head T H).bindR fun _ ⟨_, H1⟩ ↦ (pats T y.P 0 _ _ rfl H1).bindR fun _ ⟨_, H2⟩ ↦ ring_all T H2).monoR fun st1 ⟨g1, H1⟩ ↦ .inr ?_)
  have n := T.nums
  have hs : (prS y t (nS y t)).flush.sigmas.size = 64 := H1.p.pj.ss
  have he : rowR y (prS y t (nS y t)).flush 192 = y.row t := by
    rw [row_eq n hS.low, finish_rows rfl hS.rings hs]; rfl
  exact Fin.drop T H1 fun g2 st2 H2 ↦ Walk.go_run ((Fin.ret T hW H1.p.sz H2 he).monoR fun st3 h3 ↦ .inr (hnext st3 h3))

/-- **The claims of the job of `Terms::project`.** -/
theorem projectClaims : ProjectClaims := claims_of fun _ _ _ _ _ _ _ _ T ↦ ⟨patterns T T.nums, rings T T.nums, finish T⟩

end

end ProverX64V3Clmul.Whir.Project.Body

#guard_axioms ProverX64V3Clmul.Whir.Project.Body.projectClaims
